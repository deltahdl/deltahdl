#include "simulator/subarray_placement.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/evaluation.h"
#include "simulator/pattern_type_key.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

namespace {

struct OwnedSubarray {
  std::vector<FixedDimShape> dims;
  const PatternKeySubject* leaf;
};

struct SubarrayChoice {
  std::optional<size_t> item;
  bool spread;
  bool by_type;
};

bool SameDims(std::span<const FixedDimShape> a,
              std::span<const FixedDimShape> b) {
  return std::ranges::equal(
      a, b, [](const FixedDimShape& x, const FixedDimShape& y) {
        return x.size == y.size && x.lo == y.lo && x.descending == y.descending;
      });
}

bool Recorded(const PatternKeySubject* leaf) {
  return leaf != nullptr && leaf->kind != DataTypeKind::kImplicit;
}

bool LeavesMatch(const PatternKeySubject* value,
                 const PatternKeySubject* target) {
  if (!Recorded(value) || !Recorded(target)) return true;
  const PatternKeyType kKey{
      value->kind,
      value->width,
      value->is_signed.value_or(false),
      value->range.value_or(PackedRange::Implicit(value->width)),
      value->type_name,
      false};
  return PatternKeyMatches(kKey, *target);
}

struct FoundTypedef {
  const ModuleItem* item;
  std::string key;
};

FoundTypedef TypedefAt(std::string key, const SimContext& ctx) {
  const ModuleItem* item = ctx.FindTypedefItem(key);
  return {item, std::move(key)};
}

FoundTypedef ImportedTypedef(std::string_view seen, const SimContext& ctx) {
  const std::string_view kDeclared = ctx.FindImportedTypeName(seen);
  if (kDeclared.empty()) return {nullptr, std::string(seen)};
  return TypedefAt(std::string(kDeclared), ctx);
}

FoundTypedef RenamedTypedef(const FoundTypedef& from, const SimContext& ctx) {
  const DataType& type = from.item->typedef_type;
  if (type.kind != DataTypeKind::kNamed) return {nullptr, {}};
  const std::string kName = TypeChainKey(type);
  if (!type.scope_name.empty())
    return TypedefAt(VisibleTypeName(kName, ctx), ctx);
  const size_t kScopeEnd = from.key.rfind("::");
  FoundTypedef found =
      TypedefAt(kScopeEnd == std::string::npos
                    ? VisibleTypeName(kName, ctx)
                    : from.key.substr(0, kScopeEnd + 2) + kName,
                ctx);
  if (found.item != nullptr) return found;
  return ImportedTypedef(found.key, ctx);
}

FoundTypedef ThroughRenames(FoundTypedef found, const SimContext& ctx) {
  while (found.item != nullptr && found.item->unpacked_dims.empty())
    found = RenamedTypedef(found, ctx);
  return found;
}

std::string ImportSeenName(std::string_view name, const SimContext& ctx) {
  const Scope* frame = ctx.PackageFrame();
  if (frame == nullptr) return std::string(name);
  return std::string(frame->package) + "::" + std::string(name);
}

FoundTypedef TypedefNamed(std::string_view name, const SimContext& ctx) {
  FoundTypedef found = TypedefAt(VisibleTypeName(name, ctx), ctx);
  if (found.item == nullptr && name.find("::") == std::string_view::npos)
    found = ImportedTypedef(ImportSeenName(name, ctx), ctx);
  return found;
}

FoundTypedef ArrayTypedefNamed(std::string_view name, const SimContext& ctx) {
  return ThroughRenames(TypedefNamed(name, ctx), ctx);
}

std::string_view RenamedTypeName(std::string_view name, const SimContext& ctx,
                                 Arena& arena) {
  if (name.empty()) return name;
  FoundTypedef found = TypedefNamed(name, ctx);
  for (FoundTypedef next = found; next.item != nullptr;
       next = RenamedTypedef(next, ctx))
    found = next;
  const bool kNamesClass =
      found.item != nullptr &&
      found.item->typedef_type.kind == DataTypeKind::kNamed;
  return *arena.Create<std::string>(kNamesClass
                                        ? TypeChainKey(found.item->typedef_type)
                                        : std::move(found.key));
}

PatternKeySubject SubjectOfType(const DataType& type, SimContext& ctx,
                                Arena& arena) {
  PatternKeySubject subject =
      *DeclaredElementSubject(type, DeclaredTypeWidth(type, ctx),
                              DeclaredTypeIsSigned(type, ctx), ctx, arena);
  subject.kind = DeclaredTypeKind(type, ctx);
  subject.type_name = RenamedTypeName(TypeChainKey(type), ctx, arena);
  return subject;
}

bool SubjectsMatch(const PatternKeySubject& a, const PatternKeySubject& b) {
  if (a.kind == DataTypeKind::kNamed || b.kind == DataTypeKind::kNamed)
    return a.type_name == b.type_name;
  return LeavesMatch(&a, &b);
}

DataType IndexTypeOf(const Expr* dim, SimContext& ctx) {
  return IndexTypeKey(dim, ctx).empty() ? AssocDimType(*dim)
                                        : AssocIndexType(dim, ctx);
}

bool SameIndexType(const Expr* a, const Expr* b, SimContext& ctx,
                   Arena& arena) {
  if (a->text == "*" || b->text == "*") return a->text == b->text;
  return SubjectsMatch(SubjectOfType(IndexTypeOf(a, ctx), ctx, arena),
                       SubjectOfType(IndexTypeOf(b, ctx), ctx, arena));
}

std::optional<FixedDimShape> FixedDimOfField(const StructFieldInfo& field,
                                             size_t at, SimContext& ctx,
                                             Arena& arena) {
  if (field.elem_dims.empty())
    return FixedDimOf((*field.unpacked_dims)[at], ctx, arena);
  const PackedRange& range = field.elem_dims[at];
  return FixedDimShape{
      static_cast<uint32_t>(range.HighIndex() - range.LowIndex() + 1),
      range.LowIndex(), range.left > range.right};
}

bool DimMatchesField(const Expr* key, const StructFieldInfo& field, size_t at,
                     SimContext& ctx, Arena& arena) {
  const Expr* own = (*field.unpacked_dims)[at];
  if (key == nullptr || own == nullptr) return key == own;
  if (IsQueueDim(key) || IsQueueDim(own))
    return IsQueueDim(key) && IsQueueDim(own);
  const bool kKeyed = IsAssocIndexDim(key, ctx);
  if (kKeyed != IsAssocIndexDim(own, ctx)) return false;
  if (kKeyed) return SameIndexType(key, own, ctx, arena);
  const std::optional<FixedDimShape> kKey = FixedDimOf(key, ctx, arena);
  const std::optional<FixedDimShape> kOwn =
      FixedDimOfField(field, at, ctx, arena);
  return kKey && kOwn && SameDims({&*kKey, 1}, {&*kOwn, 1});
}

bool AppendTypedefDims(const ModuleItem& item, OwnedSubarray& out,
                       SimContext& ctx, Arena& arena) {
  for (const Expr* dim : item.unpacked_dims) {
    std::optional<FixedDimShape> fixed = FixedDimOf(dim, ctx, arena);
    if (!fixed) return false;
    out.dims.push_back(*fixed);
  }
  return true;
}

std::optional<OwnedSubarray> TypedefSubarray(std::string_view name,
                                             SimContext& ctx, Arena& arena) {
  FoundTypedef level = ArrayTypedefNamed(name, ctx);
  if (level.item == nullptr) return std::nullopt;
  OwnedSubarray out{{}, nullptr};
  const DataType* type = nullptr;
  for (; level.item != nullptr;
       level = ThroughRenames(RenamedTypedef(level, ctx), ctx)) {
    if (!AppendTypedefDims(*level.item, out, ctx, arena)) return std::nullopt;
    type = &level.item->typedef_type;
  }
  out.leaf =
      DeclaredElementSubject(*type, DeclaredTypeWidth(*type, ctx),
                             DeclaredTypeIsSigned(*type, ctx), ctx, arena);
  return out;
}

bool TypedefMatches(std::string_view name, const SubarrayType& sub,
                    SimContext& ctx, Arena& arena) {
  std::optional<OwnedSubarray> type = TypedefSubarray(name, ctx, arena);
  return type && SameDims(type->dims, sub.dims) &&
         LeavesMatch(type->leaf, sub.leaf);
}

const ArrayInfo* FixedArrayInfo(const Expr* name, SimContext& ctx,
                                Arena& arena) {
  if (FindQueueOfBase(name, ctx, arena) != nullptr) return nullptr;
  const ArrayInfo* info = ctx.FindArrayInfo(ArrayRootKey(name, arena));
  if (info == nullptr || info->is_dynamic || info->elements_are_queues)
    return nullptr;
  return info;
}

struct NamedShape {
  std::vector<FixedDimShape> dims;
  PatternKeySubject leaf;
};

const ClassMember& DeclaredProperty(const ClassTypeInfo* type,
                                    std::string_view name) {
  auto named = [name](const ClassMember* m) { return m->name == name; };
  const ClassTypeInfo* level = type;
  while (std::ranges::none_of(level->decl->members, named))
    level = level->parent;
  return **std::ranges::find_if(level->decl->members, named);
}

std::optional<NamedShape> NamedArrayShape(const Expr* base, SimContext& ctx,
                                          Arena& arena) {
  if (const ArrayInfo* info = FixedArrayInfo(base, ctx, arena))
    return NamedShape{ArrayInfoDims(*info), SubjectOfElement(*info, ctx)};
  ClassArrayRef ref;
  if (base->kind != ExprKind::kMemberAccess ||
      !ResolveClassArray(base, ctx, arena, ref))
    return std::nullopt;
  const ClassTypeInfo* owner =
      ref.obj != nullptr ? ref.obj->type : ref.static_owner;
  const ClassTypeInfo::PropertyInfo& prop = *ref.prop;
  return NamedShape{
      {FixedDimShape{prop.array_size, prop.array_lo, prop.array_descending}},
      *DeclaredElementSubject(DeclaredProperty(owner, prop.name).data_type,
                              prop.width, prop.is_signed, ctx, arena)};
}

bool NamedArrayMatches(const Expr* value, const SubarrayType& sub,
                       SimContext& ctx, Arena& arena) {
  size_t levels = 0;
  const Expr* base = value;
  while (base->kind == ExprKind::kSelect && base->base != nullptr &&
         base->index != nullptr && base->index_end == nullptr) {
    ++levels;
    base = base->base;
  }
  if (base->kind != ExprKind::kIdentifier &&
      base->kind != ExprKind::kMemberAccess)
    return false;
  const std::optional<NamedShape> kShape = NamedArrayShape(base, ctx, arena);
  if (!kShape || kShape->dims.size() <= levels) return false;
  return SameDims(std::span<const FixedDimShape>(kShape->dims).subspan(levels),
                  sub.dims) &&
         LeavesMatch(&kShape->leaf, sub.leaf);
}

bool ValueMatchesSubarray(const Expr* value, const SubarrayType& sub,
                          SimContext& ctx, Arena& arena) {
  if (value->kind == ExprKind::kCast &&
      value->lhs->kind == ExprKind::kAssignmentPattern)
    return TypedefMatches(CastTypeKey(value, ctx), sub, ctx, arena);
  return NamedArrayMatches(value, sub, ctx, arena);
}

std::optional<bool> TypeKeySpread(std::string_view key, const SubarrayType& sub,
                                  SimContext& ctx, Arena& arena) {
  if (key == "default") return std::nullopt;
  if (TypedefMatches(key, sub, ctx, arena)) return false;
  if (NamesUnpackedArrayTypedef(key, ctx)) return std::nullopt;
  std::optional<PatternKeyType> type = ResolvePatternKeyType(key, ctx);
  if (type && sub.leaf != nullptr && PatternKeyMatches(*type, *sub.leaf))
    return true;
  return std::nullopt;
}

SubarrayChoice ChooseNonIndexItem(const Expr* pattern, const SubarrayType& sub,
                                  SimContext& ctx, Arena& arena) {
  const size_t kKeyed =
      std::min(pattern->pattern_keys.size(), pattern->elements.size());
  for (size_t i = kKeyed; i-- > 0;) {
    std::optional<bool> spread = TypeKeySpread(
        PatternKeyTypeName(pattern->pattern_keys[i], ctx), sub, ctx, arena);
    if (spread) return {i, *spread, true};
  }
  for (size_t i = 0; i < kKeyed; ++i) {
    if (pattern->pattern_keys[i]->text != "default") continue;
    return {i,
            sub.dims.empty() ||
                !ValueMatchesSubarray(pattern->elements[i], sub, ctx, arena),
            false};
  }
  return {std::nullopt, false, false};
}

bool MatchesARowFurtherDown(const Expr* pattern, const SubarrayType& sub,
                            SimContext& ctx, Arena& arena) {
  for (size_t at = 1; at < sub.dims.size(); ++at) {
    const SubarrayType kRow{sub.dims.subspan(at), sub.leaf, sub.leaf_width,
                            sub.layout};
    const bool kMatched =
        std::ranges::any_of(pattern->pattern_keys, [&](const Expr* key) {
          return TypedefMatches(PatternKeyTypeName(key, ctx), kRow, ctx, arena);
        });
    if (kMatched) return true;
  }
  return false;
}

Expr* NonIndexPattern(const Expr* pattern, SimContext& ctx, Arena& arena) {
  auto* out = arena.Create<Expr>(*pattern);
  out->pattern_keys.clear();
  out->elements.clear();
  const size_t kKeyed =
      std::min(pattern->pattern_keys.size(), pattern->elements.size());
  for (size_t i = 0; i < kKeyed; ++i) {
    Expr* key = pattern->pattern_keys[i];
    if (key->text != "default" &&
        !ResolvePatternKeyType(PatternKeyTypeName(key, ctx), ctx))
      continue;
    out->pattern_keys.push_back(key);
    out->elements.push_back(pattern->elements[i]);
  }
  return out;
}

}  // namespace

bool NamesUnpackedArrayTypedef(std::string_view name, const SimContext& ctx) {
  return ArrayTypedefNamed(name, ctx).item != nullptr;
}

ArrayTypedefType ArrayTypedefTypeOf(std::string_view name,
                                    const SimContext& ctx) {
  ArrayTypedefType type;
  for (FoundTypedef level = ArrayTypedefNamed(name, ctx); level.item != nullptr;
       level = ThroughRenames(RenamedTypedef(level, ctx), ctx)) {
    type.dims.insert(type.dims.end(), level.item->unpacked_dims.begin(),
                     level.item->unpacked_dims.end());
    type.element = &level.item->typedef_type;
  }
  return type;
}

std::optional<FixedDimShape> FixedDimOf(const Expr* dim, SimContext& ctx,
                                        Arena& arena) {
  if (dim == nullptr || IsQueueDim(dim)) return std::nullopt;
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon) {
    const int64_t kLeft = SelectBoundValue(EvalExpr(dim->lhs, ctx, arena));
    const int64_t kRight = SelectBoundValue(EvalExpr(dim->rhs, ctx, arena));
    return FixedDimShape{static_cast<uint32_t>(std::abs(kLeft - kRight) + 1),
                         std::min(kLeft, kRight), kLeft > kRight};
  }
  auto size = static_cast<int64_t>(EvalExpr(dim, ctx, arena).ToUint64());
  if (size <= 0) return std::nullopt;
  return FixedDimShape{static_cast<uint32_t>(size), 0, false};
}

std::vector<FixedDimShape> ArrayInfoDims(const ArrayInfo& info) {
  if (info.dim_sizes.empty())
    return {FixedDimShape{info.size, info.lo, info.is_descending}};
  std::vector<FixedDimShape> dims;
  dims.reserve(info.dim_sizes.size());
  for (size_t d = 0; d < info.dim_sizes.size(); ++d) {
    dims.push_back(FixedDimShape{info.dim_sizes[d], info.dim_los[d],
                                 info.dim_descending[d]});
  }
  return dims;
}

bool ArrayTypeMatchesField(std::string_view key, const StructFieldInfo& field,
                           SimContext& ctx, Arena& arena) {
  const ArrayTypedefType kType = ArrayTypedefTypeOf(key, ctx);
  if (kType.dims.size() != field.unpacked_dims->size()) return false;
  for (size_t at = 0; at < kType.dims.size(); ++at) {
    if (!DimMatchesField(kType.dims[at], field, at, ctx, arena)) return false;
  }
  PatternKeySubject own = SubjectOfLeaf(field, ctx);
  own.type_name = RenamedTypeName(own.type_name, ctx, arena);
  return SubjectsMatch(SubjectOfType(*kType.element, ctx, arena), own);
}

SubarrayFallback FallbackFor(const Expr* pattern, const SubarrayType& sub,
                             SimContext& ctx, Arena& arena) {
  const SubarrayChoice kChoice = ChooseNonIndexItem(pattern, sub, ctx, arena);
  const bool kMatched = kChoice.item && (!kChoice.spread || kChoice.by_type);
  const bool kHoldsMembers =
      sub.layout != nullptr && !kMatched && PatternHasTypeKey(pattern, ctx);
  const bool kHoldsRows =
      !kChoice.by_type && MatchesARowFurtherDown(pattern, sub, ctx, arena);
  if (kHoldsMembers || kHoldsRows) {
    return {NonIndexPattern(pattern, ctx, arena),
            false,
            sub.leaf_width,
            false,
            std::nullopt,
            nullptr};
  }
  if (!kChoice.item)
    return {nullptr, false, sub.leaf_width, false, std::nullopt, nullptr};
  Expr* value = pattern->elements[*kChoice.item];
  if (kChoice.spread && !sub.dims.empty())
    value = NonIndexPattern(pattern, ctx, arena);
  return {value, kChoice.spread, sub.leaf_width,
          false, std::nullopt,   kChoice.by_type ? nullptr : sub.layout};
}

const std::optional<Logic4Vec>& LeafCastOf(SubarrayFallback& fallback,
                                           SimContext& ctx, Arena& arena) {
  if (!fallback.cast_done) {
    fallback.cast =
        CastArrayToLeaf(fallback.value, fallback.leaf_width, ctx, arena);
    if (!fallback.cast && fallback.layout != nullptr) {
      fallback.cast =
          EvalDefaultForElement(fallback.value, fallback.layout, ctx, arena);
    }
    fallback.cast_done = true;
  }
  return fallback.cast;
}

std::optional<Logic4Vec> CastArrayToLeaf(const Expr* value, uint32_t leaf_width,
                                         SimContext& ctx, Arena& arena) {
  std::vector<Logic4Vec> elems;
  const QueueObject* queue = value->kind == ExprKind::kIdentifier ||
                                     value->kind == ExprKind::kMemberAccess
                                 ? FindQueueOfBase(value, ctx, arena)
                                 : nullptr;
  if (queue != nullptr) {
    elems = queue->elements;
  } else if (!CollectArrayItemElements(value, ctx, arena, elems)) {
    return std::nullopt;
  }
  uint32_t width = 0;
  for (const Logic4Vec& elem : elems) width += elem.width;
  if (queue != nullptr && width != leaf_width) {
    ctx.GetDiag().Error(
        value->range.start,
        std::format("the {}-bit value for a type or default key cannot be "
                    "cast to its {}-bit element",
                    width, leaf_width),
        Subclause("6.24.3"));
  }
  return AssembleConcatParts(elems, width, arena);
}

}  // namespace delta
