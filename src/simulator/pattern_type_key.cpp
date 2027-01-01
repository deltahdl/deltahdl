#include "simulator/pattern_type_key.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/packed_range.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/rtlir.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/subarray_placement.h"

namespace delta {

namespace {

struct KeywordType {
  std::string_view keyword;
  DataTypeKind kind;
  uint32_t width;
  bool is_signed;
};

constexpr std::array<KeywordType, 13> kKeywordTypes = {{
    {"bit", DataTypeKind::kBit, 1, false},
    {"logic", DataTypeKind::kLogic, 1, false},
    {"reg", DataTypeKind::kReg, 1, false},
    {"byte", DataTypeKind::kByte, 8, true},
    {"shortint", DataTypeKind::kShortint, 16, true},
    {"int", DataTypeKind::kInt, 32, true},
    {"longint", DataTypeKind::kLongint, 64, true},
    {"integer", DataTypeKind::kInteger, 32, true},
    {"time", DataTypeKind::kTime, 64, false},
    {"shortreal", DataTypeKind::kShortreal, 32, false},
    {"real", DataTypeKind::kReal, 64, false},
    {"realtime", DataTypeKind::kRealtime, 64, false},
    {"string", DataTypeKind::kString, 0, false},
}};

constexpr std::array<DataTypeKind, 9> kIntegralKinds = {
    DataTypeKind::kBit,     DataTypeKind::kLogic,    DataTypeKind::kReg,
    DataTypeKind::kByte,    DataTypeKind::kShortint, DataTypeKind::kInt,
    DataTypeKind::kLongint, DataTypeKind::kInteger,  DataTypeKind::kTime};
constexpr std::array<DataTypeKind, 4> kFourStateKinds = {
    DataTypeKind::kLogic, DataTypeKind::kReg, DataTypeKind::kInteger,
    DataTypeKind::kTime};
constexpr std::array<DataTypeKind, 5> kSignedKinds = {
    DataTypeKind::kByte, DataTypeKind::kShortint, DataTypeKind::kInt,
    DataTypeKind::kLongint, DataTypeKind::kInteger};
constexpr std::array<DataTypeKind, 3> kNominalKinds = {
    DataTypeKind::kStruct, DataTypeKind::kUnion, DataTypeKind::kEnum};

const KeywordType* FindKeywordType(std::string_view name) {
  for (const KeywordType& k : kKeywordTypes) {
    if (k.keyword == name) return &k;
  }
  return nullptr;
}

template <size_t N>
bool KindIn(const std::array<DataTypeKind, N>& kinds, DataTypeKind kind) {
  return std::ranges::find(kinds, kind) != kinds.end();
}

DataTypeKind WithoutSynonym(DataTypeKind kind) {
  return kind == DataTypeKind::kRealtime ? DataTypeKind::kReal : kind;
}

}  // namespace

DataTypeKind PatternKeyKeywordKind(std::string_view key) {
  const KeywordType* k = FindKeywordType(key);
  return k != nullptr ? k->kind : DataTypeKind::kImplicit;
}

std::string VisibleTypeName(std::string_view name, const SimContext& ctx) {
  const Scope* frame = ctx.PackageFrame();
  if (frame == nullptr) return std::string(name);
  std::string own = std::string(frame->package) + "::" + std::string(name);
  if (ctx.FindTypeKind(own) != DataTypeKind::kNamed ||
      ctx.FindTypedefItem(own) != nullptr)
    return own;
  return std::string(name);
}

std::string PatternKeyTypeName(const Expr* key, const SimContext& ctx) {
  const std::string_view kLocal = ctx.FindLocalArrayTypeKey(key);
  return kLocal.empty() ? TypeKeyName(key) : std::string(kLocal);
}

std::optional<PatternKeyType> ResolvePatternKeyType(std::string_view key,
                                                    const SimContext& ctx) {
  if (const KeywordType* k = FindKeywordType(key))
    return PatternKeyType{k->kind,      k->width,
                          k->is_signed, PackedRange::Implicit(k->width),
                          {},           false};
  const std::string kName = VisibleTypeName(key, ctx);
  const bool kArray = NamesUnpackedArrayTypedef(key, ctx);
  DataTypeKind kind = ctx.FindTypeKind(kName);
  if (kind == DataTypeKind::kNamed && !kArray) return std::nullopt;
  uint32_t width = ctx.FindTypeWidth(kName);
  return PatternKeyType{
      kind,
      width,
      ctx.FindTypeSigned(kName),
      ctx.FindTypeRange(kName).value_or(PackedRange::Implicit(width)),
      key,
      kArray};
}

bool PatternKeyMatches(const PatternKeyType& key,
                       const PatternKeySubject& subject) {
  if (key.is_array || subject.is_array) return false;
  const bool kNamed = !key.name.empty() && FindKeywordType(key.name) == nullptr;
  if (kNamed && key.name == subject.type_name) return true;
  if (KindIn(kIntegralKinds, key.kind) &&
      KindIn(kIntegralKinds, subject.kind)) {
    PackedRange range = subject.range.value_or(PackedRange{});
    return KindIn(kFourStateKinds, key.kind) ==
               KindIn(kFourStateKinds, subject.kind) &&
           key.width == subject.width &&
           key.is_signed == subject.is_signed.value_or(false) &&
           key.range.left == range.left && key.range.right == range.right;
  }
  if (KindIn(kNominalKinds, key.kind)) return false;
  return WithoutSynonym(key.kind) == WithoutSynonym(subject.kind);
}

PatternKeySubject SubjectOf(PatternKeySubject subject, const SimContext& ctx) {
  bool named = !subject.type_name.empty() &&
               FindKeywordType(subject.type_name) == nullptr;
  const std::string kName = named ? VisibleTypeName(subject.type_name, ctx)
                                  : std::string(subject.type_name);
  if (subject.kind == DataTypeKind::kNamed)
    subject.kind = ctx.FindTypeKind(kName);
  if (!subject.is_signed) {
    subject.is_signed =
        named ? ctx.FindTypeSigned(kName) : KindIn(kSignedKinds, subject.kind);
  }
  if (!subject.range && named) subject.range = ctx.FindTypeRange(kName);
  if (!subject.range) subject.range = PackedRange::Implicit(subject.width);
  return subject;
}

PatternKeySubject SubjectOfElement(const ArrayInfo& info,
                                   const SimContext& ctx) {
  return SubjectOf({.kind = info.elem_type_kind,
                    .width = info.elem_width,
                    .is_signed = info.elem_is_signed,
                    .type_name = info.elem_type_name,
                    .range = info.elem_range},
                   ctx);
}

static std::optional<PackedRange> RangeOfField(const StructFieldInfo& field) {
  if (field.packed_elem_width > 0) {
    return PackedRange{.left = field.packed_left, .right = field.packed_right};
  }
  return field.decl_range;
}

static std::optional<bool> SignOfField(const StructFieldInfo& field) {
  if (field.type_kind == DataTypeKind::kNamed) return std::nullopt;
  return field.is_signed;
}

void TakeElementType(const StructFieldInfo& field, ArrayInfo& shape) {
  shape.elem_type_kind = field.type_kind;
  shape.elem_type_name = field.type_name;
  shape.elem_is_signed = SignOfField(field);
  shape.elem_range = RangeOfField(field);
}

static PatternKeySubject SubjectOfPart(const StructFieldInfo& field,
                                       uint32_t width, bool is_array,
                                       const SimContext& ctx) {
  return SubjectOf({.kind = field.type_kind,
                    .width = width,
                    .is_signed = SignOfField(field),
                    .type_name = field.type_name,
                    .range = RangeOfField(field),
                    .is_array = is_array},
                   ctx);
}

PatternKeySubject SubjectOfField(const StructFieldInfo& field,
                                 const SimContext& ctx) {
  const uint32_t kWidth =
      field.elem_count > 0 ? field.width / field.elem_count : field.width;
  return SubjectOfPart(field, kWidth, field.is_dynamic || field.is_assoc, ctx);
}

PatternKeySubject SubjectOfLeaf(const StructFieldInfo& field,
                                const SimContext& ctx) {
  const uint32_t kWidth = field.is_dynamic || field.is_assoc
                              ? field.dyn_elem_width
                              : field.width / MemberLeafCount(field, 0);
  return SubjectOfPart(field, kWidth, false, ctx);
}

static std::string_view ElementTypeName(const RtlirVariable& var) {
  return var.written_type == nullptr ? std::string_view{}
                                     : var.written_type->type_name;
}

static std::optional<PackedRange> RangeBehind(const DataType* type,
                                              SimContext& ctx, Arena& arena) {
  const DataType* dt = type != nullptr ? ctx.PackedTypeBehind(*type) : nullptr;
  if (dt == nullptr || dt->packed_dim_left == nullptr) return std::nullopt;
  return PackedRange{
      SelectBoundValue(EvalExpr(dt->packed_dim_left, ctx, arena)),
      SelectBoundValue(EvalExpr(dt->packed_dim_right, ctx, arena))};
}

PatternKeySubject SubjectOfVariableElement(const RtlirVariable& var,
                                           SimContext& ctx, Arena& arena) {
  return SubjectOf({.kind = var.elem_type_kind,
                    .width = var.width,
                    .is_signed = var.is_signed,
                    .type_name = ElementTypeName(var),
                    .range = RangeBehind(var.dtype, ctx, arena)},
                   ctx);
}

const PatternKeySubject* DeclaredElementSubject(const DataType& type,
                                                uint32_t width, bool is_signed,
                                                SimContext& ctx, Arena& arena) {
  return arena.Create<PatternKeySubject>(
      SubjectOf({.kind = type.kind,
                 .width = width,
                 .is_signed = is_signed,
                 .type_name = type.type_name,
                 .range = RangeBehind(&type, ctx, arena)},
                ctx));
}

void RecordElementType(ArrayInfo& info, const RtlirVariable& var,
                       SimContext& ctx, Arena& arena) {
  info.elem_type_kind = var.elem_type_kind;
  info.elem_type_name = ElementTypeName(var);
  info.elem_is_signed = var.is_signed;
  info.elem_range = RangeBehind(var.dtype, ctx, arena);
}

bool PatternHasTypeKey(const Expr* pattern, const SimContext& ctx) {
  return std::ranges::any_of(pattern->pattern_keys, [&](const Expr* key) {
    return ResolvePatternKeyType(PatternKeyTypeName(key, ctx), ctx).has_value();
  });
}

static bool IsIndexKey(const Expr* key, const SimContext& ctx) {
  return key->text != "default" &&
         !ResolvePatternKeyType(PatternKeyTypeName(key, ctx), ctx).has_value();
}

const Expr* IndexKeyedItem(const Expr* pattern, uint32_t idx, SimContext& ctx,
                           Arena& arena) {
  size_t keyed =
      std::min(pattern->pattern_keys.size(), pattern->elements.size());
  for (size_t i = 0; i < keyed; ++i) {
    const Expr* key = pattern->pattern_keys[i];
    if (IsIndexKey(key, ctx) && PatternKeyIndex(key, ctx, arena) == idx)
      return pattern->elements[i];
  }
  return nullptr;
}

const Expr* InIndexOrder(const Expr* pattern, SimContext& ctx, Arena& arena) {
  const auto kIndexKeys = static_cast<size_t>(std::ranges::count_if(
      pattern->pattern_keys,
      [&ctx](const Expr* key) { return IsIndexKey(key, ctx); }));
  if (kIndexKeys != pattern->elements.size()) return pattern;
  std::map<uint32_t, Expr*> items;
  for (size_t i = 0; i < kIndexKeys; ++i) {
    items.emplace(PatternKeyIndex(pattern->pattern_keys[i], ctx, arena),
                  pattern->elements[i]);
  }
  auto* listed = arena.Create<Expr>(*pattern);
  listed->pattern_keys.clear();
  listed->elements.clear();
  listed->elements.reserve(items.size());
  for (const auto& entry : items) listed->elements.push_back(entry.second);
  return listed;
}

const Expr* TypeKeyedItem(const Expr* pattern, const PatternKeySubject& subject,
                          const SimContext& ctx) {
  size_t keyed =
      std::min(pattern->pattern_keys.size(), pattern->elements.size());
  for (size_t i = keyed; i-- > 0;) {
    const std::string kName = PatternKeyTypeName(pattern->pattern_keys[i], ctx);
    auto type = ResolvePatternKeyType(kName, ctx);
    if (type && PatternKeyMatches(*type, subject)) return pattern->elements[i];
  }
  return nullptr;
}

const Expr* DefaultKeyedItem(const Expr* pattern) {
  size_t keyed =
      std::min(pattern->pattern_keys.size(), pattern->elements.size());
  for (size_t i = 0; i < keyed; ++i)
    if (pattern->pattern_keys[i]->text == "default")
      return pattern->elements[i];
  return nullptr;
}

}  // namespace delta
