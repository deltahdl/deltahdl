#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/bit_stream_width.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/net_data_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_ref_walks.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using Bits = std::optional<uint64_t>;
using TypedefDims = std::unordered_map<std::string_view, std::vector<Expr*>>;

struct Part {
  UnpackedArrayType type;
  std::string_view member = {};
};

DataType OneBit() {
  DataType bit;
  bit.kind = DataTypeKind::kLogic;
  return bit;
}

struct FixedSizes {
  const TypeShapeTables& tables;
  const ScopeMap& constants;

  Bits BitsOf(const UnpackedArrayType& whole) const {
    Bits bits = OfElement(whole.element);
    for (const Expr* dim : whole.dims) {
      if (!bits || UnpackedDimKind(dim, tables) != UnpackedKind::kFixed)
        return std::nullopt;
      const std::optional<uint32_t> kCount =
          FixedDimElementCount(dim, constants);
      if (!kCount) return std::nullopt;
      *bits *= *kCount;
    }
    return bits;
  }

  std::optional<Part> PartAt(const UnpackedArrayType& whole,
                             size_t index) const {
    if (!whole.dims.empty()) {
      return Part{UnpackedArrayType{
          whole.element,
          std::vector<Expr*>(whole.dims.begin() + 1, whole.dims.end())}};
    }
    if (const DataType* array = PackedArrayType(whole.element, tables.typedefs))
      return Part{UnpackedArrayType{PackedElement(*array), {}}};
    const DataType& last = LastTypeInChain(whole.element, tables.typedefs);
    if (last.kind == DataTypeKind::kStruct &&
        index < last.struct_members.size()) {
      const StructMember& member = last.struct_members[index];
      return Part{TypeOfMember(member), member.name};
    }
    if (!last.enum_array_dims.empty()) {
      DataType element = last;
      element.enum_array_dims.erase(element.enum_array_dims.begin());
      return Part{UnpackedArrayType{std::move(element), {}}};
    }
    if (!IsIntegralType(last.kind)) return std::nullopt;
    return Part{UnpackedArrayType{OneBit(), {}}};
  }

  bool IsAssociative(const UnpackedArrayType& whole) const {
    return !whole.dims.empty() && UnpackedDimKind(whole.dims.front(), tables) ==
                                      UnpackedKind::kAssociative;
  }

 private:
  UnpackedArrayType TypeOfMember(const StructMember& member) const {
    return WithTypedefDims(MemberWrittenType(member), member.unpacked_dims,
                           tables);
  }

  Bits OfElement(const DataType& type) const {
    const DataType& last = LastTypeInChain(type, tables.typedefs);
    if (!RangesFold(type, last)) return std::nullopt;
    if (last.kind == DataTypeKind::kStruct && !last.is_packed)
      return OfMembers(last);
    const uint32_t kWidth = EvalTypeWidth(type, tables.typedefs, constants);
    if (kWidth == 0) return std::nullopt;
    return kWidth;
  }

  bool RangesFold(const DataType& type, const DataType& last) const {
    for (const DataType* at = &type;;
         at = FindNamedType(*at, tables.typedefs)) {
      if (at->packed_dim_left != nullptr &&
          PackedDimProduct(*at, constants) == 0)
        return false;
      if (at == &last) return true;
    }
  }

  Bits OfMembers(const DataType& record) const {
    uint64_t bits = 0;
    for (const StructMember& member : record.struct_members) {
      const Bits kMember = BitsOf(TypeOfMember(member));
      if (!kMember) return std::nullopt;
      bits += *kMember;
    }
    return bits;
  }
};

const Expr* TargetPattern(const Expr* lhs) {
  const Expr* pattern = lhs->kind == ExprKind::kCast ? lhs->lhs : lhs;
  return pattern->kind == ExprKind::kAssignmentPattern ? pattern : nullptr;
}

bool HoldsPattern(const Expr* target) {
  if (target->kind == ExprKind::kConcatenation)
    return std::ranges::any_of(target->elements, HoldsPattern);
  return TargetPattern(target) != nullptr;
}

bool IsSlice(const Expr* expr) {
  return expr->kind == ExprKind::kSelect && expr->index_end != nullptr;
}

class LhsPatternCheck {
 public:
  using TypeOf = std::function<std::optional<UnpackedArrayType>(const Expr*)>;

  LhsPatternCheck(const FixedSizes& sizes, const TypeOf& type_of,
                  DiagEngine& diag)
      : sizes_(sizes), type_of_(type_of), diag_(diag) {}

  void CheckTypedPatterns(const Expr* target) const {
    const Expr* pattern = TargetPattern(target);
    if (pattern != nullptr && pattern != target) CheckAgainstItsType(target);
    if (pattern == nullptr && target->kind != ExprKind::kConcatenation) return;
    const Expr* group = pattern != nullptr ? pattern : target;
    for (const Expr* item : group->elements) CheckTypedPatterns(item);
  }

  void CheckAssignment(const Expr* lhs, const Expr* rhs) const {
    CheckTypedPatterns(lhs);
    const Expr* pattern = TargetPattern(lhs);
    if (pattern == nullptr) return;
    if (pattern == lhs && rhs->kind == ExprKind::kAssignmentPattern) {
      diag_.Error(lhs->range.start,
                  "an assignment between two untyped assignment patterns "
                  "gives neither a type",
                  Subclause("10.9"));
      return;
    }
    const std::optional<UnpackedArrayType> kSupplied = type_of_(rhs);
    if (!kSupplied || TakesAssociative(*lhs, *kSupplied) ||
        !SameTotal(lhs, *kSupplied) || pattern != lhs)
      return;
    const std::optional<Part> kSliced = ElementOfSlice(rhs);
    CheckItems(*pattern, "the right side", [&](size_t i) {
      return kSliced ? kSliced : sizes_.PartAt(*kSupplied, i);
    });
  }

 private:
  using Parts = std::function<std::optional<Part>(size_t)>;

  void CheckAgainstItsType(const Expr* cast) const {
    const std::optional<UnpackedArrayType> kType = type_of_(cast);
    if (!kType) return;
    if (sizes_.IsAssociative(*kType)) {
      diag_.Error(cast->range.start,
                  "an assignment pattern on the left cannot have the type of "
                  "an associative array",
                  Subclause("10.9"));
      return;
    }
    CheckItems(*cast->lhs, "its type",
               [&](size_t i) { return sizes_.PartAt(*kType, i); });
  }

  bool TakesAssociative(const Expr& target,
                        const UnpackedArrayType& given) const {
    if (TargetPattern(&target) == nullptr || !sizes_.IsAssociative(given))
      return false;
    if (!sizes_.IsAssociative(
            type_of_(&target).value_or(UnpackedArrayType{}))) {
      diag_.Error(target.range.start,
                  "an associative array cannot be assigned to an assignment "
                  "pattern",
                  Subclause("7.9.9"));
    }
    return true;
  }

  bool SameTotal(const Expr* lhs, const UnpackedArrayType& supplied) const {
    const Bits kNeeds = BitsOfTarget(lhs);
    const Bits kSupplies = sizes_.BitsOf(supplied);
    if (!kNeeds || !kSupplies || *kNeeds == *kSupplies) return true;
    diag_.Error(lhs->range.start,
                std::format("LHS assignment pattern needs {} bits but RHS "
                            "supplies {} bits",
                            *kNeeds, *kSupplies),
                Subclause("10.9"));
    return false;
  }

  std::optional<Part> ElementOfSlice(const Expr* rhs) const {
    if (!IsSlice(rhs)) return std::nullopt;
    Expr element = *rhs;
    element.index_end = nullptr;
    element.is_part_select_plus = false;
    element.is_part_select_minus = false;
    return type_of_(&element).transform(
        [](UnpackedArrayType type) { return Part{std::move(type)}; });
  }

  void CheckItems(const Expr& pattern, std::string_view owner,
                  const Parts& part_at) const {
    if (!pattern.pattern_keys.empty()) return;
    for (size_t i = 0; i < pattern.elements.size(); ++i) {
      if (const std::optional<Part> kPart = part_at(i))
        CheckItem(*pattern.elements[i], owner, *kPart);
    }
  }

  void CheckItem(const Expr& item, std::string_view owner,
                 const Part& part) const {
    if (TakesAssociative(item, part.type)) return;
    const Bits kItem = BitsOfTarget(&item);
    const Bits kPart = sizes_.BitsOf(part.type);
    if (kItem && kPart && *kItem != *kPart) {
      const std::string kTaken = part.member.empty()
                                     ? std::string("an element")
                                     : std::format("member '{}'", part.member);
      diag_.Error(item.range.start,
                  std::format("LHS assignment pattern item has {} bits but {} "
                              "of {} has {} bits",
                              *kItem, kTaken, owner, *kPart),
                  Subclause("10.9"));
      return;
    }
    if (item.kind != ExprKind::kAssignmentPattern) return;
    CheckItems(item, owner,
               [&](size_t i) { return sizes_.PartAt(part.type, i); });
  }

  Bits BitsOfTarget(const Expr* target) const {
    if (target->kind == ExprKind::kAssignmentPattern)
      return BitsOfItems(*target);
    const std::optional<UnpackedArrayType> kType = type_of_(target);
    return kType ? sizes_.BitsOf(*kType) : std::nullopt;
  }

  Bits BitsOfItems(const Expr& pattern) const {
    if (!pattern.pattern_keys.empty()) return std::nullopt;
    uint64_t bits = 0;
    for (const Expr* item : pattern.elements) {
      const Bits kItem = BitsOfTarget(item);
      if (!kItem) return std::nullopt;
      bits += *kItem;
    }
    return bits;
  }

  const FixedSizes& sizes_;
  const TypeOf& type_of_;
  DiagEngine& diag_;
};

bool NamesTypeByReference(const Expr& expr) {
  return expr.kind == ExprKind::kCast && expr.rhs != nullptr &&
         expr.rhs->kind == ExprKind::kTypeRef;
}

std::optional<UnpackedArrayType> SelectedFromUnpacked(
    const Expr& select, const LhsPatternCheck::TypeOf& type_of) {
  UnpackedArrayType array = type_of(select.base).value_or(UnpackedArrayType{});
  if (array.dims.empty()) return std::nullopt;
  if (select.index_end != nullptr) {
    array.dims.front() = nullptr;
  } else {
    array.dims.erase(array.dims.begin());
  }
  return array;
}

DataType VoidType() {
  DataType type;
  type.kind = DataTypeKind::kVoid;
  return type;
}

const std::vector<Expr*>& NoDims() {
  static const std::vector<Expr*> kNone;
  return kNone;
}

ProceduralLocal LocalOfNoKnownType(std::string_view name) {
  static const DataType kUnknown = VoidType();
  return {name, &kUnknown, &NoDims()};
}

ProceduralLocal DeclaredLocal(const Stmt& decl) {
  if (decl.var_is_param && decl.var_decl_type.kind == DataTypeKind::kImplicit)
    return LocalOfNoKnownType(decl.var_name);
  return {decl.var_name, &decl.var_decl_type, &decl.var_unpacked_dims};
}

bool DeclaresType(const Stmt* s) {
  return s->kind == StmtKind::kBlockItemDecl &&
         s->decl_item->kind == ModuleItemKind::kTypedef;
}

class PatternTargetWalk {
 public:
  using Check =
      std::function<void(const Stmt&, std::span<const ProceduralLocal>)>;

  PatternTargetWalk(TypedefMap& typedefs, TypedefDims& typedef_dims,
                    Check check)
      : typedefs_(typedefs),
        typedef_dims_(typedef_dims),
        check_(std::move(check)) {}

  void VisitBody(const ModuleItem& item) {
    locals_.clear();
    for (const FunctionArg& formal : item.func_args)
      locals_.push_back(
          {formal.name, &formal.data_type, &formal.unpacked_dims});
    Visit(item.body);
    InOwnTypes(item.func_body_stmts, [&] {
      for (const Stmt* s : item.func_body_stmts) Visit(s);
    });
  }

 private:
  void Visit(const Stmt* s) {
    if (s == nullptr) return;
    if (s->kind == StmtKind::kVarDecl) {
      locals_.push_back(DeclaredLocal(*s));
      return;
    }
    if (DeclaresType(s)) {
      RecordType(*s->decl_item);
      return;
    }
    const size_t kOuter = locals_.size();
    DeclareLoopVariables(*s);
    if ((s->kind == StmtKind::kBlockingAssign ||
         s->kind == StmtKind::kNonblockingAssign) &&
        HoldsPattern(s->lhs))
      check_(*s, locals_);
    InOwnTypes(s->kind == StmtKind::kFork ? s->fork_stmts : s->stmts, [&] {
      ForEachChildStmt(s, [&](const Stmt* sub) { Visit(sub); });
    });
    locals_.resize(kOuter);
  }

  void DeclareLoopVariables(const Stmt& s) {
    for (std::string_view name : s.foreach_vars)
      locals_.push_back(LocalOfNoKnownType(name));
    const size_t kCount = std::min(s.for_inits.size(), s.for_init_types.size());
    for (size_t k = 0; k < kCount; ++k) {
      if (s.for_init_types[k].kind == DataTypeKind::kImplicit) continue;
      locals_.push_back(
          {s.for_inits[k]->lhs->text, &s.for_init_types[k], &NoDims()});
    }
  }

  void RecordType(const ModuleItem& declared) {
    RecordTypedef(typedefs_, declared.name, declared.typedef_type);
    typedef_dims_[declared.name] = declared.unpacked_dims;
  }

  template <typename Use>
  void InOwnTypes(const std::vector<Stmt*>& stmts, Use use) {
    if (std::ranges::none_of(stmts, DeclaresType)) {
      use();
      return;
    }
    const TypedefMap kTypedefs = typedefs_;
    const TypedefDims kDims = typedef_dims_;
    use();
    typedefs_ = kTypedefs;
    typedef_dims_ = kDims;
  }

  TypedefMap& typedefs_;
  TypedefDims& typedef_dims_;
  Check check_;
  std::vector<ProceduralLocal> locals_;
};

}  // namespace

void Elaborator::CheckLhsPattern(const Expr* lhs, const Expr* rhs,
                                 const RtlirModule* mod) {
  const TypeShapeTables kTables = ArrayTables();
  const ScopeMap kConstants = ConstantsAmongLocals(*mod);
  const LhsPatternCheck::TypeOf kTypeOf =
      [&](const Expr* expr) -> std::optional<UnpackedArrayType> {
    if (expr->kind == ExprKind::kSelect) {
      if (std::optional<UnpackedArrayType> selected =
              SelectedFromUnpacked(*expr, kTypeOf))
        return selected;
    }
    std::optional<UnpackedArrayType> type =
        NamesTypeByReference(*expr) ? ResolveTypeRefOperandArray(expr->rhs, mod)
                                    : TypeRefArrayType(expr, mod);
    if (!type) return std::nullopt;
    return WithTypedefDims(type->element, std::move(type->dims), kTables);
  };
  const FixedSizes kSizes{kTables, kConstants};
  const LhsPatternCheck kCheck{kSizes, kTypeOf, diag_};
  if (rhs == nullptr) {
    kCheck.CheckTypedPatterns(lhs);
  } else {
    kCheck.CheckAssignment(lhs, rhs);
  }
}

void Elaborator::ValidateItemLhsPatternWidths(const ModuleItem* item,
                                              const RtlirModule* mod) {
  if (!item->method_class.empty()) return;
  if (item->kind == ModuleItemKind::kContAssign &&
      HoldsPattern(item->assign_lhs))
    CheckLhsPattern(item->assign_lhs, item->assign_rhs, mod);
  for (const Expr* net : item->alias_nets)
    if (HoldsPattern(net)) CheckLhsPattern(net, nullptr, mod);
  PatternTargetWalk walk{
      typedefs_, td_array_dims_,
      [&](const Stmt& s, std::span<const ProceduralLocal> locals) {
        InLocals(locals, [&] { CheckLhsPattern(s.lhs, s.rhs, mod); });
      }};
  walk.VisitBody(*item);
}

void Elaborator::ValidateLhsPatternWidths(const ModuleDecl* decl,
                                          const RtlirModule* mod) {
  for (const ModuleItem* item : decl->items)
    ValidateItemLhsPatternWidths(item, mod);
}

}  // namespace delta
