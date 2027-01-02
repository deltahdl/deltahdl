#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <format>
#include <functional>
#include <initializer_list>
#include <limits>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/const_eval.h"
#include "elaborator/declaration_patterns.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/force_lhs.h"
#include "elaborator/iterator_scope.h"
#include "elaborator/net_data_type.h"
#include "elaborator/procedural_names.h"
#include "elaborator/queue_dim.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_key_match.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

const Expr* PatternReplication(const Expr* pattern) {
  if (pattern->elements.size() != 1) return nullptr;
  const Expr* only = pattern->elements[0];
  return only->is_pattern_replication ? only : nullptr;
}

std::optional<int64_t> PositionalItemCount(const Expr* pattern,
                                           const ScopeMap& constants) {
  const Expr* rep = PatternReplication(pattern);
  if (rep == nullptr) return static_cast<int64_t>(pattern->elements.size());
  auto times = ConstEvalInt(rep->repeat_count, constants);
  if (!times) return std::nullopt;
  return *times * static_cast<int64_t>(rep->elements.size());
}

static std::optional<int64_t> RangeSize(const Expr* left, const Expr* right,
                                        const ScopeMap& constants) {
  auto left_value = ConstEvalInt(left, constants);
  auto right_value = ConstEvalInt(right, constants);
  if (left_value && right_value)
    return std::abs(*left_value - *right_value) + 1;
  return std::nullopt;
}

std::optional<int64_t> ComputeDimSize(const Expr* dim,
                                      const ScopeMap& constants) {
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon)
    return RangeSize(dim->lhs, dim->rhs, constants);
  return ConstEvalInt(dim, constants);
}

namespace {
struct PatternDim {
  std::optional<int64_t> size;
  bool packed = false;
  int64_t low = std::numeric_limits<int64_t>::min();
  int64_t high = std::numeric_limits<int64_t>::max();
  bool grows = false;
  Expr* written = nullptr;
};
}  // namespace

static PatternDim RangeDim(const Expr* left, const Expr* right,
                           const ScopeMap& constants, bool packed) {
  const int64_t kLeft = ConstEvalInt(left, constants).value_or(0);
  const int64_t kRight = ConstEvalInt(right, constants).value_or(0);
  return {.size = RangeSize(left, right, constants),
          .packed = packed,
          .low = std::min(kLeft, kRight),
          .high = std::max(kLeft, kRight),
          .grows = false,
          .written = nullptr};
}

static void AppendPackedDims(const DataType& dtype, const ScopeMap& constants,
                             std::vector<PatternDim>& dims) {
  for (const auto& [kLeft, kRight] : dtype.enum_array_dims)
    dims.push_back(RangeDim(kLeft, kRight, constants, true));
  if (dtype.packed_dim_left == nullptr) return;
  dims.push_back(
      RangeDim(dtype.packed_dim_left, dtype.packed_dim_right, constants, true));
  for (const auto& [kLeft, kRight] : dtype.extra_packed_dims)
    dims.push_back(RangeDim(kLeft, kRight, constants, true));
}

static bool KeyNamesElement(const Expr* key, const PatternDim& dim,
                            const ScopeMap& constants) {
  const std::optional<int64_t> kIndex = ConstEvalInt(key, constants);
  return !kIndex || (*kIndex >= dim.low && *kIndex <= dim.high);
}

static void AppendElementPackedDims(const ArrayPatternCheck& check,
                                    const DataType& dtype,
                                    std::vector<PatternDim>& dims) {
  AppendPackedDims(dtype, check.constants.of_type, dims);
  std::vector<std::string_view> names;
  FollowTypedefs(dtype, check.types.typedefs, names);
  for (std::string_view name : names) {
    auto it = check.types.typedefs.find(name);
    if (it == check.types.typedefs.end() ||
        check.types.typedef_dims.contains(name))
      return;
    AppendPackedDims(it->second, check.constants.of_type, dims);
  }
}

static void ReportUncoveredElements(const ArrayPatternCheck& check,
                                    SourceLoc loc) {
  check.diag.Error(loc, "keyed array pattern does not cover all elements",
                   Subclause("10.9.1"));
}

static void CheckKeysCountFromZero(const ArrayPatternCheck& check,
                                   const Expr* pattern, SourceLoc loc) {
  std::set<int64_t> indexes;
  for (const auto* key : pattern->pattern_keys) {
    const std::optional<int64_t> kIndex =
        ConstEvalInt(key, check.constants.of_value);
    if (!kIndex) return;
    indexes.insert(*kIndex);
  }
  if (*indexes.begin() != 0 ||
      *indexes.rbegin() != static_cast<int64_t>(indexes.size()) - 1)
    ReportUncoveredElements(check, loc);
}

namespace {
struct CoveringKeys {
  bool has_default = false;
  std::vector<std::string> types = {};
  std::unordered_set<std::string> indexes = {};
  int64_t unidentified = 0;
};
}  // namespace

static CoveringKeys CoveringKeysOf(const ArrayPatternCheck& check,
                                   const Expr* pattern, const PatternDim& dim) {
  CoveringKeys keys;
  for (const auto* key : pattern->pattern_keys) {
    std::string name = TypeKeyName(key);
    if (key->text == "default") {
      keys.has_default = true;
    } else if (IsTypeKey(name, check.types.typedefs)) {
      keys.types.push_back(std::move(name));
    } else if (auto identity =
                   ArrayPatternKeyIdentity(key, check.constants.of_value)) {
      if (KeyNamesElement(key, dim, check.constants.of_value))
        keys.indexes.insert(*identity);
    } else {
      ++keys.unidentified;
    }
  }
  return keys;
}

static std::vector<Expr*> UnpackedDimsOf(std::span<const PatternDim> dims) {
  std::vector<Expr*> unpacked;
  for (const PatternDim& dim : dims) {
    if (!dim.packed) unpacked.push_back(dim.written);
  }
  return unpacked;
}

static void CheckArrayPatternCoverage(const ArrayPatternCheck& check,
                                      const Expr* pattern,
                                      const DataType& elem_type,
                                      std::span<const PatternDim> dims,
                                      SourceLoc loc) {
  const PatternDim& dim = dims[0];
  if (dim.grows) CheckKeysCountFromZero(check, pattern, loc);
  if (!dim.size) return;

  const CoveringKeys kKeys = CoveringKeysOf(check, pattern, dim);
  if (kKeys.has_default || (dim.packed && !kKeys.types.empty())) return;
  const std::vector<std::string_view> kTypes(kKeys.types.begin(),
                                             kKeys.types.end());
  if (TypeKeysCoverType(kTypes, {elem_type, UnpackedDimsOf(dims.subspan(1))},
                        {check.types, check.constants.of_type}))
    return;
  if (static_cast<int64_t>(kKeys.indexes.size()) + kKeys.unidentified <
      *dim.size)
    ReportUncoveredElements(check, loc);
}

static bool IsUnpackedStructType(const DataType& dt,
                                 const TypedefMap& typedefs) {
  const DataType* t = &dt;
  if (t->kind == DataTypeKind::kNamed) {
    auto td = typedefs.find(t->type_name);
    if (td == typedefs.end()) return false;
    t = &td->second;
  }
  return t->kind == DataTypeKind::kStruct && !t->is_packed;
}

static bool IsElementThatIsNoStruct(
    const Expr* e,
    const std::unordered_map<std::string_view, DataTypeKind>& var_types) {
  switch (e->kind) {
    case ExprKind::kIntegerLiteral:
    case ExprKind::kRealLiteral:
    case ExprKind::kTimeLiteral:
    case ExprKind::kStringLiteral:
    case ExprKind::kUnbasedUnsizedLiteral:
      return true;
    case ExprKind::kIdentifier: {
      auto it = var_types.find(e->text);
      if (it == var_types.end()) return false;
      DataTypeKind kind = it->second;
      return IsIntegralType(kind) || IsRealType(kind) ||
             kind == DataTypeKind::kString;
    }
    default:
      return false;
  }
}

static bool ReportsFlatStructPattern(const ArrayPatternCheck& check,
                                     const Expr* pattern,
                                     const DataType& elem_type, SourceLoc loc) {
  if (!IsUnpackedStructType(elem_type, check.types.typedefs)) return false;
  for (const auto* e : pattern->elements) {
    if (IsElementThatIsNoStruct(e, check.var_types)) {
      check.diag.Error(loc,
                       "assignment pattern for an array of structures shall "
                       "nest a pattern per structure",
                       Subclause("5.10"));
      return true;
    }
  }
  return false;
}

static bool CheckPositionalPattern(const ArrayPatternCheck& check,
                                   const Expr* pattern,
                                   const DataType& elem_type,
                                   const PatternDim& dim, SourceLoc loc) {
  if (ReportsFlatStructPattern(check, pattern, elem_type, loc)) return false;
  auto count = PositionalItemCount(pattern, check.constants.of_value);
  if (dim.size && count && *count != *dim.size) {
    check.diag.Error(loc,
                     std::format("assignment pattern has {} elements, but "
                                 "array dimension requires {}",
                                 *count, *dim.size),
                     Subclause("10.9.1"));
  }
  return true;
}

static void CollectPatternItems(const std::vector<Expr*>& written,
                                std::vector<const Expr*>& items) {
  for (const Expr* e : written) {
    if (e->kind == ExprKind::kReplicate) {
      CollectPatternItems(e->elements, items);
    } else {
      items.push_back(e);
    }
  }
}

static void CheckPatternDims(const ArrayPatternCheck& check,
                             const Expr* pattern, const DataType& elem_type,
                             std::span<const PatternDim> dims, SourceLoc loc);

static void CheckPatternItem(const ArrayPatternCheck& check, const Expr* item,
                             const DataType& elem_type,
                             std::span<const PatternDim> inner, SourceLoc loc) {
  if (inner.empty()) {
    CheckStructPatternFor(item, &elem_type,
                          {check.types, check.constants, loc, check.diag});
  } else {
    CheckPatternDims(check, item, elem_type, inner, loc);
  }
}

static void CheckKeyedItems(const ArrayPatternCheck& check, const Expr* pattern,
                            const DataType& elem_type,
                            std::span<const PatternDim> inner, SourceLoc loc) {
  const StructPatternTarget kTarget{check.types, check.constants, loc,
                                    check.diag};
  const UnpackedArrayType kPart{elem_type, UnpackedDimsOf(inner)};
  const TypeKeyScope kScope{check.types, check.constants.of_type};
  for (size_t i = 0; i < pattern->pattern_keys.size(); ++i) {
    const Expr* item = pattern->elements[i];
    const std::string kKey = TypeKeyName(pattern->pattern_keys[i]);
    if (CheckStructKeyValue(item, kKey, kTarget)) continue;
    const UnpackedArrayType kArray = ArrayTypeOfKey(kKey, check.types);
    if (kArray.dims.empty()) {
      CheckPatternItem(check, item, elem_type, inner, loc);
    } else if (TypeKeyReachesType(kKey, kPart, kScope)) {
      check.Check(item, kArray.element, kArray.dims, loc);
    }
  }
}

static void CheckPatternDims(const ArrayPatternCheck& check,
                             const Expr* pattern, const DataType& elem_type,
                             std::span<const PatternDim> dims, SourceLoc loc) {
  if (pattern->kind != ExprKind::kAssignmentPattern || dims.empty()) return;
  if (!pattern->pattern_keys.empty()) {
    CheckArrayPatternIndexKeys(check, pattern, loc);
    CheckArrayPatternCoverage(check, pattern, elem_type, dims, loc);
    CheckKeyedItems(check, pattern, elem_type, dims.subspan(1), loc);
    return;
  }
  if (!CheckPositionalPattern(check, pattern, elem_type, dims[0], loc)) return;
  std::vector<const Expr*> items;
  CollectPatternItems(pattern->elements, items);
  for (const Expr* e : items)
    CheckPatternItem(check, e, elem_type, dims.subspan(1), loc);
}

static void CheckAgainstUnpackedDims(const ArrayPatternCheck& check,
                                     const Expr* pattern,
                                     const DataType& elem_type,
                                     std::vector<PatternDim> dims,
                                     SourceLoc loc) {
  AppendElementPackedDims(check, elem_type, dims);
  CheckPatternDims(check, pattern, elem_type, dims, loc);
}

static PatternDim UnpackedPatternDim(Expr* dim, const ScopeMap& constants) {
  if (dim == nullptr || IsQueueDim(dim)) {
    return {.size = std::nullopt,
            .packed = false,
            .low = 0,
            .high = -1,
            .grows = true,
            .written = dim};
  }
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon) {
    PatternDim range = RangeDim(dim->lhs, dim->rhs, constants, false);
    range.written = dim;
    return range;
  }
  const std::optional<int64_t> kSize = ConstEvalInt(dim, constants);
  return {.size = kSize,
          .packed = false,
          .low = 0,
          .high = kSize.value_or(0) - 1,
          .grows = false,
          .written = dim};
}

static std::vector<PatternDim> PatternDimsOf(const std::vector<Expr*>& dims,
                                             const ScopeMap& constants) {
  std::vector<PatternDim> pattern_dims;
  pattern_dims.reserve(dims.size());
  for (Expr* dim : dims)
    pattern_dims.push_back(UnpackedPatternDim(dim, constants));
  return pattern_dims;
}

void ArrayPatternCheck::Check(const Expr* pattern, const DataType& elem_type,
                              const std::vector<Expr*>& dims,
                              SourceLoc loc) const {
  CheckAgainstUnpackedDims(*this, pattern, elem_type,
                           PatternDimsOf(dims, constants.of_type), loc);
}

void ArrayPatternCheck::CheckTarget(const Expr* pattern,
                                    const PatternTarget& target,
                                    SourceLoc loc) const {
  std::vector<PatternDim> pattern_dims =
      PatternDimsOf(target.dims, constants.of_type);
  if (target.first_size) {
    pattern_dims.front() = {.size = target.first_size,
                            .packed = false,
                            .low = std::numeric_limits<int64_t>::min(),
                            .high = std::numeric_limits<int64_t>::max(),
                            .grows = false,
                            .written = nullptr};
  }
  CheckAgainstUnpackedDims(*this, pattern, target.type, std::move(pattern_dims),
                           loc);
}

static Expr* BoundLiteral(int64_t value, std::deque<Expr>& nodes) {
  Expr& literal = nodes.emplace_back();
  literal.kind = ExprKind::kIntegerLiteral;
  literal.int_val = static_cast<uint64_t>(value);
  return &literal;
}

void ArrayPatternCheck::CheckSized(const Expr* pattern,
                                   const DataType& elem_type,
                                   std::span<const RtlirUnpackedDim> dims,
                                   SourceLoc loc) const {
  std::deque<Expr> nodes;
  std::vector<Expr*> written;
  written.reserve(dims.size());
  for (const RtlirUnpackedDim& dim : dims) {
    Expr* const kLeft = BoundLiteral(dim.left, nodes);
    Expr* const kRight = BoundLiteral(dim.right, nodes);
    Expr& range = nodes.emplace_back();
    range.kind = ExprKind::kBinary;
    range.op = TokenKind::kColon;
    range.lhs = kLeft;
    range.rhs = kRight;
    written.push_back(&range);
  }
  Check(pattern, elem_type, written, loc);
}

void Elaborator::ValidateArrayInitPattern(const ModuleItem* item,
                                          const RtlirModule* mod) {
  if (item->init_expr == nullptr) return;
  const ScopeMap kConstants = BuildParamScope(mod);
  CheckDeclPattern(
      {item->init_expr, item->data_type, item->unpacked_dims, item->loc},
      {{typedefs_, td_array_dims_, class_names_},
       var_types_,
       {kConstants, kConstants}},
      diag_, item->kind == ModuleItemKind::kVarDecl);
}

std::string_view ExprIdent(const Expr* e) {
  if (!e) return {};
  if (e->kind == ExprKind::kIdentifier) return e->text;
  return {};
}

std::string_view LhsBaseName(const Expr* e) {
  while (e) {
    if (e->kind == ExprKind::kIdentifier)
      return (e->text == "this" || e->text == "super") ? std::string_view{}
                                                       : e->text;
    if (e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution) {
      e = e->lhs;
      continue;
    }
    if (e->kind == ExprKind::kSelect) {
      e = e->base;
      continue;
    }
    break;
  }
  return {};
}

static void CollectLhsBaseNames(
    const Expr* e, SourceLoc loc, const TargetTest& is_behind_handle,
    std::unordered_map<std::string_view, SourceLoc>& out) {
  if (e->kind == ExprKind::kConcatenation ||
      e->kind == ExprKind::kStreamingConcat) {
    for (const auto* elem : e->elements)
      CollectLhsBaseNames(elem, loc, is_behind_handle, out);
    return;
  }
  auto name = LhsBaseName(e);
  if (!name.empty() && !is_behind_handle(*e)) out.emplace(name, loc);
}

static void ForEachBodyTarget(
    const std::vector<FunctionArg>& formals, const std::vector<Stmt*>& body,
    std::initializer_list<StmtKind> kinds, const TargetTest& is_behind_handle,
    const std::function<void(std::string_view, SourceLoc)>& visit) {
  BodyDeclScopes scopes;
  for (const auto& arg : formals) scopes.DeclareFormal(arg);
  std::unordered_map<std::string_view, SourceLoc> written;
  for (const Stmt* s : body) {
    scopes.Walk(s, [&](const Stmt* st) {
      if (std::ranges::find(kinds, st->kind) == kinds.end()) return;
      written.clear();
      CollectLhsBaseNames(st->lhs, st->range.start, is_behind_handle, written);
      for (const auto& [kName, kLoc] : written)
        if (scopes.Find(kName) == nullptr) visit(kName, kLoc);
    });
  }
}

void CollectProcTargets(const std::vector<FunctionArg>& formals,
                        const std::vector<Stmt*>& body,
                        const TargetTest& is_behind_handle,
                        std::unordered_map<std::string_view, SourceLoc>& out) {
  ForEachBodyTarget(
      formals, body, {StmtKind::kBlockingAssign, StmtKind::kNonblockingAssign},
      is_behind_handle,
      [&out](std::string_view name, SourceLoc loc) { out.emplace(name, loc); });
}

void CollectProcContAssignTargets(
    const std::vector<FunctionArg>& formals, const std::vector<Stmt*>& body,
    const TargetTest& is_behind_handle,
    std::unordered_map<std::string_view, SourceLoc>& out) {
  ForEachBodyTarget(
      formals, body, {StmtKind::kAssign}, is_behind_handle,
      [&out](std::string_view name, SourceLoc loc) { out.emplace(name, loc); });
}

void ReportProcContAssignNets(
    const std::vector<FunctionArg>& formals, const std::vector<Stmt*>& body,
    const std::unordered_set<std::string_view>& net_names, DiagEngine& diag) {
  ForEachBodyTarget(
      formals, body, {StmtKind::kAssign, StmtKind::kDeassign},
      [](const Expr&) { return false; },
      [&](std::string_view name, SourceLoc loc) {
        if (net_names.count(name) == 0) return;
        diag.Error(loc,
                   std::format("net '{}' cannot be the target "
                               "of a procedural assign or "
                               "deassign",
                               name),
                   Subclause("10.6.1"));
      });
}

void CollectForceReleaseTargets(
    const Stmt* s, const TargetTest& is_behind_handle,
    std::unordered_map<std::string_view, SourceLoc>& out) {
  if (!s) return;
  if (s->kind == StmtKind::kForce || s->kind == StmtKind::kRelease) {
    CollectLhsBaseNames(s->lhs, s->range.start, is_behind_handle, out);
  }
  ForEachChildStmt(s, [&](const Stmt* sub) {
    CollectForceReleaseTargets(sub, is_behind_handle, out);
  });
}

void CheckInterconnectProcContAssign(
    const Stmt* s,
    const std::unordered_set<std::string_view>& interconnect_names,
    DiagEngine& diag) {
  if (!s) return;
  if (s->kind == StmtKind::kForce || s->kind == StmtKind::kRelease ||
      s->kind == StmtKind::kAssign || s->kind == StmtKind::kDeassign) {
    if (ExprUsesInterconnect(s->lhs, interconnect_names)) {
      diag.Error(s->range.start,
                 "interconnect net cannot be used in procedural "
                 "continuous assignment",
                 Subclause("6.6.8"));
    }
  }
  ForEachChildStmt(s, [&](const Stmt* sub) {
    CheckInterconnectProcContAssign(sub, interconnect_names, diag);
  });
}

void CheckInterconnectProceduralRead(
    const Stmt* s,
    const std::unordered_set<std::string_view>& interconnect_names,
    DiagEngine& diag) {
  if (!s) return;
  const Expr* reads[] = {s->rhs,      s->condition,          s->for_cond,
                         s->delay,    s->cycle_delay,        s->expr,
                         s->var_init, s->repeat_event_count, s->assert_expr};
  const bool kReadsInterconnect =
      std::ranges::any_of(reads,
                          [&](const Expr* e) {
                            return ExprUsesInterconnect(e, interconnect_names);
                          }) ||
      EventsUseInterconnect(s->events, interconnect_names);
  if (kReadsInterconnect) {
    diag.Error(s->range.start,
               "interconnect net cannot be used in a procedural expression",
               Subclause("6.6.8"));
  }
  for (auto& ci : s->case_items)
    for (const auto* p : ci.patterns)
      if (ExprUsesInterconnect(p, interconnect_names)) {
        diag.Error(s->range.start,
                   "interconnect net cannot be used in a procedural expression",
                   Subclause("6.6.8"));
        break;
      }
  ForEachChildStmt(s, [&](const Stmt* sub) {
    CheckInterconnectProceduralRead(sub, interconnect_names, diag);
  });
}

static bool ProceduralAssignLhsHasSelect(const Expr* e) {
  if (e->kind == ExprKind::kSelect) return true;
  if (e->kind == ExprKind::kConcatenation) {
    for (const auto* elem : e->elements)
      if (ProceduralAssignLhsHasSelect(elem)) return true;
  }
  return false;
}

void CheckProceduralAssignTarget(const Stmt& s, DiagEngine& diag) {
  if (s.kind != StmtKind::kAssign || !ProceduralAssignLhsHasSelect(s.lhs))
    return;
  diag.Error(s.range.start,
             "bit-select or part-select in procedural assign LHS",
             Subclause("10.6.1"));
}

void CheckProceduralAssignLhs(const Stmt* s, DiagEngine& diag) {
  if (!s) return;
  CheckProceduralAssignTarget(*s, diag);
  ForEachChildStmt(
      s, [&diag](const Stmt* sub) { CheckProceduralAssignLhs(sub, diag); });
}

enum class ForceVariableTarget : uint8_t { kSingular, kAggregate, kBits };

static ForceVariableTarget ClassifyForceVariableTarget(
    const Expr* e, const ForceLhsNames& names) {
  std::vector<const Expr*> selects;
  for (; e->kind == ExprKind::kSelect; e = e->base)
    selects.insert(selects.begin(), e);
  std::string_view name =
      e->kind == ExprKind::kIdentifier ? e->text : std::string_view{};
  auto var = std::ranges::find(names.mod.variables, name, &RtlirVariable::name);
  const DataType* written =
      var != names.mod.variables.end() ? var->written_type : nullptr;
  size_t dims = 0;
  bool aggregate_element = false;
  if (written != nullptr) {
    dims = var->num_unpacked_dims;
    std::vector<std::string_view> followed;
    aggregate_element =
        IsUnpackedAggregate(FollowTypedefs(*written, names.typedefs, followed));
  }
  for (size_t i = 0; i < std::min(dims, selects.size()); ++i)
    if (selects[i]->index_end != nullptr)
      return ForceVariableTarget::kAggregate;
  if (selects.size() != dims)
    return selects.size() > dims ? ForceVariableTarget::kBits
                                 : ForceVariableTarget::kAggregate;
  return aggregate_element ? ForceVariableTarget::kAggregate
                           : ForceVariableTarget::kSingular;
}

static void CheckForceVariableTarget(const Expr* e, const ForceLhsNames& names,
                                     SourceLoc loc, DiagEngine& diag) {
  switch (ClassifyForceVariableTarget(e, names)) {
    case ForceVariableTarget::kAggregate:
      diag.Error(loc,
                 "unpacked array, structure or union is not a legal force LHS",
                 Subclause("10.6.2"));
      break;
    case ForceVariableTarget::kBits:
      diag.Error(loc,
                 "bit-select or part-select of a variable is not a "
                 "legal force LHS",
                 Subclause("10.6.2"));
      break;
    default:
      break;
  }
}

static void CheckForceLhsOperand(const Expr* e, const ForceLhsNames& names,
                                 SourceLoc loc, DiagEngine& diag) {
  if (e->kind == ExprKind::kConcatenation) {
    for (auto* el : e->elements) CheckForceLhsOperand(el, names, loc, diag);
    return;
  }
  if (e->kind != ExprKind::kSelect && e->kind != ExprKind::kIdentifier) return;
  auto base_name = LhsBaseName(e);
  if (base_name.empty()) return;
  if (names.net_names.count(base_name) == 0) {
    CheckForceVariableTarget(e, names, loc, diag);
  } else if (e->kind != ExprKind::kSelect) {
    return;
  } else if (names.nettype_net_names.count(base_name) != 0) {
    diag.Error(loc,
               "bit-select or part-select of a net with a user-defined "
               "nettype is not a legal force LHS",
               Subclause("10.6.2"));
  } else if (!SelectPathIsConstant(e, names.scope)) {
    diag.Error(loc,
               "bit-select or part-select of a net in a force LHS must be "
               "constant",
               Subclause("10.6.2"));
  }
}

void CheckForceLhs(const Stmt* s, const ForceLhsNames& names,
                   DiagEngine& diag) {
  if (!s) return;
  if (s->kind == StmtKind::kForce)
    CheckForceLhsOperand(s->lhs, names, s->range.start, diag);
  ForEachChildStmt(s,
                   [&](const Stmt* sub) { CheckForceLhs(sub, names, diag); });
}

static bool AnyExprUsesInterconnect(
    const std::vector<Expr*>& list,
    const std::unordered_set<std::string_view>& names) {
  for (auto* sub : list)
    if (ExprUsesInterconnect(sub, names)) return true;
  return false;
}

bool ExprUsesInterconnect(const Expr* e,
                          const std::unordered_set<std::string_view>& names) {
  if (!e) return false;
  if (e->kind == ExprKind::kIdentifier) return names.count(e->text) > 0;
  for (const Expr* sub : {e->lhs, e->rhs, e->condition, e->true_expr,
                          e->false_expr, e->base, e->index, e->index_end}) {
    if (ExprUsesInterconnect(sub, names)) return true;
  }
  return AnyExprUsesInterconnect(e->args, names) ||
         AnyExprUsesInterconnect(e->elements, names);
}

bool EventsUseInterconnect(const std::vector<EventExpr>& events,
                           const std::unordered_set<std::string_view>& names) {
  return std::ranges::any_of(events, [&](const EventExpr& event) {
    return ExprUsesInterconnect(event.signal, names) ||
           ExprUsesInterconnect(event.iff_condition, names);
  });
}

bool IsRealType(DataTypeKind k) {
  return k == DataTypeKind::kReal || k == DataTypeKind::kShortreal ||
         k == DataTypeKind::kRealtime;
}

using NameSet = std::unordered_set<std::string_view>;

static void CheckRealParamSelectNode(const Expr* e,
                                     const SelectOperands& operands,
                                     DiagEngine& diag) {
  auto name = ExprIdent(e->base);
  if (name.empty() || operands.parameters.count(name) == 0) return;
  const bool kIsBitSelect =
      !e->index_end && !e->is_part_select_plus && !e->is_part_select_minus;
  diag.Error(e->range.start,
             std::format("{} of a real parameter is illegal",
                         kIsBitSelect ? "bit-select" : "part-select"),
             Subclause("11.5.1"));
}

struct SelectChain {
  std::string_view name;
  size_t addresses = 0;
};

static SelectChain ResolveSelectChain(const Expr* e) {
  SelectChain chain;
  const Expr* n = e;
  while (n->kind == ExprKind::kSelect) {
    ++chain.addresses;
    n = n->base;
  }
  if (n->kind == ExprKind::kIdentifier) chain.name = n->text;
  return chain;
}

static void CheckElementSelectNode(const Expr* e, const SelectShapeMap& shapes,
                                   DiagEngine& diag) {
  if (e->base->kind != ExprKind::kSelect) return;
  SelectChain chain = ResolveSelectChain(e);
  if (chain.name.empty()) return;
  auto it = shapes.find(chain.name);
  if (it == shapes.end()) return;
  if (chain.addresses != it->second.addressable_dims + 1) return;
  diag.Error(e->range.start, "bit-select or part-select of a scalar is illegal",
             Subclause("11.5.1"));
}

void CheckRealSelect(const Expr* e, const SelectOperands& operands,
                     DiagEngine& diag) {
  if (!e) return;
  if (e->kind == ExprKind::kSelect && e->base) {
    CheckRealParamSelectNode(e, operands, diag);
    CheckElementSelectNode(e, operands.shapes, diag);
  }
  ForEachExprChild(e, [&](const Expr* child) {
    if (child != e->with_expr) CheckRealSelect(child, operands, diag);
  });
  if (e->with_expr == nullptr) return;
  const NameSet kParameters = WithoutIterator(operands.parameters, *e);
  const SelectShapeMap kShapes = WithoutIterator(operands.shapes, *e);
  CheckRealSelect(e->with_expr, SelectOperands{kParameters, kShapes}, diag);
}

static void CheckScalarSelectNode(const Expr* e, const NameSet& scalars,
                                  DiagEngine& diag) {
  auto name = ExprIdent(e->base);
  if (name.empty()) return;
  if (scalars.count(name) != 0)
    diag.Error(e->range.start,
               "bit-select or part-select of a scalar is illegal",
               Subclause("11.5.1"));
}

void CheckScalarSelect(const Expr* e, const NameSet& scalars,
                       DiagEngine& diag) {
  if (!e) return;
  if (e->kind == ExprKind::kSelect && e->base)
    CheckScalarSelectNode(e, scalars, diag);
  ForEachExprChild(e, [&](const Expr* child) {
    if (child != e->with_expr) CheckScalarSelect(child, scalars, diag);
  });
  if (e->with_expr == nullptr) return;
  CheckScalarSelect(e->with_expr, WithoutIterator(scalars, *e), diag);
}

static void CheckIndexedPartSelectWidthNode(const Expr* e,
                                            const ScopeMap& scope,
                                            DiagEngine& diag) {
  if (!e->index_end) return;
  if (!e->is_part_select_plus && !e->is_part_select_minus) return;
  auto width = ConstEvalInt(e->index_end, scope);
  if (!width.has_value()) {
    diag.Error(e->range.start,
               "indexed part-select width must be a constant expression",
               Subclause("11.5.1"));
    return;
  }
  if (*width <= 0)
    diag.Error(e->range.start,
               "indexed part-select width must be a positive constant",
               Subclause("11.5.1"));
}

void CheckIndexedPartSelectWidth(const Expr* e, const ScopeMap& scope,
                                 DiagEngine& diag) {
  if (!e) return;
  if (e->kind == ExprKind::kSelect && e->base)
    CheckIndexedPartSelectWidthNode(e, scope, diag);
  ForEachExprChild(e, [&](const Expr* child) {
    if (child != e->with_expr) CheckIndexedPartSelectWidth(child, scope, diag);
  });
  if (e->with_expr == nullptr) return;
  CheckIndexedPartSelectWidth(e->with_expr, WithoutIterator(scope, *e), diag);
}

void CheckScalarSelectStmt(const Stmt* s, const NameSet& scalars,
                           DiagEngine& diag) {
  if (!s) return;
  CheckScalarSelect(s->lhs, scalars, diag);
  CheckScalarSelect(s->rhs, scalars, diag);
  CheckScalarSelect(s->expr, scalars, diag);
  CheckScalarSelect(s->condition, scalars, diag);
  CheckScalarSelect(s->for_cond, scalars, diag);
  ForEachChildStmt(
      s, [&](const Stmt* sub) { CheckScalarSelectStmt(sub, scalars, diag); });
}

void CheckRealSelectStmt(const Stmt* s, const SelectOperands& operands,
                         DiagEngine& diag) {
  if (!s) return;
  CheckRealSelect(s->lhs, operands, diag);
  CheckRealSelect(s->rhs, operands, diag);
  CheckRealSelect(s->expr, operands, diag);
  CheckRealSelect(s->condition, operands, diag);
  CheckRealSelect(s->for_cond, operands, diag);
  ForEachChildStmt(
      s, [&](const Stmt* sub) { CheckRealSelectStmt(sub, operands, diag); });
}

void CheckIndexedPartSelectWidthStmt(const Stmt* s, const ScopeMap& scope,
                                     DiagEngine& diag) {
  const ProceduralNames kOuter{
      .constants = scope, .variables = {}, .locals = {}};
  ForEachStmtWithNames(
      s, kOuter, [&](const Stmt& at, const ProceduralNames& names) {
        for (const Expr* e :
             {at.lhs, at.rhs, at.expr, at.condition, at.for_cond}) {
          CheckIndexedPartSelectWidth(e, names.constants, diag);
        }
      });
}

bool ExprContainsIdent(const Expr* e, std::string_view name) {
  if (!e) return false;
  if (e->kind == ExprKind::kIdentifier && e->text == name) return true;
  return AnyExprChild(
      e, [name](const Expr* child) { return ExprContainsIdent(child, name); });
}

NettypeResolutionRule ValidateNettypeResolutionFunction(
    const NettypeResolutionSig& sig) {
  if (!sig.return_type_matches_nettype)
    return NettypeResolutionRule::kReturnType;
  if (!sig.single_input_argument) return NettypeResolutionRule::kArgumentCount;
  if (!sig.argument_is_input) return NettypeResolutionRule::kArgumentDirection;
  if (!sig.argument_is_dynamic_array)
    return NettypeResolutionRule::kArgumentIsDynamicArray;
  if (!sig.argument_element_type_matches)
    return NettypeResolutionRule::kArgumentElementType;
  if (!sig.is_automatic) return NettypeResolutionRule::kAutomaticLifetime;
  if (sig.is_class_method && !sig.is_static_method)
    return NettypeResolutionRule::kClassStaticMethod;
  return NettypeResolutionRule::kConforming;
}

}  // namespace delta
