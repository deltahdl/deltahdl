#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_array_shape.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_classes_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/net_data_type.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_eval.h"
#include "elaborator/value_kind.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct ArrayAssignPair {
  const Elaborator::VarArrayInfo& l;
  const Elaborator::VarArrayInfo& r;
  const Expr* lhs;
  const Expr* rhs;
  SourceLoc loc;
};

bool BothFixedMultiDim(const Elaborator::VarArrayInfo& l,
                       const Elaborator::VarArrayInfo& r) {
  return !l.is_dynamic && !r.is_dynamic && !l.is_assoc && !r.is_assoc &&
         l.dim_sizes.size() == r.dim_sizes.size() && l.dim_sizes.size() > 1;
}

void ReportFasterVaryingDimMismatchAt(const ArrayAssignPair& p, size_t i,
                                      DiagEngine& diag) {
  diag.Error(p.loc,
             std::format("faster-varying array dimension size mismatch in "
                         "assignment ('{}' dim {} is {}, '{}' dim {} is {})",
                         p.lhs->text, i, p.l.dim_sizes[i], p.rhs->text, i,
                         p.r.dim_sizes[i]),
             Subclause("7.6"));
}

bool ReportFasterVaryingDimMismatch(const ArrayAssignPair& p,
                                    DiagEngine& diag) {
  if (!BothFixedMultiDim(p.l, p.r)) return false;
  for (size_t i = 1; i < p.l.dim_sizes.size(); ++i) {
    if (p.l.dim_sizes[i] != p.r.dim_sizes[i]) {
      ReportFasterVaryingDimMismatchAt(p, i, diag);
      return true;
    }
  }
  return false;
}

bool ReportFasterVaryingDimMismatchVarOuter(const ArrayAssignPair& p,
                                            DiagEngine& diag) {
  const Elaborator::VarArrayInfo& l = p.l;
  const Elaborator::VarArrayInfo& r = p.r;
  bool l_var_outer = (l.is_dynamic || l.is_queue) && !l.is_assoc;
  bool r_var_outer = (r.is_dynamic || r.is_queue) && !r.is_assoc;
  if (!l_var_outer || !r_var_outer) return false;
  if (l.num_unpacked_dims != r.num_unpacked_dims) return false;
  if (l.num_unpacked_dims < 2) return false;
  if (l.dim_sizes.size() != l.num_unpacked_dims - 1) return false;
  if (r.dim_sizes.size() != r.num_unpacked_dims - 1) return false;
  for (size_t i = 0; i < l.dim_sizes.size(); ++i) {
    if (l.dim_sizes[i] != r.dim_sizes[i]) {
      diag.Error(
          p.loc,
          std::format("faster-varying array dimension size mismatch in "
                      "assignment ('{}' dim {} is {}, '{}' dim {} is {})",
                      p.lhs->text, i + 1, l.dim_sizes[i], p.rhs->text, i + 1,
                      r.dim_sizes[i]),
          Subclause("7.6"));
      return true;
    }
  }
  return false;
}

bool ReportAssocKindMismatch(const Elaborator::VarArrayInfo& l,
                             const Elaborator::VarArrayInfo& r, SourceLoc loc,
                             const TypedefMap& typedefs, DiagEngine& diag) {
  if (l.is_assoc != r.is_assoc) {
    diag.Error(loc,
               "associative array cannot be assigned to or from a "
               "non-associative array",
               Subclause("7.9.9"));
    return true;
  }
  if (l.is_assoc &&
      !IndexTypesMatch(l.assoc_index_dim, r.assoc_index_dim, typedefs)) {
    diag.Error(loc, "associative array index type mismatch in assignment",
               Subclause("7.9.9"));
    return true;
  }
  return false;
}

bool ReportUnpackedDimCountMismatch(const ArrayAssignPair& p,
                                    DiagEngine& diag) {
  if (p.l.num_unpacked_dims != p.r.num_unpacked_dims) {
    diag.Error(p.loc,
               std::format("array assignment requires the same number of "
                           "unpacked dimensions ('{}' has {}, '{}' has {})",
                           p.lhs->text, p.l.num_unpacked_dims, p.rhs->text,
                           p.r.num_unpacked_dims),
               Subclause("7.6"));
    return true;
  }
  return false;
}

bool ReportElementTypeMismatch(const ArrayAssignPair& p, DiagEngine& diag) {
  if (!ElementTypesEquivalent(p.l.Element(), p.r.Element())) {
    diag.Error(p.loc,
               std::format("array element type mismatch in assignment "
                           "('{}' vs '{}')",
                           p.lhs->text, p.rhs->text),
               Subclause("7.6"));
    return true;
  }
  return false;
}

bool ReportFixedSizeMismatch(const ArrayAssignPair& p, DiagEngine& diag) {
  if (p.l.unpacked_size > 0 && !p.l.is_dynamic && p.r.unpacked_size > 0 &&
      !p.r.is_dynamic && p.l.unpacked_size != p.r.unpacked_size) {
    diag.Error(p.loc,
               std::format("array size mismatch: '{}' has {} elements but "
                           "'{}' has {}",
                           p.lhs->text, p.l.unpacked_size, p.rhs->text,
                           p.r.unpacked_size),
               Subclause("7.6"));
    return true;
  }
  return false;
}

bool ReportArrayShapeMismatch(const ArrayAssignPair& p,
                              const TypedefMap& typedefs, DiagEngine& diag) {
  if (ReportAssocKindMismatch(p.l, p.r, p.loc, typedefs, diag)) return true;
  if (ReportUnpackedDimCountMismatch(p, diag)) return true;
  if (ReportElementTypeMismatch(p, diag)) return true;
  if (ReportFixedSizeMismatch(p, diag)) return true;
  return false;
}

using ArrayInfos =
    std::unordered_map<std::string_view, Elaborator::VarArrayInfo>;

struct ArrayScope {
  const ArrayInfos& module;
  std::unordered_map<std::string_view, std::optional<Elaborator::VarArrayInfo>>
      local = {};
  std::unordered_set<std::string_view> packed = {};

  [[nodiscard]] const Elaborator::VarArrayInfo* Find(
      std::string_view name) const {
    auto lit = local.find(name);
    if (lit != local.end()) return lit->second ? &*lit->second : nullptr;
    auto mit = module.find(name);
    return mit != module.end() ? &mit->second : nullptr;
  }
};

struct ArrayAssignScan {
  const std::unordered_set<std::string_view>& packed_array_vars;
  const TypeShapeTables& tables;
  const std::unordered_set<std::string_view>& aggregate_typedefs;
  DiagEngine& diag;
};

std::optional<uint32_t> ConstantSliceWidth(const Expr* sel) {
  if (sel->is_part_select_plus || sel->is_part_select_minus) {
    auto width = ConstEvalInt(sel->index_end);
    if (!width) return std::nullopt;
    return static_cast<uint32_t>(*width);
  }
  auto left = ConstEvalInt(sel->index);
  auto right = ConstEvalInt(sel->index_end);
  if (!left || !right) return std::nullopt;
  return static_cast<uint32_t>(std::abs(*left - *right) + 1);
}

std::optional<Elaborator::VarArrayInfo> OperandArrayInfo(
    const Expr* e, const ArrayScope& arrays, const Expr*& root) {
  const Expr* last = e->kind == ExprKind::kSelect ? e : nullptr;
  size_t selects = 0;
  for (; e->kind == ExprKind::kSelect; e = e->base) ++selects;
  if (e->kind != ExprKind::kIdentifier) return std::nullopt;
  const Elaborator::VarArrayInfo* found = arrays.Find(e->text);
  if (found == nullptr) return std::nullopt;
  root = e;
  const Elaborator::VarArrayInfo& whole = *found;
  if (selects == 0) return whole;
  const auto& shape = whole.unpacked_shape;
  bool sliced = last->index_end != nullptr;
  size_t kept = sliced ? selects - 1 : selects;
  if (kept >= shape.size()) return std::nullopt;
  std::vector<std::optional<uint32_t>> sizes(
      shape.begin() + static_cast<std::ptrdiff_t>(kept), shape.end());
  if (sliced) sizes.front() = ConstantSliceWidth(last);
  Elaborator::VarArrayInfo part = whole;
  part.dim_sizes.clear();
  for (const std::optional<uint32_t>& size : sizes) {
    if (!size) return std::nullopt;
    part.dim_sizes.push_back(*size);
  }
  part.unpacked_size = part.dim_sizes.front();
  part.num_unpacked_dims = static_cast<uint32_t>(part.dim_sizes.size());
  part.is_dynamic = false;
  part.is_assoc = false;
  part.is_queue = false;
  part.elements_are_queues = false;
  part.declared_dims.clear();
  part.unpacked_shape = std::move(sizes);
  return part;
}

}  // namespace

namespace {

void CheckArrayOperands(const Expr* lhs, const Expr* rhs, SourceLoc loc,
                        const ArrayScope& arrays, const ArrayAssignScan& scan) {
  if (!lhs || !rhs) return;
  const Expr* lhs_root = nullptr;
  const Expr* rhs_root = nullptr;
  auto l = OperandArrayInfo(lhs, arrays, lhs_root);
  auto r = OperandArrayInfo(rhs, arrays, rhs_root);
  if (!l || !r) {
    const bool kPackedSource =
        rhs->kind == ExprKind::kIdentifier &&
        (arrays.local.contains(rhs->text)
             ? arrays.packed.contains(rhs->text)
             : scan.packed_array_vars.contains(rhs->text));
    if (l && kPackedSource) {
      scan.diag.Error(
          loc,
          std::format("packed array '{}' cannot be directly assigned to "
                      "unpacked array '{}' without an explicit cast",
                      rhs->text, lhs_root->text),
          Subclause("7.6"));
    }
    return;
  }
  const ArrayAssignPair kPair{*l, *r, lhs_root, rhs_root, loc};

  if (ReportArrayShapeMismatch(kPair, scan.tables.typedefs, scan.diag)) return;
  if (ReportFasterVaryingDimMismatch(kPair, scan.diag)) return;
  if (ReportFasterVaryingDimMismatchVarOuter(kPair, scan.diag)) return;
}

void CheckInitializer(std::string_view name, const Expr* init, SourceLoc loc,
                      const ArrayScope& arrays, const ArrayAssignScan& scan) {
  Expr target;
  target.kind = ExprKind::kIdentifier;
  target.text = name;
  CheckArrayOperands(&target, init, loc, arrays, scan);
}

Elaborator::VarArrayInfo DeclaredArrayInfo(const DataType& type,
                                           const std::vector<Expr*>& dims,
                                           const ArrayAssignScan& scan) {
  const TypedefMap& typedefs = scan.tables.typedefs;
  Elaborator::VarArrayInfo info;
  info.elem_type = ElementKindThroughTypedefs(type, typedefs);
  info.elem_type_name = ElementTypeIdentity(type, typedefs);
  info.elem_width = EvalTypeWidth(type, typedefs);
  info.elem_is_signed = IsSignedType(type, typedefs);
  info.elem_is_4state = Is4stateType(type, typedefs);
  info.elem_aggregate = ElementAggregate(type, typedefs);
  info.elem_unpacked_shape =
      ElementUnpackedShape(type, typedefs, scan.tables.typedef_dims, {});
  info.num_unpacked_dims = static_cast<uint32_t>(dims.size());
  info.unpacked_shape =
      UnpackedShapeOf(type, dims, scan.aggregate_typedefs, ScopeMap{});
  const Expr* first = dims.front();
  info.is_dynamic = first == nullptr;
  info.is_queue = first != nullptr && IsQueueDim(first);
  info.is_assoc = !info.is_dynamic && !info.is_queue &&
                  !IsFixedSizeUnpackedDim(first, scan.tables);
  if (info.is_assoc) info.assoc_index_dim = first;
  info.unpacked_size = static_cast<uint32_t>(
      info.is_dynamic ? 0 : ComputeDimSize(first, ScopeMap{}).value_or(0));
  for (const std::optional<uint32_t>& size : info.unpacked_shape) {
    if (size) info.dim_sizes.push_back(*size);
  }
  return info;
}

void Declare(std::string_view name, const DataType& type,
             const std::vector<Expr*>& dims, ArrayScope& arrays,
             const ArrayAssignScan& scan) {
  if (dims.empty()) {
    arrays.local[name] = std::nullopt;
    if (type.packed_dim_left != nullptr) {
      arrays.packed.insert(name);
    } else {
      arrays.packed.erase(name);
    }
  } else {
    arrays.packed.erase(name);
    arrays.local[name] = DeclaredArrayInfo(type, dims, scan);
  }
}

void WalkArrayAssignments(const Stmt* s, ArrayScope& arrays,
                          const ArrayAssignScan& scan) {
  if (!s) return;
  if (s->kind == StmtKind::kVarDecl) {
    Declare(s->var_name, s->var_decl_type, s->var_unpacked_dims, arrays, scan);
    if (s->var_init != nullptr) {
      CheckInitializer(s->var_name, s->var_init, s->range.start, arrays, scan);
    }
  }
  if (s->kind == StmtKind::kBlockingAssign ||
      s->kind == StmtKind::kNonblockingAssign) {
    CheckArrayOperands(s->lhs, s->rhs, s->range.start, arrays, scan);
  }
  ForEachChildStmt(s, [&arrays, &scan](Stmt* const& sub) {
    WalkArrayAssignments(sub, arrays, scan);
  });
}

void WalkSubroutine(const ModuleItem& item, const ArrayScope& outer,
                    const ArrayAssignScan& scan) {
  ArrayScope arrays = outer;
  for (const FunctionArg& arg : item.func_args) {
    Declare(arg.name, arg.data_type, arg.unpacked_dims, arrays, scan);
  }
  for (const Stmt* s : item.func_body_stmts) {
    WalkArrayAssignments(s, arrays, scan);
  }
}

struct ScopeWalk {
  const ArrayAssignScan& scan;
  const CompilationUnit* unit;
  const std::vector<ModuleItem*>& site_items;
  const std::vector<ClassDecl*>* site_classes;
};

const ClassDecl* ClassAtSite(std::string_view name, const ScopeWalk& walk) {
  for (const ModuleItem* item : walk.site_items) {
    if (item->kind == ModuleItemKind::kClassDecl &&
        item->class_decl->name == name)
      return item->class_decl;
  }
  if (walk.site_classes == nullptr) return nullptr;
  for (const ClassDecl* cls : *walk.site_classes) {
    if (cls->name == name) return cls;
  }
  return nullptr;
}

ArrayScope ClassArrays(const ClassDecl& cls, const ArrayScope& outer,
                       const ScopeWalk& walk) {
  std::vector<const ClassDecl*> chain;
  for (const ClassDecl* walked = &cls;
       walked != nullptr && std::ranges::find(chain, walked) == chain.end();
       walked = FindBaseClass(walked, walk.unit)) {
    chain.push_back(walked);
  }
  ArrayScope arrays = outer;
  for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
    for (const ClassMember* member : (*it)->members) {
      if (member->kind == ClassMemberKind::kProperty) {
        Declare(member->name, member->data_type, member->unpacked_dims, arrays,
                walk.scan);
      }
    }
  }
  return arrays;
}

void WalkClassArrays(const ClassDecl& cls, const ArrayScope& outer,
                     const ScopeWalk& walk) {
  const ArrayScope kArrays = ClassArrays(cls, outer, walk);
  for (const ClassMember* member : cls.members) {
    if (member->kind == ClassMemberKind::kProperty &&
        member->init_expr != nullptr) {
      CheckInitializer(member->name, member->init_expr, member->loc, kArrays,
                       walk.scan);
    } else if (member->kind == ClassMemberKind::kMethod &&
               member->method != nullptr) {
      WalkSubroutine(*member->method, kArrays, walk.scan);
    } else if (member->kind == ClassMemberKind::kClassDecl &&
               member->nested_class != nullptr) {
      WalkClassArrays(*member->nested_class, kArrays, walk);
    }
  }
}

void WalkScopeSubroutine(const ModuleItem& item, const ArrayScope& arrays,
                         const ScopeWalk& walk) {
  if (item.method_class.empty()) {
    WalkSubroutine(item, arrays, walk.scan);
    return;
  }
  const ClassDecl* cls = ClassAtSite(item.method_class, walk);
  if (cls != nullptr)
    WalkSubroutine(item, ClassArrays(*cls, arrays, walk), walk.scan);
}

void WalkScopeItem(const ModuleItem& item, ArrayScope& arrays,
                   const ScopeWalk& walk, bool declares);

void WalkGenerateArrays(const ModuleItem& item, const ArrayScope& outer,
                        const ScopeWalk& walk) {
  const auto kWalkBody = [&](const std::vector<ModuleItem*>& body) {
    ArrayScope inner = outer;
    for (const ModuleItem* child : body)
      WalkScopeItem(*child, inner, walk, true);
  };
  kWalkBody(item.gen_body);
  if (item.gen_else != nullptr) kWalkBody({item.gen_else});
  for (const GenerateCaseItem& branch : item.gen_case_items)
    kWalkBody(branch.body);
}

void WalkScopeItem(const ModuleItem& item, ArrayScope& arrays,
                   const ScopeWalk& walk, bool declares) {
  if (item.kind == ModuleItemKind::kVarDecl) {
    if (declares)
      Declare(item.name, item.data_type, item.unpacked_dims, arrays, walk.scan);
    if (item.init_expr != nullptr)
      CheckInitializer(item.name, item.init_expr, item.loc, arrays, walk.scan);
  } else if (item.kind == ModuleItemKind::kContAssign) {
    CheckArrayOperands(item.assign_lhs, item.assign_rhs, item.loc, arrays,
                       walk.scan);
  } else if (IsProceduralItemKind(item.kind)) {
    ArrayScope inner = arrays;
    WalkArrayAssignments(item.body, inner, walk.scan);
  } else if (item.kind == ModuleItemKind::kFunctionDecl ||
             item.kind == ModuleItemKind::kTaskDecl) {
    WalkScopeSubroutine(item, arrays, walk);
  } else if (item.kind == ModuleItemKind::kClassDecl) {
    WalkClassArrays(*item.class_decl, arrays, walk);
  } else {
    WalkGenerateArrays(item, arrays, walk);
  }
}

void WalkUnitScope(const std::vector<ModuleItem*>& items,
                   const std::vector<ClassDecl*>* classes,
                   const ArrayAssignScan& scan, const CompilationUnit* unit) {
  const ArrayInfos kNoArrays;
  const ScopeWalk kWalk{
      .scan = scan, .unit = unit, .site_items = items, .site_classes = classes};
  ArrayScope arrays{kNoArrays};
  for (const ModuleItem* item : items)
    WalkScopeItem(*item, arrays, kWalk, true);
  if (classes == nullptr) return;
  for (const ClassDecl* cls : *classes) WalkClassArrays(*cls, arrays, kWalk);
}

}  // namespace

void Elaborator::ValidateArrayAssignments(const ModuleDecl* decl) {
  const TypeShapeTables kShapeTables{typedefs_, td_array_dims_, class_names_};
  const ArrayAssignScan kScan{packed_array_vars_, kShapeTables,
                              aggregate_typedef_names_, diag_};
  const ScopeWalk kWalk{.scan = kScan,
                        .unit = unit_,
                        .site_items = decl->items,
                        .site_classes = nullptr};
  ArrayScope module_arrays{var_array_info_};
  for (const auto* item : decl->items)
    WalkScopeItem(*item, module_arrays, kWalk, false);
}

void Elaborator::ValidateArrayAssignmentsInUnitScopes() {
  const std::unordered_set<std::string_view> kNoPackedVars;
  const TypeShapeTables kShapeTables{typedefs_, td_array_dims_, class_names_};
  const ArrayAssignScan kScan{kNoPackedVars, kShapeTables,
                              aggregate_typedef_names_, diag_};
  WalkUnitScope(unit_->cu_items, &unit_->classes, kScan, unit_);
  for (const PackageDecl* pkg : unit_->packages)
    WalkUnitScope(pkg->items, nullptr, kScan, unit_);
}

bool IsSliceSelect(const Expr* e) {
  if (!e || e->kind != ExprKind::kSelect) return false;
  return e->is_part_select_plus || e->is_part_select_minus || e->index_end;
}

static void CheckAssocSliceExpr(
    const Expr* e, const std::unordered_set<std::string_view>& assoc_names,
    DiagEngine& diag) {
  if (!e) return;
  if (IsSliceSelect(e) && e->base && e->base->kind == ExprKind::kIdentifier) {
    if (assoc_names.count(e->base->text)) {
      diag.Error(e->range.start, "slice is not allowed on an associative array",
                 Subclause("7.4.6"));
    }
  }
  CheckAssocSliceExpr(e->lhs, assoc_names, diag);
  CheckAssocSliceExpr(e->rhs, assoc_names, diag);
  CheckAssocSliceExpr(e->base, assoc_names, diag);
  CheckAssocSliceExpr(e->index, assoc_names, diag);
  CheckAssocSliceExpr(e->index_end, assoc_names, diag);
  CheckAssocSliceExpr(e->condition, assoc_names, diag);
  CheckAssocSliceExpr(e->true_expr, assoc_names, diag);
  CheckAssocSliceExpr(e->false_expr, assoc_names, diag);
  for (const auto* elem : e->elements) {
    CheckAssocSliceExpr(elem, assoc_names, diag);
  }
}

static void WalkStmtsForAssocSlice(
    const Stmt* s, const std::unordered_set<std::string_view>& assoc_names,
    DiagEngine& diag) {
  if (!s) return;
  CheckAssocSliceExpr(s->lhs, assoc_names, diag);
  CheckAssocSliceExpr(s->rhs, assoc_names, diag);
  CheckAssocSliceExpr(s->expr, assoc_names, diag);
  CheckAssocSliceExpr(s->condition, assoc_names, diag);
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    WalkStmtsForAssocSlice(sub, assoc_names, diag);
  });
}

void Elaborator::ValidateAssocArraySlices(const ModuleDecl* decl) {
  std::unordered_set<std::string_view> assoc_names;
  for (const auto& [kName, kInfo] : var_array_info_) {
    if (kInfo.is_assoc) assoc_names.insert(kName);
  }
  if (assoc_names.empty()) return;
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kContAssign) {
      CheckAssocSliceExpr(item->assign_lhs, assoc_names, diag_);
      CheckAssocSliceExpr(item->assign_rhs, assoc_names, diag_);
    }
    bool is_proc = IsProceduralItemKind(item->kind);
    if (is_proc && item->body) {
      WalkStmtsForAssocSlice(item->body, assoc_names, diag_);
    }
  }
}

bool IsNonintegralIndex(const Expr* idx, const ValueScope& values) {
  if (!idx) return false;
  return KindOfValue(idx, values) == ValueKind::kReal;
}

static void CheckWildcardTraversalExpr(
    const Expr* e, const std::unordered_set<std::string_view>& wildcard_names,
    const ValueScope& values, DiagEngine& diag) {
  if (!e) return;
  if (e->kind == ExprKind::kSelect && e->base &&
      e->base->kind == ExprKind::kIdentifier &&
      IsNonintegralIndex(e->index, values) &&
      wildcard_names.count(e->base->text)) {
    diag.Error(e->index->range.start,
               std::format("nonintegral index is not allowed on wildcard "
                           "associative array '{}'",
                           e->base->text),
               Subclause("7.8.1"));
  }
  CheckWildcardTraversalExpr(e->lhs, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(e->rhs, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(e->base, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(e->index, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(e->index_end, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(e->condition, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(e->true_expr, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(e->false_expr, wildcard_names, values, diag);
  for (const auto* elem : e->elements) {
    CheckWildcardTraversalExpr(elem, wildcard_names, values, diag);
  }
}

static void WalkStmtsForWildcardTraversal(
    const Stmt* s, const std::unordered_set<std::string_view>& wildcard_names,
    const ValueScope& values, DiagEngine& diag) {
  if (!s) return;
  std::string_view foreach_array;
  if (s->kind == StmtKind::kForeach && s->expr) {
    if (s->expr->kind == ExprKind::kIdentifier) {
      foreach_array = s->expr->text;
    } else if (s->expr->kind == ExprKind::kMemberAccess && s->expr->rhs) {
      foreach_array = s->expr->rhs->text;
    }
  }
  if (!foreach_array.empty() && wildcard_names.count(foreach_array)) {
    diag.Error(s->range.start,
               std::format("wildcard associative array '{}' may not be used in "
                           "a foreach loop",
                           foreach_array),
               Subclause("7.8.1"));
  }
  CheckWildcardTraversalExpr(s->lhs, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(s->rhs, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(s->expr, wildcard_names, values, diag);
  CheckWildcardTraversalExpr(s->condition, wildcard_names, values, diag);
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    WalkStmtsForWildcardTraversal(sub, wildcard_names, values, diag);
  });
}

void Elaborator::ValidateAssocWildcardTraversal(const ModuleDecl* decl) {
  std::unordered_set<std::string_view> wildcard_names;
  for (const auto& [kName, kInfo] : var_array_info_) {
    if (kInfo.is_assoc && kInfo.assoc_index_type == "*")
      wildcard_names.insert(kName);
  }
  if (wildcard_names.empty()) return;
  const ValueScope kValues{var_types_,  var_named_types_, var_array_info_,
                           func_decls_, typedefs_,        class_names_};
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kContAssign) {
      CheckWildcardTraversalExpr(item->assign_lhs, wildcard_names, kValues,
                                 diag_);
      CheckWildcardTraversalExpr(item->assign_rhs, wildcard_names, kValues,
                                 diag_);
    }
    bool is_proc = IsProceduralItemKind(item->kind);
    if (is_proc && item->body) {
      WalkStmtsForWildcardTraversal(item->body, wildcard_names, kValues, diag_);
    }
  }
}

}  // namespace delta
