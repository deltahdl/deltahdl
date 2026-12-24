#include "elaborator/new_placement.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/elaborator_call_targets_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/net_data_type.h"
#include "elaborator/queue_dim.h"
#include "elaborator/scoped_array_shape.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct DeclaredShape {
  const DataType* type;
  const std::vector<Expr*>* dims;
};

using DeclaredShapes = std::unordered_map<std::string_view, DeclaredShape>;

struct NewCheck {
  const TypeShapeTables& tables;
  DiagEngine& diag;
};

}  // namespace

bool IsNewConstructor(const Expr* e) {
  return e->kind == ExprKind::kCall && e->text == "new";
}

bool HasArraySize(const Expr* constructor) {
  return !constructor->args.empty() && !constructor->has_arg_list;
}

void ReportUnsizedNew(const Expr& target, const Expr* value,
                      const DataScope& scope, DiagEngine& diag) {
  if (value == nullptr || !IsNewConstructor(value) || HasArraySize(value))
    return;
  const std::optional<ScopedShape> kShape =
      ShapeInScope(target, scope, ScopedIterator{});
  if (!kShape || kShape->dims.empty() ||
      DimKindInScope(kShape->dims.front(), scope) != UnpackedKind::kDynamic) {
    return;
  }
  diag.Error(value->range.start,
             std::format("'new' is assigned to {}, a dynamic array, without a "
                         "size in square brackets",
                         kShape->named),
             Subclause("7.5.1"));
}

void ReportUnsizedNewIn(std::string_view declared, const Expr* value,
                        const DataScope& scope, DiagEngine& diag) {
  Expr name;
  name.kind = ExprKind::kIdentifier;
  name.text = declared;
  ReportUnsizedNew(name, value, scope, diag);
}

static const Expr* NewWithin(const Expr* e) {
  if (e == nullptr) return nullptr;
  if (IsNewConstructor(e)) return e;
  if (e->kind == ExprKind::kCall) return nullptr;
  const Expr* found = nullptr;
  AnyExprChild(e, [&found](const Expr* child) {
    found = NewWithin(child);
    return found != nullptr;
  });
  return found;
}

static void ReportMisplacedNew(const Expr* where, DiagEngine& diag) {
  diag.Error(where->range.start,
             "'new' stands only as the whole right-hand side of a blocking "
             "assignment or a declaration assignment",
             Subclause("7.5.1"));
}

static void CheckNoNew(const Expr* rhs, DiagEngine& diag) {
  if (const Expr* found = NewWithin(rhs)) ReportMisplacedNew(found, diag);
}

static bool IsEnumOrChandle(const DataType& type, const TypedefMap& typedefs) {
  const DataType* meant = &type;
  if (type.kind == DataTypeKind::kNamed) {
    auto named = typedefs.find(NamedTypeKey(type));
    if (named == typedefs.end()) return false;
    meant = &named->second;
  }
  return meant->kind == DataTypeKind::kEnum ||
         meant->kind == DataTypeKind::kChandle;
}

static bool NewCannotConstruct(const DeclaredShape& shape, size_t depth,
                               const TypeShapeTables& tables) {
  if (depth < shape.dims->size()) {
    const Expr* dim = (*shape.dims)[depth];
    return dim != nullptr && !IsQueueDim(dim);
  }
  if (shape.type->kind != DataTypeKind::kNamed) return true;
  const UnpackedArrayType kWhole =
      WithTypedefDims(*shape.type, *shape.dims, tables);
  return depth >= kWhole.dims.size() &&
         IsEnumOrChandle(kWhole.element, tables.typedefs);
}

static void CheckAssignedNew(const Expr* lhs, std::string_view declared,
                             const Expr* rhs, const DeclaredShapes& shapes,
                             const NewCheck& check) {
  const Expr* found = NewWithin(rhs);
  if (found == nullptr) return;
  if (found != rhs) {
    ReportMisplacedNew(found, check.diag);
    return;
  }
  size_t depth = 0;
  for (; lhs != nullptr && lhs->kind == ExprKind::kSelect; lhs = lhs->base) {
    ++depth;
  }
  if (lhs != nullptr && lhs->kind == ExprKind::kIdentifier)
    declared = lhs->text;
  auto it = shapes.find(declared);
  if (it == shapes.end() ||
      !NewCannotConstruct(it->second, depth, check.tables))
    return;
  check.diag.Error(rhs->range.start,
                   std::format("'new' is assigned to '{}', which is neither a "
                               "dynamic array nor a class handle",
                               declared),
                   Subclause("7.5.1"));
}

static bool DeclaresVariables(const Stmt* s) {
  const auto kDeclares = [](const Stmt* sub) {
    return sub->kind == StmtKind::kVarDecl;
  };
  return std::ranges::any_of(s->stmts, kDeclares) ||
         std::ranges::any_of(s->fork_stmts, kDeclares) ||
         !s->for_init_types.empty();
}

static void DeclareLoopVariables(const Stmt* loop, DeclaredShapes& shapes) {
  static const std::vector<Expr*> kNoDims;
  for (size_t k = 0; k < loop->for_init_types.size(); ++k) {
    if (loop->for_init_types[k].kind == DataTypeKind::kImplicit) continue;
    shapes[loop->for_inits[k]->lhs->text] = {&loop->for_init_types[k],
                                             &kNoDims};
  }
}

static void CheckStmt(const Stmt* s, DeclaredShapes& shapes,
                      const NewCheck& check);

static void CheckChildStmts(const Stmt* s, DeclaredShapes& shapes,
                            const NewCheck& check) {
  ForEachChildStmt(s, [&shapes, &check](Stmt* const& sub) {
    CheckStmt(sub, shapes, check);
  });
}

static void CheckStmt(const Stmt* s, DeclaredShapes& shapes,
                      const NewCheck& check) {
  if (s == nullptr) return;
  DiagEngine& diag = check.diag;
  switch (s->kind) {
    case StmtKind::kVarDecl:
      shapes[s->var_name] = {&s->var_decl_type, &s->var_unpacked_dims};
      if (s->var_init != nullptr) {
        CheckAssignedNew(nullptr, s->var_name, s->var_init, shapes, check);
      }
      break;
    case StmtKind::kBlockingAssign:
      if ((s->delay != nullptr || !s->events.empty()) &&
          NewWithin(s->rhs) == s->rhs) {
        diag.Error(s->range.start,
                   "an assignment of 'new' takes no intra-assignment delay "
                   "or event control",
                   Subclause("10.4"));
      }
      CheckAssignedNew(s->lhs, {}, s->rhs, shapes, check);
      break;
    case StmtKind::kNonblockingAssign:
      CheckNoNew(s->rhs, diag);
      break;
    default:
      break;
  }
  if (!DeclaresVariables(s)) {
    CheckChildStmts(s, shapes, check);
    return;
  }
  DeclaredShapes inner = shapes;
  DeclareLoopVariables(s, inner);
  CheckChildStmts(s, inner, check);
}

static void CheckSubroutine(const ModuleItem* item, DeclaredShapes shapes,
                            const NewCheck& check) {
  for (const FunctionArg& arg : item->func_args) {
    shapes[arg.name] = {&arg.data_type, &arg.unpacked_dims};
  }
  for (const Stmt* s : item->func_body_stmts) CheckStmt(s, shapes, check);
}

void CheckNewPlacement(const ModuleDecl* decl, const TypeShapeTables& tables,
                       DiagEngine& diag) {
  const NewCheck kCheck{.tables = tables, .diag = diag};
  DeclaredShapes module_shapes;
  for (const ModuleItem* item : decl->items) {
    if (item->kind != ModuleItemKind::kVarDecl) continue;
    module_shapes[item->name] = {&item->data_type, &item->unpacked_dims};
    if (item->init_expr != nullptr) {
      CheckAssignedNew(nullptr, item->name, item->init_expr, module_shapes,
                       kCheck);
    }
  }
  for (const ModuleItem* item : decl->items) {
    if (item->kind == ModuleItemKind::kContAssign) {
      CheckNoNew(item->assign_rhs, diag);
    } else if (IsProceduralItemKind(item->kind)) {
      DeclaredShapes shapes = module_shapes;
      CheckStmt(item->body, shapes, kCheck);
    } else if (item->kind == ModuleItemKind::kFunctionDecl ||
               item->kind == ModuleItemKind::kTaskDecl) {
      CheckSubroutine(item, module_shapes, kCheck);
    }
  }
}

}  // namespace delta
