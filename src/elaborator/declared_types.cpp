#include "elaborator/declared_types.h"

#include <algorithm>
#include <functional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "elaborator/aggregate_shape.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/net_data_type.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

static void VisitTypedef(const ModuleItem* item, const DeclaredTypeVisit& visit,
                         const LocalScope* locals) {
  const bool kIsNettype = item->kind == ModuleItemKind::kNettypeDecl;
  visit({item->typedef_type, item->unpacked_dims, item->loc,
         kIsNettype ? item : nullptr, locals});
}

static void NoteEnumConstants(const DataType& type, LocalScope& scope) {
  for (const EnumMember& m : EnumMembersWrittenIn(type))
    scope.constants.push_back(m.name);
}

static bool DeclaresType(const ModuleItem* item) {
  return item->kind == ModuleItemKind::kTypedef ||
         item->kind == ModuleItemKind::kNettypeDecl;
}

static void NoteBlockItem(const Stmt* s, LocalScope& scope) {
  if (s == nullptr) return;
  if (s->kind == StmtKind::kVarDecl) {
    if (s->var_is_param) scope.constants.push_back(s->var_name);
    NoteEnumConstants(s->var_decl_type, scope);
  }
  if (s->kind != StmtKind::kBlockItemDecl ||
      s->decl_item->kind != ModuleItemKind::kTypedef)
    return;
  scope.typedefs.push_back(s->decl_item);
  NoteEnumConstants(s->decl_item->typedef_type, scope);
}

static void VisitStmt(const Stmt* s, const DeclaredTypeVisit& visit,
                      const LocalScope* locals) {
  if (s == nullptr) return;
  if (s->kind == StmtKind::kVarDecl) {
    visit({s->var_decl_type, s->var_unpacked_dims, s->range.start, nullptr,
           locals});
  }
  if (s->kind == StmtKind::kBlockItemDecl && DeclaresType(s->decl_item)) {
    VisitTypedef(s->decl_item, visit, locals);
  }
  LocalScope inner{{}, {}, locals};
  ForEachChildStmt(s,
                   [&inner](Stmt* const& sub) { NoteBlockItem(sub, inner); });
  ForEachChildStmt(
      s, [&visit, &inner](Stmt* const& sub) { VisitStmt(sub, visit, &inner); });
}

static const std::vector<Expr*>& NoDims() {
  static const std::vector<Expr*> kNone;
  return kNone;
}

static void VisitSubroutine(const ModuleItem* item,
                            const DeclaredTypeVisit& visit,
                            const LocalScope* outer) {
  visit({item->return_type, NoDims(), item->loc, nullptr, outer});
  for (const FunctionArg& arg : item->func_args) {
    visit({arg.data_type, arg.unpacked_dims, item->loc, nullptr, outer});
  }
  LocalScope body{{}, {}, outer};
  for (const Stmt* s : item->func_body_stmts) NoteBlockItem(s, body);
  for (const Stmt* s : item->func_body_stmts) VisitStmt(s, visit, &body);
}

static void VisitClass(const ClassDecl* cls, const DeclaredTypeVisit& visit,
                       const LocalScope* outer);

static void VisitInner(const ModuleItem* item, const DeclaredTypeVisit& visit,
                       const LocalScope* locals) {
  if (item->class_decl != nullptr) VisitClass(item->class_decl, visit, locals);
  if (item->kind == ModuleItemKind::kFunctionDecl ||
      item->kind == ModuleItemKind::kTaskDecl) {
    VisitSubroutine(item, visit, locals);
  }
  VisitStmt(item->body, visit, locals);
}

static void VisitVariable(const ModuleItem* item,
                          const DeclaredTypeVisit& visit) {
  visit({item->data_type, item->unpacked_dims, item->loc});
}

static void NoteClassMember(const ClassMember* m, LocalScope& scope) {
  if (m->is_param) scope.constants.push_back(m->name);
  if (m->kind == ClassMemberKind::kProperty) {
    NoteEnumConstants(m->data_type, scope);
  }
  if (m->typedef_item != nullptr) {
    scope.typedefs.push_back(m->typedef_item);
    NoteEnumConstants(m->typedef_item->typedef_type, scope);
  }
}

static void VisitClass(const ClassDecl* cls, const DeclaredTypeVisit& visit,
                       const LocalScope* outer) {
  LocalScope scope{{}, {}, outer};
  for (const auto& param : cls->params) scope.constants.push_back(param.first);
  for (const ClassMember* m : cls->members) NoteClassMember(m, scope);
  for (const ClassMember* m : cls->members) {
    if (m->kind == ClassMemberKind::kProperty) {
      visit({m->data_type, m->unpacked_dims, m->loc, nullptr, &scope});
    }
    if (m->method != nullptr) VisitInner(m->method, visit, &scope);
    if (m->typedef_item != nullptr)
      VisitTypedef(m->typedef_item, visit, &scope);
    if (m->nested_class != nullptr) VisitClass(m->nested_class, visit, &scope);
  }
}

void ForEachInnerDeclaredType(const ModuleDecl* decl,
                              const DeclaredTypeVisit& visit) {
  for (const PortDecl& port : decl->ports) {
    visit({port.data_type, port.unpacked_dims, port.loc});
  }
  for (const ModuleItem* item : decl->items) VisitInner(item, visit, nullptr);
}

static void VisitScopeItem(const ModuleItem* item, bool typedefs,
                           const DeclaredTypeVisit& visit) {
  if (item->kind == ModuleItemKind::kVarDecl) VisitVariable(item, visit);
  if (item->kind == ModuleItemKind::kNettypeDecl ||
      (typedefs && item->kind == ModuleItemKind::kTypedef))
    VisitTypedef(item, visit, nullptr);
  VisitInner(item, visit, nullptr);
}

void ForEachItemDeclaredType(const ModuleItem* item,
                             const DeclaredTypeVisit& visit) {
  VisitScopeItem(item, true, visit);
}

void ForEachClassDeclaredType(const ClassDecl* cls,
                              const DeclaredTypeVisit& visit) {
  VisitClass(cls, visit, nullptr);
}

void ForEachUnitItemDeclaredType(const ModuleItem* item,
                                 const DeclaredTypeVisit& visit) {
  VisitScopeItem(item, false, visit);
}

static void CheckDeclaredTypeRulesIn(
    const DeclaredType& declared, const AggregateShapeCtx& ctx,
    const std::function<bool(std::string_view)>& names_covergroup) {
  CheckAggregateShape(declared.type, declared.loc, ctx);
  CheckRealAssocIndexTypes(declared.unpacked_dims, declared.loc,
                           ctx.tables.typedefs, ctx.diag);
  if (declared.nettype != nullptr) {
    ReportIllegalNettypeDataType(*declared.nettype, ctx.tables, ctx.diag,
                                 names_covergroup);
  }
}

static bool HoldsNames(const LocalScope* locals) {
  for (const LocalScope* s = locals; s != nullptr; s = s->outer) {
    if (!s->typedefs.empty() || !s->constants.empty()) return true;
  }
  return false;
}

static std::vector<const LocalScope*> OutermostFirst(const LocalScope* locals) {
  std::vector<const LocalScope*> chain;
  for (const LocalScope* s = locals; s != nullptr; s = s->outer) {
    chain.push_back(s);
  }
  std::ranges::reverse(chain);
  return chain;
}

struct LocalTables {
  TypedefMap typedefs;
  std::unordered_map<std::string_view, std::vector<Expr*>> dims;
  ScopeMap constants;
};

static void AddLocalTypedef(const ModuleItem* item, LocalTables& tables) {
  tables.typedefs.insert_or_assign(item->name, item->typedef_type);
  if (item->unpacked_dims.empty()) {
    tables.dims.erase(item->name);
  } else {
    tables.dims.insert_or_assign(item->name, item->unpacked_dims);
  }
}

static LocalTables WithLocals(const AggregateShapeCtx& ctx,
                              const LocalScope* locals) {
  LocalTables tables{ctx.tables.typedefs, ctx.tables.typedef_dims,
                     *ctx.member_default_scope};
  for (const LocalScope* scope : OutermostFirst(locals)) {
    for (const ModuleItem* item : scope->typedefs)
      AddLocalTypedef(item, tables);
    for (std::string_view name : scope->constants) {
      tables.constants.insert_or_assign(name, 0);
    }
  }
  return tables;
}

static bool ShapesAnAggregate(const DataType& type) {
  return type.kind == DataTypeKind::kStruct ||
         type.kind == DataTypeKind::kUnion;
}

void CheckDeclaredTypeRules(
    const DeclaredType& declared, const AggregateShapeCtx& ctx,
    const std::function<bool(std::string_view)>& names_covergroup) {
  if (!ShapesAnAggregate(declared.type) || !HoldsNames(declared.locals)) {
    CheckDeclaredTypeRulesIn(declared, ctx, names_covergroup);
    return;
  }
  const LocalTables kLocal = WithLocals(ctx, declared.locals);
  const TypeShapeTables kTables{kLocal.typedefs, kLocal.dims,
                                ctx.tables.class_names};
  CheckDeclaredTypeRulesIn(declared, {kTables, &kLocal.constants, ctx.diag},
                           names_covergroup);
}

}  // namespace delta
