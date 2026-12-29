#include "elaborator/state_changing_calls.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/array_methods.h"
#include "common/string_methods.h"
#include "common/system_call_writes.h"
#include "common/system_functions.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/subroutine_names.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "parser/parser_token_skips.h"

namespace delta {

namespace {

using Items = std::vector<ModuleItem*>;

constexpr std::array<std::string_view, 13> kStateChangingStdMethods = {
    "try_put", "try_get",       "try_peek",     "put",    "kill",
    "suspend", "resume",        "srandom",      "sample", "start",
    "stop",    "set_inst_name", "set_randstate"};

struct LocalVariable {
  std::string_view name;
  bool outlives_the_call = false;
};

struct Body {
  const SubroutineNames& names;
  bool statically_allocated = false;
  std::vector<LocalVariable> locals{};
  SubroutineEffects effects{};
};

bool IsWritingOperator(TokenKind op) {
  return op == TokenKind::kPlusPlus || op == TokenKind::kMinusMinus ||
         op == TokenKind::kEq || IsCompoundAssignOp(op);
}

const Expr& WrittenObject(const Expr& target) {
  const Expr* e = &target;
  while (e->kind == ExprKind::kSelect || e->kind == ExprKind::kMemberAccess) {
    e = e->kind == ExprKind::kSelect ? e->base : e->lhs;
  }
  return *e;
}

bool OutlivesTheCall(const Expr& target,
                     const std::vector<LocalVariable>& locals) {
  if (!target.elements.empty()) {
    return std::ranges::any_of(target.elements, [&](const Expr* element) {
      return OutlivesTheCall(*element, locals);
    });
  }
  const std::string_view kName = WrittenObject(target).text;
  const auto kLocal = std::find_if(
      locals.rbegin(), locals.rend(),
      [kName](const LocalVariable& local) { return local.name == kName; });
  return kLocal == locals.rend() || kLocal->outlives_the_call;
}

void NoteWrite(const Expr& target, Body& body) {
  body.effects.changes_state |= OutlivesTheCall(target, body.locals);
}

std::string_view CalledName(const Expr& call) {
  return call.lhs->kind == ExprKind::kMemberAccess ? call.lhs->rhs->text
                                                   : call.lhs->text;
}

bool ChangesABuiltInState(const NamedCallee& callee, const Expr& call) {
  const std::string_view kName = CalledName(call);
  if (callee.prototype != nullptr) {
    return std::ranges::find(kStateChangingStdMethods, kName) !=
           kStateChangingStdMethods.end();
  }
  return kName == "randomize" && !call.args.empty() &&
         call.args[0]->text != "null";
}

class CallEffectWalk {
 public:
  CallEffectWalk(SubroutineNameScope scope, CallEffectTables& tables,
                 Arena& arena)
      : scope_(std::move(scope)), tables_(tables), arena_(arena) {}

  void WalkScope() const {
    const SubroutineNames kNames(scope_, nullptr);
    for (ModuleItem* item : *scope_.items.front()) WalkItem(*item, kNames);
  }

  void WalkClass(const ClassDecl& cls) const {
    SubroutineNameScope scope = scope_;
    scope.classes.insert(scope.classes.begin(), &cls);
    const CallEffectWalk kInner(std::move(scope), tables_, arena_);
    for (const ClassMember* member : cls.members) {
      if (member->kind == ClassMemberKind::kMethod) {
        kInner.WalkSubroutine(*member->method);
      }
      if (member->nested_class != nullptr) {
        kInner.WalkClass(*member->nested_class);
      }
    }
  }

 private:
  void WalkInner(const Items& items) const {
    SubroutineNameScope scope = scope_;
    scope.items.insert(scope.items.begin(), &items);
    CallEffectWalk(std::move(scope), tables_, arena_).WalkScope();
  }

  void WalkItem(ModuleItem& item, const SubroutineNames& names) const {
    Body outside{.names = names};
    for (Expr* e : {item.init_expr, item.assign_lhs, item.assign_rhs}) {
      WalkExpr(e, outside);
    }
    for (const auto& connection : item.inst_ports) {
      WalkExpr(connection.second, outside);
    }
    if (IsProceduralItemKind(item.kind)) WalkProcedure(item);
    if (item.kind == ModuleItemKind::kFunctionDecl ||
        item.kind == ModuleItemKind::kTaskDecl) {
      WalkSubroutine(item);
    }
    if (IsGenerateConstruct(item.kind)) WalkGenerate(item);
    if (item.kind == ModuleItemKind::kClassDecl) WalkClass(*item.class_decl);
  }

  void WalkGenerate(const ModuleItem& construct) const {
    for (const ModuleItem* branch = &construct; branch != nullptr;
         branch = branch->gen_else) {
      WalkInner(branch->gen_body);
      for (const GenerateCaseItem& item : branch->gen_case_items) {
        WalkInner(item.body);
      }
    }
  }

  void WalkProcedure(const ModuleItem& item) const {
    SubroutineNames names(scope_, nullptr);
    names.AddLocals(item.body);
    Body body{.names = names};
    WalkStmt(item.body, body);
  }

  void WalkSubroutine(const ModuleItem& item) const {
    const SubroutineNameScope kScope = InMethodClass(scope_, item);
    const SubroutineNames kNames(kScope, &item);
    Body body{.names = kNames,
              .statically_allocated = item.is_static,
              .locals = {{.name = item.name}}};
    for (const FunctionArg& formal : item.func_args) {
      body.locals.push_back({.name = formal.name});
    }
    for (Stmt* s : item.func_body_stmts) WalkStmt(s, body);
    SubroutineEffects& effects = tables_.subroutines[&item];
    effects.changes_state |= body.effects.changes_state;
    effects.calls.merge(body.effects.calls);
  }

  void WalkStmt(Stmt* s, Body& body) const {
    if (s == nullptr) return;
    const std::size_t kOutside = body.locals.size();
    DeclareLoopVariables(*s, body);
    if (s->kind == StmtKind::kBlockingAssign ||
        s->kind == StmtKind::kNonblockingAssign) {
      NoteWrite(*s->lhs, body);
    }
    ForEachChildExpr(s, [&](Expr* e) { WalkExpr(e, body); });
    if (s->kind == StmtKind::kVarDecl) {
      body.locals.push_back({.name = s->var_name,
                             .outlives_the_call = s->var_is_static ||
                                                  (body.statically_allocated &&
                                                   !s->var_is_automatic)});
      return;
    }
    ForEachChildStmt(s, [&](Stmt* sub) { WalkStmt(sub, body); });
    body.locals.resize(kOutside);
  }

  static void DeclareLoopVariables(const Stmt& s, Body& body) {
    for (std::size_t i = 0; i < s.for_inits.size(); ++i) {
      if (s.for_init_types[i].kind == DataTypeKind::kImplicit) continue;
      body.locals.push_back({.name = s.for_inits[i]->lhs->text});
    }
    for (std::string_view name : s.foreach_vars) {
      body.locals.push_back({.name = name});
    }
  }

  void WalkExpr(Expr* e, Body& body) const {
    if (e == nullptr) return;
    if (IsWritingOperator(e->op)) NoteWrite(*e->lhs, body);
    if (e->kind == ExprKind::kCall) NoteCall(*e, body);
    if (e->kind == ExprKind::kSystemCall) NoteSystemCall(*e, body);
    ForEachExprChild(e, [&](Expr* child) { WalkExpr(child, body); });
  }

  void NoteCall(Expr& call, Body& body) const {
    if (call.lhs == nullptr) return;
    const NamedCallee kCallee = body.names.Callee(call);
    if (kCallee.subroutine != nullptr) {
      body.effects.calls.insert(kCallee.subroutine);
      tables_.sites[&EffectOf(call)].insert(kCallee.subroutine);
      return;
    }
    const std::string_view kName = CalledName(call);
    if (ArrayMethodWritesItsArray(kName) ||
        StringMethodWritesItsObject(kName)) {
      EffectOf(call).changes_state = true;
      NoteWrite(*call.lhs, body);
      return;
    }
    if (ChangesABuiltInState(kCallee, call)) {
      EffectOf(call).changes_state = true;
      body.effects.changes_state = true;
    }
  }

  void NoteSystemCall(Expr& call, Body& body) const {
    if (DrawsARandomNumber(call.callee)) {
      EffectOf(call).changes_state = true;
      body.effects.changes_state = true;
    }
    for (std::size_t i = 0; i < call.args.size(); ++i) {
      if (call.args[i] == nullptr ||
          !SystemCallWritesArgument(call.callee, i)) {
        continue;
      }
      EffectOf(call).changes_state = true;
      NoteWrite(*call.args[i], body);
    }
  }

  CallEffect& EffectOf(Expr& call) const {
    if (call.effect == nullptr) call.effect = arena_.Create<CallEffect>();
    return *call.effect;
  }

  SubroutineNameScope scope_;
  CallEffectTables& tables_;
  Arena& arena_;
};

}  // namespace

void StateChangingCalls::NoteScope(const SubroutineNameScope& scope,
                                   Arena& arena) {
  CallEffectWalk(scope, tables_, arena).WalkScope();
}

void StateChangingCalls::NoteOutsideElements(const CompilationUnit& unit,
                                             Arena& arena) {
  for (const PackageDecl* pkg : unit.packages) {
    NoteScope({.unit = &unit, .items = {&pkg->items}, .sees_unit = false},
              arena);
  }
  const CallEffectWalk kInUnit({.unit = &unit, .items = {&unit.cu_items}},
                               tables_, arena);
  kInUnit.WalkScope();
  for (const ClassDecl* cls : unit.classes) kInUnit.WalkClass(*cls);
}

void StateChangingCalls::SpreadToCallers() {
  std::unordered_map<const ModuleItem*, std::vector<const ModuleItem*>> callers;
  std::vector<const ModuleItem*> changing;
  for (const auto& entry : tables_.subroutines) {
    for (const ModuleItem* callee : entry.second.calls) {
      callers[callee].push_back(entry.first);
    }
    if (entry.second.changes_state) changing.push_back(entry.first);
  }
  while (!changing.empty()) {
    const ModuleItem* callee = changing.back();
    changing.pop_back();
    for (const ModuleItem* caller : callers[callee]) {
      if (std::exchange(tables_.subroutines[caller].changes_state, true)) {
        continue;
      }
      changing.push_back(caller);
    }
  }
}

void StateChangingCalls::Settle(const CompilationUnit& unit, Arena& arena) {
  NoteOutsideElements(unit, arena);
  SpreadToCallers();
  for (const auto& entry : tables_.sites) {
    for (const ModuleItem* callee : entry.second) {
      entry.first->changes_state |= tables_.subroutines[callee].changes_state;
    }
  }
}

}  // namespace delta
