#include "elaborator/sensitivity.h"

#include <charconv>
#include <cstddef>
#include <format>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/array_methods.h"
#include "common/string_methods.h"
#include "elaborator/const_eval.h"
#include "elaborator/design_name_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"

namespace delta {

namespace {

struct ReadSets {
  std::unordered_set<std::string>& names;
  std::unordered_set<std::string>& objects;
};

}  // namespace

static void CollectReads(const Expr* expr, const ReadSets& sets);

static void MergeNamesNotLocalTo(const std::unordered_set<std::string>& names,
                                 const std::unordered_set<std::string>& locals,
                                 std::unordered_set<std::string>& out);

std::string ListedName(const Expr& id) {
  if (id.scope_prefix == "$unit" && id.written_name.empty())
    return "$unit::" + std::string(id.text);
  return EnclosingScopedName(id);
}

static void CollectRangeReads(const Expr* range, const ReadSets& sets) {
  for (const Expr* bound : {range->index, range->index_end}) {
    if (bound && bound->kind != ExprKind::kIntegerLiteral) {
      CollectReads(bound, sets);
    }
  }
}

static void CollectSelectReads(const Expr* expr, const ReadSets& sets) {
  sets.names.insert(LongestStaticStorageName(expr));

  const Expr* cur = expr;
  while (cur && cur->kind == ExprKind::kSelect) {
    CollectRangeReads(cur, sets);
    cur = cur->base;
  }
  if (cur && cur->kind == ExprKind::kIdentifier) {
    if (!cur->text.empty()) sets.names.insert(ListedName(*cur));
    return;
  }
  CollectReads(cur, sets);
}

bool DottedNamePath(const Expr* expr, std::string& out) {
  if (expr->kind == ExprKind::kIdentifier) {
    out += expr->scope_prefix == "$unit" ? ListedName(*expr)
                                         : std::string(expr->text);
    return true;
  }
  if (expr->kind != ExprKind::kMemberAccess || expr->lhs == nullptr ||
      expr->rhs == nullptr || expr->rhs->kind != ExprKind::kIdentifier) {
    return false;
  }
  const bool kOfAClass =
      expr->is_scope_resolution && expr->lhs->kind == ExprKind::kIdentifier;
  if (kOfAClass) {
    out += expr->lhs->text;
  } else if (!DottedNamePath(expr->lhs, out)) {
    return false;
  }
  out += expr->is_scope_resolution ? "::" : ".";
  out += expr->rhs->text;
  return true;
}

std::string IteratorOfWithClause(const Expr* host) {
  if (host->kind == ExprKind::kCall && !host->args.empty() &&
      host->args.front() != nullptr &&
      host->args.front()->kind == ExprKind::kIdentifier) {
    return std::string(host->args.front()->text);
  }
  return "item";
}

static void CollectWithClauseReads(const Expr* host, const ReadSets& sets) {
  std::unordered_set<std::string> names;
  std::unordered_set<std::string> objects;
  CollectReads(host->with_expr, {.names = names, .objects = objects});
  const std::unordered_set<std::string> kIterator = {
      IteratorOfWithClause(host)};
  MergeNamesNotLocalTo(names, kIterator, sets.names);
  MergeNamesNotLocalTo(objects, kIterator, sets.objects);
}

static void CollectCallReads(const Expr* call, const ReadSets& sets) {
  if (call->with_expr == nullptr) {
    for (const Expr* arg : call->args) CollectReads(arg, sets);
  }
  const Expr* method = call->lhs;
  if (method == nullptr || method->kind != ExprKind::kMemberAccess ||
      method->is_scope_resolution || method->lhs == nullptr) {
    return;
  }
  if (method->lhs->kind == ExprKind::kIdentifier) {
    sets.objects.insert(ListedName(*method->lhs));
    return;
  }
  CollectReads(method->lhs, sets);
}

static bool NamesOwnObject(const Expr* expr) {
  return expr->kind == ExprKind::kIdentifier &&
         (expr->text == "this" || expr->text == "super");
}

static void CollectMemberReads(const Expr* access, const ReadSets& sets) {
  std::string path;
  if (!DottedNamePath(access, path)) path = LongestStaticStorageName(access);
  if (!path.empty()) sets.names.insert(path);
  CollectReads(access->lhs, sets);
  if (NamesOwnObject(access->lhs)) CollectReads(access->rhs, sets);
}

static void CollectReads(const Expr* expr, const ReadSets& sets) {
  if (!expr) return;
  if (expr->stream_range) CollectRangeReads(expr->stream_range, sets);
  if (expr->with_expr) CollectWithClauseReads(expr, sets);
  if (expr->kind == ExprKind::kIdentifier) {
    sets.names.insert(ListedName(*expr));
    return;
  }
  if (expr->kind == ExprKind::kSelect) {
    CollectSelectReads(expr, sets);
    return;
  }
  if (expr->kind == ExprKind::kCall) {
    CollectCallReads(expr, sets);
    return;
  }
  if (expr->kind == ExprKind::kMemberAccess) {
    CollectMemberReads(expr, sets);
    return;
  }
  for (const Expr* child :
       {expr->lhs, expr->rhs, expr->condition, expr->true_expr,
        expr->false_expr, expr->base, expr->index, expr->index_end}) {
    CollectReads(child, sets);
  }
  for (const Expr* arg : expr->args) CollectReads(arg, sets);
  for (const Expr* elem : expr->elements) CollectReads(elem, sets);
}

void CollectExprReads(const Expr* expr, std::unordered_set<std::string>& out) {
  CollectReads(expr, {.names = out, .objects = out});
}

void CollectExprReadsAndMethodObjects(
    const Expr* expr, std::unordered_set<std::string>& names,
    std::unordered_set<std::string>& objects) {
  CollectReads(expr, {.names = names, .objects = objects});
}

static void ForEachLhsIndexRead(const Expr* lhs,
                                const std::function<void(const Expr*)>& fn) {
  for (const Expr* cur = lhs; cur != nullptr; cur = cur->base) {
    if (cur->kind == ExprKind::kConcatenation) {
      for (const Expr* target : cur->elements) ForEachLhsIndexRead(target, fn);
      return;
    }
    if (cur->kind != ExprKind::kSelect) return;
    if (cur->index) fn(cur->index);
  }
}

bool IsAssertionActionBlock(const Stmt* owner, const Stmt* sub) {
  return sub != nullptr &&
         (sub == owner->assert_pass_stmt || sub == owner->assert_fail_stmt);
}

void ForEachStmtReadExpr(const Stmt* stmt,
                         const std::function<void(const Expr*)>& fn) {
  if (!stmt) return;
  if (stmt->kind == StmtKind::kBlockingAssign ||
      stmt->kind == StmtKind::kNonblockingAssign) {
    ForEachLhsIndexRead(stmt->lhs, fn);
  }
  if (stmt->kind != StmtKind::kWait) {
    fn(stmt->condition);
  }
  fn(stmt->rhs);
  fn(stmt->expr);
  fn(stmt->for_cond);
  fn(stmt->assert_expr);
  fn(stmt->var_init);
  for (const auto& rc : stmt->randcase_items) fn(rc.first);
  for (const auto& ci : stmt->case_items) {
    for (const auto* pat : ci.patterns) fn(pat);
  }
  ForEachChildStmt(stmt, [stmt, &fn](Stmt* const& sub) {
    if (IsAssertionActionBlock(stmt, sub)) return;
    ForEachStmtReadExpr(sub, fn);
  });
}

void CollectStmtReads(const Stmt* stmt, std::unordered_set<std::string>& out) {
  ForEachStmtReadExpr(stmt,
                      [&out](const Expr* e) { CollectExprReads(e, out); });
}

static void CollectAssignLhsName(const Expr* lhs,
                                 std::unordered_set<std::string>& out) {
  if (!lhs) return;
  if (lhs->kind == ExprKind::kConcatenation) {
    for (const Expr* target : lhs->elements) CollectAssignLhsName(target, out);
    return;
  }
  if (lhs->kind == ExprKind::kSelect) out.insert(LongestStaticStorageName(lhs));
  const Expr* e = lhs;
  while (e->kind == ExprKind::kSelect && e->base) e = e->base;
  if (e->kind == ExprKind::kIdentifier && !e->text.empty())
    out.insert(ListedName(*e));
}

static void CollectMethodWrites(const Expr* expr,
                                std::unordered_set<std::string>& out) {
  if (!expr) return;
  const Expr* method =
      expr->kind == ExprKind::kCall ? BuiltinMethodMember(expr) : nullptr;
  if (method != nullptr && (ArrayMethodWritesItsArray(method->rhs->text) ||
                            StringMethodWritesItsObject(method->rhs->text))) {
    CollectAssignLhsName(method->lhs, out);
  }
  ForEachExprChild(
      expr, [&out](const Expr* child) { CollectMethodWrites(child, out); });
}

void CollectWrittenNames(const Stmt* stmt,
                         std::unordered_set<std::string>& out) {
  if (!stmt) return;
  ForEachChildExpr(stmt,
                   [&out](const Expr* e) { CollectMethodWrites(e, out); });
  if (stmt->kind == StmtKind::kBlockingAssign ||
      stmt->kind == StmtKind::kNonblockingAssign) {
    CollectAssignLhsName(stmt->lhs, out);
  }
  ForEachChildStmt(stmt,
                   [&out](Stmt* const& sub) { CollectWrittenNames(sub, out); });
}

void CollectBlockLocalNames(const Stmt* stmt,
                            std::unordered_set<std::string>& out) {
  if (!stmt) return;
  if (stmt->kind == StmtKind::kVarDecl && !stmt->var_name.empty()) {
    out.insert(std::string(stmt->var_name));
  }
  ForEachChildStmt(
      stmt, [&out](Stmt* const& sub) { CollectBlockLocalNames(sub, out); });
}

static std::string CalledFunctionKey(const Expr& call) {
  std::string path;
  if (call.lhs != nullptr) DottedNamePath(call.lhs, path);
  return path;
}

static void CollectCallNamesFromExpr(const Expr* expr,
                                     std::unordered_set<std::string>& out) {
  if (!expr) return;
  if (expr->kind == ExprKind::kCall) out.insert(CalledFunctionKey(*expr));
  CollectCallNamesFromExpr(expr->lhs, out);
  CollectCallNamesFromExpr(expr->rhs, out);
  CollectCallNamesFromExpr(expr->condition, out);
  CollectCallNamesFromExpr(expr->true_expr, out);
  CollectCallNamesFromExpr(expr->false_expr, out);
  CollectCallNamesFromExpr(expr->base, out);
  CollectCallNamesFromExpr(expr->index, out);
  for (auto* arg : expr->args) CollectCallNamesFromExpr(arg, out);
  for (auto* elem : expr->elements) CollectCallNamesFromExpr(elem, out);
}

static void CollectCallNamesFromStmt(const Stmt* stmt,
                                     std::unordered_set<std::string>& out) {
  if (!stmt) return;
  if (stmt->kind != StmtKind::kWait) {
    CollectCallNamesFromExpr(stmt->condition, out);
  }
  CollectCallNamesFromExpr(stmt->rhs, out);
  CollectCallNamesFromExpr(stmt->expr, out);
  CollectCallNamesFromExpr(stmt->for_cond, out);
  CollectCallNamesFromExpr(stmt->assert_expr, out);
  CollectCallNamesFromExpr(stmt->var_init, out);
  for (const auto& rc : stmt->randcase_items) {
    CollectCallNamesFromExpr(rc.first, out);
  }
  ForEachChildStmt(stmt, [stmt, &out](Stmt* const& sub) {
    if (IsAssertionActionBlock(stmt, sub)) return;
    CollectCallNamesFromStmt(sub, out);
  });
}

static std::string_view ScopeOf(std::string_view key, const ModuleItem* func,
                                const FuncMap& funcs) {
  auto end = key.find_last_of(":.");
  if (end != std::string_view::npos) return key.substr(0, end + 1);
  for (const auto& [kOther, kItem] : funcs) {
    auto scope = kOther.find("::");
    if (kItem == func && scope != std::string_view::npos) {
      return kOther.substr(0, scope + 2);
    }
  }
  return {};
}

std::optional<std::size_t> BlockDepth(std::string_view scope) {
  if (scope.empty()) return 0;
  if (!scope.starts_with(kEnclosingScopeMarker) || scope.ends_with("::"))
    return std::nullopt;
  std::size_t depth = 0;
  std::from_chars(scope.data() + kEnclosingScopeMarker.size(),
                  scope.data() + scope.size(), depth);
  return depth;
}

std::string BlockScopeMark(std::size_t depth) {
  return std::format("{}{}{}", kEnclosingScopeMarker, depth,
                     kEnclosingScopeEnd);
}

static std::string ScopeOfBlock(std::size_t depth) {
  return depth == 0 ? std::string() : BlockScopeMark(depth);
}

std::string EnclosingScope(std::string_view scope) {
  if (scope.ends_with("::")) {
    const auto kOuter =
        scope.find_last_of(kEnclosingScopeEnd, scope.size() - 3);
    return std::string(
        scope.substr(0, kOuter == std::string_view::npos ? 0 : kOuter + 1));
  }
  const std::size_t kDepth = BlockDepth(scope).value_or(0);
  return ScopeOfBlock(kDepth == 0 ? 0 : kDepth - 1);
}

using FoundFunction = std::pair<std::string_view, const ModuleItem*>;

using MissedCallHandler = std::function<FoundFunction(const std::string& scope,
                                                      const std::string& name)>;

static FoundFunction FunctionKeyed(const InferenceFuncs& calls,
                                   const std::string& key) {
  const auto kImported = calls.imported.find(key);
  const std::string_view kDeclared = kImported == calls.imported.end()
                                         ? std::string_view(key)
                                         : kImported->second;
  for (const FuncMap* funcs : {&calls.entered, &calls.funcs}) {
    auto it = funcs->find(kDeclared);
    if (it != funcs->end()) return *it;
  }
  return {};
}

static FoundFunction FindCalledFunction(const InferenceFuncs& calls,
                                        std::string scope,
                                        const std::string& name,
                                        const MissedCallHandler& on_miss) {
  for (;; scope = EnclosingScope(scope)) {
    const std::string kKey = scope + name;
    FoundFunction found = FunctionKeyed(calls, kKey);
    if (found.second == nullptr && on_miss &&
        kKey.find_first_of(".:") != std::string::npos) {
      found = on_miss(scope, name);
    }
    if (found.second != nullptr || scope.empty()) return found;
  }
}

static std::vector<FoundFunction> ResolveCalledFunctions(
    const Stmt* body, const InferenceFuncs& calls,
    const MissedCallHandler& on_miss) {
  std::vector<FoundFunction> called;
  std::unordered_set<std::string_view> visited;
  std::unordered_set<std::string> names;
  CollectCallNamesFromStmt(body, names);
  std::vector<std::pair<std::string, std::string>> pending;
  pending.reserve(names.size());
  const std::string kOwnScope = ScopeOfBlock(calls.block_depth);
  for (const auto& name : names) pending.emplace_back(kOwnScope, name);
  while (!pending.empty()) {
    auto [scope, name] = std::move(pending.back());
    pending.pop_back();
    auto [key, func] = FindCalledFunction(calls, scope, name, on_miss);
    if (func == nullptr || func->kind != ModuleItemKind::kFunctionDecl ||
        !visited.insert(key).second) {
      continue;
    }
    called.emplace_back(key, func);
    std::unordered_set<std::string> inner;
    for (auto* s : func->func_body_stmts) {
      CollectCallNamesFromStmt(s, inner);
    }
    const std::string kScope(ScopeOf(key, func, calls.funcs));
    for (const auto& callee : inner) pending.emplace_back(kScope, callee);
  }
  return called;
}

static std::string_view BaseSignalName(std::string_view name) {
  auto scope = name.find("::");
  auto pos =
      name.find_first_of("[.", scope == std::string_view::npos ? 0 : scope + 2);
  return pos == std::string_view::npos ? name : name.substr(0, pos);
}

static void MergeOneCalledFunctionReads(
    const ModuleItem* func, std::unordered_set<std::string>& reads) {
  for (auto* s : func->func_body_stmts) {
    CollectStmtReads(s, reads);
  }
}

static void MergeOneCalledFunctionLocals(
    const ModuleItem* func, std::unordered_set<std::string>& locals) {
  for (const auto& arg : func->func_args) {
    if (!arg.name.empty()) locals.insert(std::string(arg.name));
  }
  for (auto* s : func->func_body_stmts) {
    CollectBlockLocalNames(s, locals);
  }
}

static void MergeOneCalledFunctionWritten(
    const ModuleItem* func, std::unordered_set<std::string>& written) {
  for (auto* s : func->func_body_stmts) {
    CollectWrittenNames(s, written);
  }
}

static void MergeNamesNotLocalTo(const std::unordered_set<std::string>& names,
                                 const std::unordered_set<std::string>& locals,
                                 std::unordered_set<std::string>& out) {
  for (const auto& name : names) {
    if (locals.count(std::string(BaseSignalName(name))) != 0) continue;
    out.insert(name);
  }
}

struct SignalSets {
  std::unordered_set<std::string> reads;
  std::unordered_set<std::string> locals;
  std::unordered_set<std::string> written;
};

std::string NameSeenFrom(std::string_view scope, const InferenceFuncs& calls,
                         std::string_view name) {
  if (name.find("::") != std::string_view::npos ||
      name.starts_with(kEnclosingScopeMarker)) {
    return std::string(name);
  }
  const std::string_view kBase = BaseSignalName(name);
  auto cls = calls.class_names.find(scope);
  if (cls != calls.class_names.end()) {
    if (cls->second.count(kBase) == 0)
      return NameSeenFrom(EnclosingScope(scope), calls, name);
    return std::string(WithoutScopeMark(scope)) + std::string(name);
  }
  const std::optional<std::size_t> kDepth = BlockDepth(scope);
  if (!kDepth.has_value()) return std::string(scope) + std::string(name);
  if (*kDepth == calls.block_depth) return std::string(name);
  const std::optional<std::string> kPrefix =
      calls.prefix_declaring(*kDepth, kBase);
  return kPrefix.has_value() ? *kPrefix + std::string(name) : std::string();
}

void ForEachCalledFunction(
    const Stmt* body, const InferenceFuncs& calls,
    const std::function<void(std::string_view, const ModuleItem&)>& fn) {
  for (const auto& [kKey, kFunc] : ResolveCalledFunctions(body, calls, {}))
    fn(ScopeOf(kKey, kFunc, calls.funcs), *kFunc);
}

static void MergeNamesOfScope(std::string_view scope,
                              const InferenceFuncs& calls,
                              const std::unordered_set<std::string>& names,
                              std::unordered_set<std::string>& out) {
  for (const auto& name : names) out.insert(NameSeenFrom(scope, calls, name));
}

static void MergeCalledFunctionSignals(const Stmt* body,
                                       const InferenceFuncs& calls,
                                       bool exclude_written, SignalSets& sigs) {
  ForEachCalledFunction(body, calls,
                        [&](std::string_view scope, const ModuleItem& func) {
                          std::unordered_set<std::string> func_locals;
                          MergeOneCalledFunctionLocals(&func, func_locals);
                          std::unordered_set<std::string> func_reads;
                          MergeOneCalledFunctionReads(&func, func_reads);
                          std::unordered_set<std::string> kept;
                          MergeNamesNotLocalTo(func_reads, func_locals, kept);
                          MergeNamesOfScope(scope, calls, kept, sigs.reads);
                          if (!exclude_written) return;
                          std::unordered_set<std::string> func_written;
                          MergeOneCalledFunctionWritten(&func, func_written);
                          kept.clear();
                          MergeNamesNotLocalTo(func_written, func_locals, kept);
                          MergeNamesOfScope(scope, calls, kept, sigs.written);
                        });
}

static void EmitSignalEvent(std::string_view text,
                            std::unordered_set<std::string_view>& emitted,
                            std::vector<EventExpr>& events, Arena& arena) {
  if (text.empty() || !emitted.insert(text).second) return;
  auto* expr = arena.Create<Expr>();
  expr->kind = ExprKind::kIdentifier;
  expr->text = std::string_view(arena.AllocString(text.data(), text.size()),
                                text.size());
  events.push_back({Edge::kNone, expr});
  auto scope = text.find("::");
  if (scope == std::string_view::npos) return;
  std::string dotted(text);
  dotted.replace(scope, 2, ".");
  EmitSignalEvent(
      std::string_view(arena.AllocString(dotted.data(), dotted.size()),
                       dotted.size()),
      emitted, events, arena);
}

static std::vector<EventExpr> BuildSensitivityEvents(
    const SignalSets& sigs, bool exclude_written,
    const std::unordered_set<std::string_view>* const_names, Arena& arena) {
  std::vector<EventExpr> events;
  events.reserve(sigs.reads.size());
  std::unordered_set<std::string_view> emitted;
  for (const auto& name : sigs.reads) {
    if (sigs.locals.count(name)) continue;
    if (exclude_written && sigs.written.count(name)) continue;
    std::string_view base = BaseSignalName(name);
    if (const_names && const_names->count(base)) continue;
    EmitSignalEvent(base, emitted, events, arena);
    if (std::string_view(name) != base)
      EmitSignalEvent(name, emitted, events, arena);
  }
  return events;
}

std::vector<EventExpr> InferSensitivity(
    const Stmt* body, Arena& arena, const InferenceFuncs* calls,
    bool exclude_written,
    const std::unordered_set<std::string_view>* const_names) {
  SignalSets sigs;
  CollectStmtReads(body, sigs.reads);
  CollectBlockLocalNames(body, sigs.locals);
  if (exclude_written) {
    CollectWrittenNames(body, sigs.written);
  }

  if (calls != nullptr) {
    MergeCalledFunctionSignals(body, *calls, exclude_written, sigs);
  }

  return BuildSensitivityEvents(sigs, exclude_written, const_names, arena);
}

static void AddClassScope(const ClassDecl& cls, std::string_view package,
                          const CompilationUnit& unit, Arena& arena,
                          InferenceFuncs& calls) {
  const std::string_view kScope = *arena.Create<std::string>(
      std::string(package) + std::string(cls.name) + "::");
  auto& names = calls.class_names[kScope];
  for (const auto& param : cls.params) names.insert(param.first);
  for (const ClassDecl* c = &cls; c != nullptr; c = FindBaseClass(c, &unit)) {
    for (const ClassMember* m : c->members) {
      if (m->kind == ClassMemberKind::kProperty) names.insert(m->name);
    }
  }
  for (const ClassMember* m : cls.members) {
    const ModuleItem* method = m->method;
    if (method == nullptr || !method->is_static_method ||
        method->kind != ModuleItemKind::kFunctionDecl) {
      continue;
    }
    calls.entered[*arena.Create<std::string>(
        std::string(kScope) + std::string(method->name))] = method;
  }
}

static const ClassDecl* ClassAmong(const std::vector<ModuleItem*>& items,
                                   std::string_view name) {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kClassDecl &&
        item->class_decl->name == name) {
      return item->class_decl;
    }
  }
  return nullptr;
}

static void EnterClassOfKey(std::string_view key, const ScopedCallSite& site,
                            Arena& arena, InferenceFuncs& calls) {
  std::string_view scope = key.substr(0, key.rfind("::"));
  auto sep = scope.rfind("::");
  if (sep != std::string_view::npos) {
    for (const PackageDecl* pkg : site.unit.packages) {
      const ClassDecl* cls = ClassAmong(pkg->items, scope.substr(sep + 2));
      if (cls != nullptr && pkg->name == scope.substr(0, sep)) {
        AddClassScope(*cls, scope.substr(0, sep + 2), site.unit, arena, calls);
      }
    }
    return;
  }
  for (auto it = site.decl_path.rbegin(); it != site.decl_path.rend(); ++it) {
    if (const ClassDecl* cls = ClassAmong((*it)->items, scope)) {
      AddClassScope(*cls, "", site.unit, arena, calls);
      return;
    }
  }
  for (const ClassDecl* cls : site.unit.classes) {
    if (cls->name == scope) AddClassScope(*cls, "", site.unit, arena, calls);
  }
}

static FoundFunction EnterFunctionOfBlock(std::size_t depth,
                                          const std::string& name,
                                          const ScopedCallSite& site,
                                          Arena& arena, InferenceFuncs& calls) {
  const std::vector<ModuleItem*>& items = *site.blocks[depth - 1];
  const std::string kKey = ScopeOfBlock(depth) + name;
  const auto kOfClass = name.rfind("::");
  if (kOfClass != std::string::npos) {
    if (const ClassDecl* cls = ClassAmong(items, name.substr(0, kOfClass)))
      AddClassScope(*cls, ScopeOfBlock(depth), site.unit, arena, calls);
    return FunctionKeyed(calls, kKey);
  }
  if (const ModuleItem* own = SubroutineAmong(items, name)) {
    const std::string_view kStored = *arena.Create<std::string>(kKey);
    calls.entered[kStored] = own;
    return {kStored, own};
  }
  const std::string_view kOrigin = site.import_origin(items, name);
  if (kOrigin.empty()) return {};
  calls.imported[kKey] = std::string(kOrigin) + "::" + name;
  return FunctionKeyed(calls, kKey);
}

static const ModuleDecl* InstanceModule(const ModuleDecl& decl,
                                        std::string_view inst,
                                        const ScopedCallSite& site) {
  for (const ModuleItem* item : decl.items) {
    if (item->kind == ModuleItemKind::kModuleInst && item->inst_name == inst) {
      return site.find_module(item->inst_module);
    }
  }
  return nullptr;
}

static const ModuleItem* FunctionBelow(
    const ModuleDecl* decl, const std::vector<std::string_view>& path,
    size_t first, const ScopedCallSite& site) {
  for (size_t i = first; i + 1 < path.size(); ++i) {
    decl = InstanceModule(*decl, path[i], site);
    if (decl == nullptr) return nullptr;
  }
  return SubroutineAmong(decl->items, path.back());
}

static const ModuleItem* FunctionOfPath(std::string_view key,
                                        const ScopedCallSite& site) {
  std::vector<std::string_view> path;
  for (size_t start = 0;;) {
    auto dot = key.find('.', start);
    path.push_back(key.substr(start, dot - start));
    if (dot == std::string_view::npos) break;
    start = dot + 1;
  }
  for (auto it = site.decl_path.rbegin(); it != site.decl_path.rend(); ++it) {
    if (const ModuleItem* func = FunctionBelow(*it, path, 0, site)) return func;
    const size_t kOwnName = path.front() == (*it)->name ? 1 : 0;
    if (const ModuleItem* func = FunctionBelow(*it, path, kOwnName, site)) {
      return func;
    }
  }
  return nullptr;
}

void AddScopedCallFunctions(const Stmt* body, const ScopedCallSite& site,
                            Arena& arena, InferenceFuncs& calls) {
  auto enter = [&](const std::string& scope,
                   const std::string& name) -> FoundFunction {
    const std::size_t kDepth = BlockDepth(scope).value_or(0);
    if (kDepth > 0)
      return EnterFunctionOfBlock(kDepth, name, site, arena, calls);
    const std::string kKey = scope + name;
    if (kKey.find('.') == std::string::npos) {
      EnterClassOfKey(kKey, site, arena, calls);
      return FunctionKeyed(calls, kKey);
    }
    const ModuleItem* func = FunctionOfPath(kKey, site);
    if (func == nullptr) return {};
    std::string_view stored = *arena.Create<std::string>(kKey);
    calls.entered[stored] = func;
    return {stored, func};
  };
  ResolveCalledFunctions(body, calls, enter);
}

}  // namespace delta
