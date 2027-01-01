#include <algorithm>
#include <cstddef>
#include <functional>
#include <optional>
#include <set>
#include <span>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"

namespace delta {

struct ValueScopes::ScopeAt {
  const NameScope* scope = nullptr;
  const InstancePoint* point = nullptr;
  std::size_t dims = 0;
};

struct ValueScopes::NamedScopes {
  std::vector<ScopeAt> scopes = {};
  bool is_object = false;
};

struct ValueScopes::PathStep {
  std::string_view name = {};
  std::size_t selects = 0;
};

struct ValueScopes::PathEnd {
  std::optional<ScopedValue> value = std::nullopt;
  bool stops = false;
};

namespace {

struct LabelledBlock {
  const std::vector<ModuleItem*>* items = nullptr;
  std::string_view index = {};
  bool is_loop = false;
};

void AddLabelled(const ModuleItem& construct, std::string_view name,
                 std::vector<LabelledBlock>& found);

void AddAlternative(const std::vector<ModuleItem*>& body, bool has_begin_end,
                    bool is_named, std::string_view name,
                    std::vector<LabelledBlock>& found) {
  if (IsDirectlyNestedBlock(body, has_begin_end)) {
    AddLabelled(*body[0], name, found);
  } else if (is_named) {
    found.push_back({.items = &body});
  }
}

void AddLabelled(const ModuleItem& construct, std::string_view name,
                 std::vector<LabelledBlock>& found) {
  const bool kIsNamed = !construct.name_is_generated && construct.name == name;
  if (construct.kind == ModuleItemKind::kGenerateFor) {
    if (kIsNamed) {
      found.push_back({.items = &construct.gen_body,
                       .index = construct.gen_init->lhs->text,
                       .is_loop = true});
    }
    return;
  }
  if (construct.kind == ModuleItemKind::kGenerateIf) {
    AddAlternative(construct.gen_body, construct.gen_body_has_begin_end,
                   kIsNamed, name, found);
  }
  for (const GenerateCaseItem& arm : construct.gen_case_items) {
    AddAlternative(arm.body, arm.has_begin_end,
                   !arm.name_is_generated && arm.label == name, name, found);
  }
  if (construct.gen_else != nullptr)
    AddLabelled(*construct.gen_else, name, found);
}

bool IsBlock(const Stmt& stmt) {
  return stmt.kind == StmtKind::kBlock || stmt.kind == StmtKind::kFork;
}

bool HasActions(const Stmt& stmt) {
  return stmt.assert_pass_stmt != nullptr || stmt.assert_fail_stmt != nullptr;
}

bool DeclaresAny(const std::vector<Stmt*>& stmts) {
  return std::ranges::any_of(
      stmts, [](const Stmt* stmt) { return DeclaresInBlock(*stmt); });
}

bool OpensScope(const Stmt& stmt) {
  if (IsBlock(stmt)) {
    return !stmt.label.empty() || DeclaresAny(stmt.stmts) ||
           DeclaresAny(stmt.fork_stmts);
  }
  if (HasActions(stmt)) return !stmt.label.empty();
  return !stmt.foreach_vars.empty() || !ForHeaderDeclaredNames(&stmt).empty();
}

const Stmt* ScopeLabelled(std::string_view name, const Stmt* stmt) {
  if (stmt == nullptr) return nullptr;
  if (OpensScope(*stmt)) return stmt->label == name ? stmt : nullptr;
  const Stmt* found = nullptr;
  ForEachChildStmt(stmt, [&](const Stmt* sub) {
    if (found == nullptr) found = ScopeLabelled(name, sub);
  });
  return found;
}

bool IsSubroutine(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kFunctionDecl ||
         item.kind == ModuleItemKind::kTaskDecl;
}

const Stmt* ScopeInStatementsOf(const ModuleItem& item, std::string_view name) {
  for (const Stmt* stmt : item.func_body_stmts) {
    if (const Stmt* found = ScopeLabelled(name, stmt)) return found;
  }
  for (const Stmt* stmt :
       {item.body, item.assert_pass_stmt, item.assert_fail_stmt}) {
    if (const Stmt* found = ScopeLabelled(name, stmt)) return found;
  }
  return nullptr;
}

const Stmt* ScopeInChildrenOf(const Stmt& stmt, std::string_view name) {
  const Stmt* found = nullptr;
  ForEachChildStmt(&stmt, [&](const Stmt* sub) {
    if (found == nullptr) found = ScopeLabelled(name, sub);
  });
  return found;
}

bool IsScope(const ScopedValue& value) {
  return value.inside != nullptr && value.cls == nullptr && value.dims == 0;
}

bool MayNameAScope(const ValueSymbol& symbol) {
  return symbol.kind == SymbolKind::kFunction ||
         symbol.kind == SymbolKind::kNoData ||
         (symbol.kind == SymbolKind::kOther && !symbol.is_variable);
}

ScopedValue ValueOfScope(const NameScope& scope) {
  ScopedValue value;
  value.inside = &scope;
  return value;
}

const NameScope* ModuleAround(const NameScope& scope) {
  const NameScope* at = &scope;
  while (at != nullptr && at->module == nullptr) at = at->outer;
  return at;
}

using Build = std::vector<const void*>;

void AddBuild(const RtlirModule* mod, Build& build) {
  if (mod == nullptr) return;
  build.push_back(mod->decl);
  const auto kFirst = static_cast<std::ptrdiff_t>(build.size());
  for (const auto& [kBlock, kPrefixes] : mod->instantiated_gen_bodies)
    build.push_back(kBlock);
  std::sort(build.begin() + kFirst, build.end(), std::less<>());
  for (const RtlirModuleInst& child : mod->children)
    AddBuild(child.resolved, build);
}

Build BuildOf(const RtlirModule& mod) {
  Build build;
  AddBuild(&mod, build);
  return build;
}

}  // namespace

void ValueScopes::AddTop(const InstancePoint& top) {
  tops_.push_back(&top);
  std::vector<const RtlirModule*> below{top.mod};
  std::unordered_set<const RtlirModule*> seen;
  while (!below.empty()) {
    const RtlirModule* mod = below.back();
    below.pop_back();
    if (mod == nullptr || !seen.insert(mod).second) continue;
    if (mod->decl->decl_kind == ModuleDeclKind::kInterface)
      interfaces_[mod->decl].push_back(mod);
    for (const RtlirModuleInst& child : mod->children)
      below.push_back(child.resolved);
  }
}

void ValueScopes::StandAt(const InstancePoint* point) {
  here_ = point;
  left_instance_ = false;
  saw_blocks_ = false;
}

NameScope& ValueScopes::OpenBlock(const Stmt& stmt, const NameScope& outer) {
  NameScope& opened = OpenLocals(outer);
  if (binds_ && OpensScope(stmt)) opened.statement = &stmt;
  return opened;
}

NameScope& ValueScopes::OpenSubroutine(const ModuleItem& item,
                                       const NameScope& outer) {
  NameScope& opened = OpenLocals(outer);
  if (item.kind != ModuleItemKind::kLetDecl) opened.owner = &item;
  return opened;
}

const NameScope& ValueScopes::ScopeOfStatement(const Stmt& stmt,
                                               const NameScope& outer) const {
  const auto [kAt, kFresh] = named_scopes_.try_emplace({&stmt, &outer});
  NameScope& scope = kAt->second;
  if (kFresh) {
    scope.outer = &outer;
    scope.statement = &stmt;
    DeclareStmts(stmt.stmts, scope);
    DeclareStmts(stmt.fork_stmts, scope);
  }
  return scope;
}

const NameScope& ValueScopes::ScopeOfItem(const ModuleItem& item,
                                          const NameScope& outer) const {
  const auto [kAt, kFresh] = named_scopes_.try_emplace({&item, &outer});
  NameScope& scope = kAt->second;
  if (kFresh) {
    scope.outer = &outer;
    scope.owner = &item;
    DeclareResult(item, scope);
    DeclareFormals(item.func_args, scope);
    DeclareStmts(item.func_body_stmts, scope);
  }
  return scope;
}

const InstancePoint* ValueScopes::PointAround(const NameScope& scope) const {
  return here_ != nullptr && here_->scope == ModuleAround(scope) ? here_
                                                                 : nullptr;
}

const std::vector<InstancePoint>& ValueScopes::PointsBelow(
    const ValueSymbol& instance, const InstancePoint& at) const {
  const auto kKnown = points_below_.find({instance.instance, &at});
  if (kKnown != points_below_.end()) return kKnown->second;
  const InstancePoint* const kStood = std::exchange(here_, &at);
  std::vector<InstancePoint> builds;
  std::set<Build> seen;
  for (const RtlirModuleInst& child : at.mod->children) {
    if (child.item != instance.instance || child.resolved == nullptr ||
        !seen.insert(BuildOf(*child.resolved)).second) {
      continue;
    }
    const NameScope& scope = InstanceScope(*child.resolved->decl,
                                           instance.instance, *instance.where);
    builds.push_back({child.resolved, &scope, instance.where, &at});
  }
  here_ = kStood;
  return points_below_
      .emplace(std::pair{instance.instance, &at}, std::move(builds))
      .first->second;
}

const std::vector<InstancePoint>& ValueScopes::InterfaceBuilds(
    const NameScope& members) const {
  const auto [kAt, kFresh] = interface_builds_.try_emplace(&members);
  if (kFresh) {
    std::set<Build> seen;
    const auto kBuilt = interfaces_.find(members.module);
    if (kBuilt != interfaces_.end()) {
      for (const RtlirModule* mod : kBuilt->second) {
        if (seen.insert(BuildOf(*mod)).second)
          kAt->second.push_back({mod, &members});
      }
    }
  }
  return kAt->second;
}

void ValueScopes::AddBlocksOf(const ModuleItem& item, std::string_view name,
                              const ScopeAt& in,
                              std::vector<ScopeAt>& found) const {
  if (IsSubroutine(item)) {
    if (item.method_class.empty() && item.name == name)
      found.push_back({&ScopeOfItem(item, *in.scope), in.point});
    return;
  }
  if (const Stmt* block = ScopeInStatementsOf(item, name))
    found.push_back({&ScopeOfStatement(*block, *in.scope), in.point});
  if (in.point == nullptr) return;
  std::vector<LabelledBlock> labelled;
  AddLabelled(item, name, labelled);
  for (const LabelledBlock& block : labelled) {
    saw_blocks_ = true;
    left_instance_ |= in.point != here_;
    if (!in.point->mod->instantiated_gen_bodies.contains(block.items)) continue;
    found.push_back({&OpenGenerateBlock(*block.items, block.index, *in.scope),
                     in.point, block.is_loop ? std::size_t{1} : 0});
  }
}

void ValueScopes::AddBlocks(std::string_view name, const ScopeAt& in,
                            std::vector<ScopeAt>& found) const {
  const NameScope& scope = *in.scope;
  const Stmt* block = nullptr;
  if (scope.statement != nullptr)
    block = ScopeInChildrenOf(*scope.statement, name);
  if (scope.owner != nullptr) block = ScopeInStatementsOf(*scope.owner, name);
  if (block != nullptr)
    found.push_back({&ScopeOfStatement(*block, scope), in.point});
  if (scope.items == nullptr) return;
  for (const ModuleItem* item : *scope.items)
    AddBlocksOf(*item, name, in, found);
}

ValueScopes::NamedScopes ValueScopes::ScopesNamed(std::string_view name,
                                                  const ScopeAt& in) const {
  NamedScopes named;
  const ValueSymbol* found = FindHere(name, *in.scope);
  if (found != nullptr && found->kind == SymbolKind::kInstance) {
    if (in.point != nullptr) {
      for (const InstancePoint& below : PointsBelow(*found, *in.point))
        named.scopes.push_back({below.scope, &below, found->dims});
    }
  } else if (found == nullptr || MayNameAScope(*found)) {
    AddBlocks(name, in, named.scopes);
    if (named.scopes.empty() && found != nullptr && found->where != nullptr &&
        found->where != in.scope) {
      AddBlocks(name, {found->where}, named.scopes);
    }
  }
  named.is_object = named.scopes.empty() && found != nullptr &&
                    (found->kind != SymbolKind::kOther || found->is_variable ||
                     in.scope->cls != nullptr);
  return named;
}

bool ValueScopes::ReturnsAStructure(const NameScope& subroutine) const {
  return ValueNamed(subroutine.owner->name, subroutine).members != nullptr;
}

bool ValueScopes::NamesFunctionAround(const Expr& name,
                                      const NameScope& scope) const {
  if (name.kind != ExprKind::kIdentifier || !name.scope_prefix.empty())
    return false;
  const NameScope* at = &scope;
  while (at != nullptr && FindHere(name.text, *at) == nullptr) at = at->outer;
  return at != nullptr && at->owner != nullptr &&
         at->owner->name == name.text && !ReturnsAStructure(*at);
}

ValueScopes::NamedScopes ValueScopes::ScopesSeen(std::string_view name,
                                                 const ScopeAt& in) const {
  const NameScope& scope = *in.scope;
  if (scope.owner != nullptr && scope.owner->name == name) {
    if (ReturnsAStructure(scope)) return {.is_object = true};
    return {.scopes = {in}};
  }
  NamedScopes named = ScopesNamed(name, in);
  if (named.scopes.empty() && !named.is_object && scope.module != nullptr &&
      scope.module->name == name) {
    named.scopes.push_back(in);
  }
  return named;
}

ValueScopes::PathEnd ValueScopes::Follow(const NamedScopes& named,
                                         std::span<const PathStep> steps,
                                         std::string_view item) const {
  PathEnd end{.stops = named.is_object};
  for (const ScopeAt& at : named.scopes) {
    if (at.dims != steps.front().selects) continue;
    PathEnd below;
    if (steps.size() == 1) {
      below.value = MemberOf(ValueOfScope(*at.scope), item);
      if (below.value && at.point != nullptr)
        below.value->instance = at.point->mod;
    } else {
      below = Follow(ScopesNamed(steps[1].name, {at.scope, at.point}),
                     steps.subspan(1), item);
    }
    end.stops |= below.stops;
    if (!below.value) continue;
    end.value = !end.value || SameType(*end.value, *below.value)
                    ? *below.value
                    : ScopedValue{};
  }
  return end;
}

std::optional<ScopedValue> ValueScopes::FollowFromTop(
    std::span<const PathStep> steps, std::string_view item) const {
  NamedScopes named;
  for (const InstancePoint* top : tops_) {
    if (top->mod->decl->name == steps.front().name)
      named.scopes.push_back({top->scope, top});
  }
  return Follow(named, steps, item).value;
}

std::optional<ScopedValue> ValueScopes::FollowAbove(
    const InstancePoint& point, std::span<const PathStep> steps,
    std::string_view item) const {
  for (const InstancePoint* at = &point; at->above != nullptr; at = at->above) {
    left_instance_ = true;
    for (const NameScope* scope = at->site; scope != nullptr;
         scope = scope->module == nullptr ? scope->outer : nullptr) {
      const NamedScopes kNamed =
          ScopesSeen(steps.front().name, {scope, at->above});
      if (kNamed.scopes.empty()) continue;
      const PathEnd kEnd = Follow(kNamed, steps, item);
      if (kEnd.stops || kEnd.value) return kEnd.value;
    }
  }
  return FollowFromTop(steps, item);
}

std::optional<ScopedValue> ValueScopes::FollowFrom(
    const NameScope& scope, std::span<const PathStep> steps,
    std::string_view item) const {
  const InstancePoint* const kPoint = PointAround(scope);
  const InstancePoint* point = kPoint;
  for (const NameScope* at = &scope; at != nullptr; at = at->outer) {
    const NamedScopes kNamed = ScopesSeen(steps.front().name, {at, point});
    if (kNamed.is_object || !kNamed.scopes.empty())
      return Follow(kNamed, steps, item).value;
    if (at->module != nullptr) point = nullptr;
  }
  return kPoint == nullptr ? FollowFromTop(steps, item)
                           : FollowAbove(*kPoint, steps, item);
}

const Expr* ValueScopes::StartOf(const Expr* path,
                                 std::vector<PathStep>& steps) {
  if (path->kind == ExprKind::kSelect) {
    const Expr* start = StartOf(path->base, steps);
    ++steps.back().selects;
    return start;
  }
  if (path->kind != ExprKind::kMemberAccess) {
    steps.push_back({path->text});
    return path;
  }
  const Expr* start =
      path->is_scope_resolution ? path : StartOf(path->lhs, steps);
  steps.push_back({path->rhs->text});
  return start;
}

std::optional<ScopedValue> ValueScopes::MemberThroughPath(
    const Expr& access, const NameScope& scope) const {
  if (!binds_) {
    return NamesFunctionAround(*access.lhs, scope)
               ? std::optional<ScopedValue>(ScopedValue{})
               : std::nullopt;
  }
  const std::string_view kItem = access.rhs->text;
  std::vector<PathStep> steps;
  const Expr& start = *StartOf(access.lhs, steps);
  if (start.kind == ExprKind::kIdentifier && start.scope_prefix.empty()) {
    if (start.text == "this" || start.text == "super") return std::nullopt;
    return FollowFrom(scope, steps, kItem);
  }
  if (start.kind == ExprKind::kIdentifier && start.scope_prefix == "$root")
    return FollowFromTop(steps, kItem);
  if (start.kind != ExprKind::kIdentifier &&
      start.kind != ExprKind::kMemberAccess) {
    return std::nullopt;
  }
  const ValueSymbol kNamed = SymbolNamedBy(start, scope);
  if (!MayNameAScope(kNamed) || kNamed.where == nullptr) return std::nullopt;
  NamedScopes named;
  AddBlocks(steps.front().name, {kNamed.where}, named.scopes);
  return Follow(named, steps, kItem).value;
}

std::optional<ScopedValue> ValueScopes::ScopeBelow(
    const ScopedValue& holder, std::string_view name) const {
  if (!binds_ || !IsScope(holder)) return std::nullopt;
  const std::vector<InstancePoint>& builds =
      holder.builds == nullptr ? InterfaceBuilds(*holder.inside)
                               : *holder.builds;
  std::vector<ScopeAt> found;
  for (const InstancePoint& build : builds) {
    const NamedScopes kNamed = ScopesNamed(name, {holder.inside, &build});
    found.insert(found.end(), kNamed.scopes.begin(), kNamed.scopes.end());
  }
  if (found.empty()) return std::nullopt;
  const ScopeAt& first = found.front();
  if (std::ranges::any_of(found, [&first](const ScopeAt& other) {
        return other.scope != first.scope;
      })) {
    return ScopedValue{};
  }
  ScopedValue value = ValueOfScope(*first.scope);
  value.dims = first.dims;
  if (first.scope->module == nullptr) value.builds = &builds;
  return value;
}

}  // namespace delta
