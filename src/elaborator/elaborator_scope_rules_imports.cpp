#include <algorithm>
#include <cstddef>
#include <format>
#include <functional>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/block_name_space.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/std_package.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/written_names.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

struct WildcardClaimSearch {
  std::string_view name;
  const ModuleItem* reader;
  bool reached = false;
  std::optional<std::size_t> claimed_at = std::nullopt;
  std::optional<NameAhead> nearest = std::nullopt;
};

namespace {

std::unordered_set<std::string_view> ItemTypeNames(
    const std::vector<ModuleItem*>& items) {
  std::unordered_set<std::string_view> types;
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kTypedef ||
        item->kind == ModuleItemKind::kClassDecl)
      types.insert(DeclaredNameOf(item->name));
  }
  return types;
}

std::unordered_set<std::string_view> ItemSubroutineNames(
    const std::vector<ModuleItem*>& items) {
  std::unordered_set<std::string_view> subroutines;
  for (const ModuleItem* item : items) {
    const bool kSubroutine = item->kind == ModuleItemKind::kFunctionDecl ||
                             item->kind == ModuleItemKind::kTaskDecl ||
                             item->kind == ModuleItemKind::kDpiImport;
    if (kSubroutine && item->method_class.empty())
      subroutines.insert(item->name);
  }
  return subroutines;
}

bool PackageDeclaresType(const CompilationUnit& unit, std::string_view package,
                         std::string_view name) {
  return std::ranges::any_of(unit.packages, [&](const PackageDecl* pkg) {
    return pkg->name == package && ItemTypeNames(pkg->items).contains(name);
  });
}

const ModuleItem* LetAmong(const std::vector<ModuleItem*>& items,
                           std::string_view name) {
  const auto kLet = std::ranges::find_if(items, [&](const ModuleItem* item) {
    return item->kind == ModuleItemKind::kLetDecl && item->name == name;
  });
  return kLet == items.end() ? nullptr : *kLet;
}

const ModuleItem* LetOfPackage(const CompilationUnit& unit,
                               std::string_view package,
                               std::string_view name) {
  const auto kPackage =
      std::ranges::find(unit.packages, package, &PackageDecl::name);
  return kPackage == unit.packages.end() ? nullptr
                                         : LetAmong((*kPackage)->items, name);
}

void BindToLet(Expr* e, const ModuleItem* let) {
  if (e->scope_prefix.empty()) e->bound_let = let;
}

struct OuterBoundRef {
  Expr* ref;
  std::string_view origin;
  int enclosing_scope_depth = -1;
  bool names_a_type = false;
};

using OuterBoundRefs =
    std::unordered_map<std::string_view, std::vector<OuterBoundRef>>;

using LetsByName = std::unordered_map<std::string_view, const ModuleItem*>;

struct LateImportCheck {
  const std::vector<std::string_view>& wildcards;
  std::function<bool(std::string_view)> module_declares;
  std::function<std::string_view(std::string_view)> unit_offer;
  std::function<const ModuleItem*(std::string_view)> unit_let;
  const std::vector<ModuleItem*>& unit_items;
  std::function<bool(std::string_view)> declared;
};

struct ImportRuleCtx {
  DiagEngine& diag;
  const CompilationUnit* unit;
  ProvidedNameCache& pkg_provided_names;
  std::vector<Expr*>& names_bound_outward;
  std::unordered_map<std::string_view, std::pair<std::string_view, SourceLoc>>&
      explicit_imports;
  std::vector<std::string_view>& wildcard_packages;
  std::unordered_map<std::string_view, SourceLoc>& wildcard_claimed;
  std::unordered_set<std::string_view>& seen_decls;
  std::unordered_set<std::string_view>& type_names;
  std::unordered_set<std::string_view>& kept_as_written;
  LetsByName& lets;
  OuterBoundRefs& outer_bound;
  ImportRuleCtx* outer;
  const LateImportCheck* late = nullptr;
  WildcardClaimSearch* search = nullptr;
  int generate_depth = 0;
  bool is_frame = false;
};

struct NestedImportRuleScope {
  std::unordered_map<std::string_view, std::pair<std::string_view, SourceLoc>>
      explicit_imports;
  std::vector<std::string_view> wildcard_packages;
  std::unordered_map<std::string_view, SourceLoc> wildcard_claimed;
  std::unordered_set<std::string_view> seen_decls;
  std::unordered_set<std::string_view> type_names;
  std::unordered_set<std::string_view> kept_as_written;
  LetsByName lets;
  OuterBoundRefs outer_bound;
  ImportRuleCtx ctx;

  explicit NestedImportRuleScope(ImportRuleCtx& outer)
      : ctx{outer.diag,
            outer.unit,
            outer.pkg_provided_names,
            outer.names_bound_outward,
            explicit_imports,
            wildcard_packages,
            wildcard_claimed,
            seen_decls,
            type_names,
            kept_as_written,
            lets,
            outer_bound,
            &outer} {
    ctx.search = outer.search;
    ctx.generate_depth = outer.generate_depth;
  }
};

void TrackImportRuleDecl(ImportRuleCtx& ctx, std::string_view name,
                         SourceLoc loc) {
  if (name.empty()) return;
  name = DeclaredNameOf(name);
  auto wit = ctx.wildcard_claimed.find(name);
  if (wit != ctx.wildcard_claimed.end()) {
    ctx.diag.Error(loc,
                   std::format("declaration of '{}' follows a reference "
                               "resolved through a wildcard package import",
                               name),
                   Subclause("26.3"));
  }
  ctx.seen_decls.insert(name);
  auto bound = ctx.outer_bound.find(name);
  if (bound == ctx.outer_bound.end()) return;
  for (const OuterBoundRef& b : bound->second) {
    if (b.enclosing_scope_depth >= 0) {
      b.ref->enclosing_scope_depth = b.enclosing_scope_depth;
    } else {
      b.ref->scope_prefix = b.origin;
    }
    b.ref->names_outer_type = b.names_a_type;
    if (!b.names_a_type) ctx.names_bound_outward.push_back(b.ref);
  }
  ctx.outer_bound.erase(bound);
}

bool ClaimWildcardCandidate(ImportRuleCtx& ctx, const Expr* e) {
  const std::string_view kName = DeclaredNameOf(e->text);
  std::vector<std::string_view> providers;
  std::unordered_set<std::string_view> origins;
  for (auto pkg : ctx.wildcard_packages) {
    std::string_view origin =
        ProvidedNameOrigin(ctx.unit, ctx.pkg_provided_names, pkg, kName);
    if (origin.empty()) continue;
    if (origins.insert(origin).second) providers.push_back(pkg);
  }
  if (providers.size() > 1) {
    ctx.diag.Error(
        e->range.start,
        std::format("reference to '{}' is ambiguous between wildcard "
                    "imports of packages '{}' and '{}'",
                    kName, providers[0], providers[1]),
        Subclause("26.3"));
    return true;
  }
  if (providers.empty()) return false;
  ctx.wildcard_claimed[kName] = e->range.start;
  ctx.seen_decls.insert(kName);
  return true;
}

std::string_view ExplicitImportOrigin(ImportRuleCtx& ctx,
                                      std::string_view pkg_name,
                                      std::string_view name) {
  std::string_view origin =
      ProvidedNameOrigin(ctx.unit, ctx.pkg_provided_names, pkg_name, name);
  return origin.empty() ? pkg_name : origin;
}

std::string_view WildcardClaimOrigin(ImportRuleCtx& ctx,
                                     std::string_view name) {
  for (auto pkg : ctx.wildcard_packages) {
    std::string_view origin =
        ProvidedNameOrigin(ctx.unit, ctx.pkg_provided_names, pkg, name);
    if (!origin.empty()) return origin;
  }
  return {};
}

std::string_view WildcardOriginAmong(
    ImportRuleCtx& ctx, const std::vector<std::string_view>& packages,
    std::string_view name) {
  for (auto pkg : packages) {
    if (PackageProvidesName(ctx.unit, ctx.pkg_provided_names, pkg, name)) {
      return pkg;
    }
  }
  return {};
}

std::string_view ImportedOrigin(ImportRuleCtx& ctx, std::string_view name) {
  const auto kByName = ctx.explicit_imports.find(name);
  if (kByName == ctx.explicit_imports.end())
    return WildcardClaimOrigin(ctx, name);
  return ExplicitImportOrigin(ctx, kByName->second.first, name);
}

void BindToLetSeenIn(ImportRuleCtx& binder, Expr* e, const ModuleItem* let) {
  if (let == nullptr || !e->scope_prefix.empty()) return;
  e->bound_let = let;
  const std::string_view kName = DeclaredNameOf(e->text);
  const ImportRuleCtx* module = &binder;
  for (ImportRuleCtx* scope = binder.outer; scope != nullptr;
       scope = scope->outer) {
    module = scope;
    if (scope->seen_decls.contains(kName)) {
      scope->names_bound_outward.push_back(e);
      return;
    }
    scope->outer_bound[kName].push_back({.ref = e, .origin = {}});
  }
  if (!module->late->unit_offer(kName).empty())
    binder.names_bound_outward.push_back(e);
}

void NoteOuterBinding(ImportRuleCtx& from, ImportRuleCtx& binder, Expr* e) {
  const std::string_view kName = DeclaredNameOf(e->text);
  std::string_view origin = ImportedOrigin(binder, kName);
  const bool kType = PackageDeclaresType(*binder.unit, origin, kName);
  BindToLetSeenIn(binder, e, LetOfPackage(*binder.unit, origin, kName));
  for (ImportRuleCtx* scope = &from; scope != &binder; scope = scope->outer) {
    scope->outer_bound[kName].push_back(
        {.ref = e, .origin = origin, .names_a_type = kType});
  }
}

void NoteEnclosingBinding(ImportRuleCtx& from, ImportRuleCtx& binder, Expr* e) {
  const std::string_view kName = DeclaredNameOf(e->text);
  const auto kLet = binder.lets.find(kName);
  if (kLet != binder.lets.end()) BindToLetSeenIn(binder, e, kLet->second);
  if ((binder.is_frame && e->bound_let == nullptr) || !e->scope_prefix.empty())
    return;
  for (ImportRuleCtx* scope = &from; scope != &binder; scope = scope->outer) {
    scope->outer_bound[kName].push_back(
        {.ref = e,
         .origin = {},
         .enclosing_scope_depth = binder.is_frame ? -1 : binder.generate_depth,
         .names_a_type = binder.type_names.contains(kName)});
  }
}

void NoteUnitBinding(ImportRuleCtx& from, Expr* e, std::string_view origin) {
  const std::string_view kName = DeclaredNameOf(e->text);
  const bool kType = PackageDeclaresType(*from.unit, origin, kName);
  for (ImportRuleCtx* scope = &from; scope != nullptr; scope = scope->outer) {
    scope->outer_bound[kName].push_back(
        {.ref = e, .origin = origin, .names_a_type = kType});
  }
}

void SettleReferenceBeforeImport(ImportRuleCtx& from, ImportRuleCtx& module,
                                 Expr* e) {
  const LateImportCheck& late = *module.late;
  std::string_view name = e->text;
  std::string_view later =
      WildcardOriginAmong(module, late.wildcards, DeclaredNameOf(name));
  const std::string_view kOffered = late.unit_offer(name);
  BindToLet(e, late.unit_let(name));
  if (later.empty() || late.module_declares(name)) {
    if (e->scope_prefix.empty() && !kOffered.empty()) {
      NoteUnitBinding(from, e, kOffered);
    }
    return;
  }
  if (!kOffered.empty()) {
    e->scope_prefix = kOffered;
    module.names_bound_outward.push_back(e);
    return;
  }
  if (late.declared(name)) return;
  module.diag.Error(e->range.start,
                    std::format("reference to '{}' precedes the wildcard "
                                "import of package '{}' that declares it",
                                name, later),
                    Subclause("26.3"));
}

void SettleFoundReference(ImportRuleCtx& from, ImportRuleCtx& binder, Expr* e,
                          bool is_imported) {
  if (from.search != nullptr) return;
  if (is_imported) {
    NoteOuterBinding(from, binder, e);
  } else {
    NoteEnclosingBinding(from, binder, e);
  }
}

void BindInUnitScope(const ImportRuleCtx& ctx, Expr* e) {
  const ImportRuleCtx* module = &ctx;
  while (module->outer != nullptr) module = module->outer;
  e->bound_let = LetAmong(module->late->unit_items, e->text);
}

void ProcessImportRuleRef(ImportRuleCtx& ctx, Expr* e) {
  const std::string_view kName = DeclaredNameOf(e->text);
  if (kName.empty()) return;
  if (e->scope_prefix == "$unit") BindInUnitScope(ctx, e);
  ImportRuleCtx* module = &ctx;
  for (ImportRuleCtx* scope = &ctx; scope != nullptr; scope = scope->outer) {
    module = scope;
    if (scope->kept_as_written.contains(kName)) return;
    if (scope->seen_decls.count(kName)) {
      const bool kIsImported = scope->wildcard_claimed.contains(kName) ||
                               scope->explicit_imports.contains(kName);
      SettleFoundReference(ctx, *scope, e, kIsImported);
      return;
    }
    if (ClaimWildcardCandidate(*scope, e)) {
      SettleFoundReference(ctx, *scope, e, true);
      return;
    }
  }
  if (ctx.search == nullptr) SettleReferenceBeforeImport(ctx, *module, e);
}

bool CheckAgainstEarlierExplicitImport(ImportRuleCtx& ctx,
                                       const ModuleItem* item,
                                       std::string_view pkg_name) {
  const std::string_view kName = DeclaredNameOf(item->import_item.item_name);
  auto eit = ctx.explicit_imports.find(kName);
  if (eit == ctx.explicit_imports.end()) return false;
  std::string_view earlier = eit->second.first;
  if (ExplicitImportOrigin(ctx, earlier, kName) ==
      ExplicitImportOrigin(ctx, pkg_name, kName)) {
    return true;
  }
  ctx.diag.Error(item->loc,
                 std::format("explicit import of '{}::{}' conflicts with "
                             "earlier explicit import from '{}'",
                             pkg_name, kName, earlier),
                 Subclause("26.3"));
  return true;
}

bool ReportExplicitImportAfterWildcardClaim(ImportRuleCtx& ctx,
                                            const ModuleItem* item,
                                            std::string_view pkg_name) {
  const std::string_view kName = DeclaredNameOf(item->import_item.item_name);
  if (WildcardClaimOrigin(ctx, kName) ==
      ExplicitImportOrigin(ctx, pkg_name, kName)) {
    return false;
  }
  ctx.diag.Error(item->loc,
                 std::format("explicit import of '{}::{}' is illegal because "
                             "'{}' was already referenced through a wildcard "
                             "package import",
                             pkg_name, kName, kName),
                 Subclause("26.5"));
  return true;
}

bool ReportImportOfNoCandidate(ImportRuleCtx& ctx, const ModuleItem* item,
                               std::string_view pkg_name) {
  const std::string_view kName = DeclaredNameOf(item->import_item.item_name);
  bool candidate = pkg_name == "std"
                       ? StdPackageMemberNamed(kName).has_value()
                       : PackageProvidesName(ctx.unit, ctx.pkg_provided_names,
                                             pkg_name, kName);
  if (candidate) return false;
  ctx.diag.Error(item->loc,
                 std::format("explicit import of '{}::{}', which package '{}' "
                             "neither declares nor exports",
                             pkg_name, kName, pkg_name),
                 Subclause("26.3"));
  return true;
}

void HandleExplicitImport(ImportRuleCtx& ctx, const ModuleItem* item,
                          std::string_view pkg_name) {
  const std::string_view kName = DeclaredNameOf(item->import_item.item_name);
  if (ReportImportOfNoCandidate(ctx, item, pkg_name)) return;
  if (CheckAgainstEarlierExplicitImport(ctx, item, pkg_name)) return;
  if (ctx.seen_decls.count(kName)) {
    if (ctx.wildcard_claimed.find(kName) != ctx.wildcard_claimed.end()) {
      if (ReportExplicitImportAfterWildcardClaim(ctx, item, pkg_name)) return;
    } else {
      ctx.diag.Error(item->loc,
                     std::format("explicit import of '{}::{}' collides with "
                                 "existing declaration of '{}'",
                                 pkg_name, kName, kName),
                     Subclause("26.3"));
      return;
    }
  }
  ctx.explicit_imports[kName] = {pkg_name, item->loc};
  ctx.seen_decls.insert(kName);
}

void HandleImportDecl(ImportRuleCtx& ctx, const ModuleItem* item) {
  if (!ImportsACompiledPackage(*ctx.unit, *item)) return;
  auto pkg_name = item->import_item.package_name;
  if (item->import_item.is_wildcard) {
    if (std::find(ctx.wildcard_packages.begin(), ctx.wildcard_packages.end(),
                  pkg_name) == ctx.wildcard_packages.end()) {
      ctx.wildcard_packages.push_back(pkg_name);
    }
    return;
  }
  HandleExplicitImport(ctx, item, pkg_name);
}

void ProcessImportRuleRefs(ImportRuleCtx& ctx, const WrittenNames& refs) {
  for (Expr* ref : refs) ProcessImportRuleRef(ctx, ref);
}

bool DeclaredAbove(ImportRuleCtx& ctx, std::string_view name) {
  const ImportRuleCtx* module = &ctx;
  for (ImportRuleCtx* scope = &ctx; scope != nullptr; scope = scope->outer) {
    module = scope;
    if (scope->seen_decls.contains(name) ||
        !WildcardClaimOrigin(*scope, name).empty())
      return true;
  }
  return !module->late->unit_offer(name).empty();
}

void ProcessNetNames(ImportRuleCtx& ctx, const WrittenNames& nets) {
  for (Expr* net : nets) {
    if (DeclaredAbove(ctx, net->text)) {
      ProcessImportRuleRef(ctx, net);
    } else {
      ctx.seen_decls.insert(net->text);
    }
  }
}

void HandleImportRuleItem(ImportRuleCtx& ctx, const ModuleItem* item);

void HandleStmtImportRules(ImportRuleCtx& ctx, const Stmt* s);

void ProcessStmtOwnRefs(ImportRuleCtx& ctx, const Stmt* s) {
  WrittenNames refs;
  CollectWrittenNames(*s, refs);
  ProcessImportRuleRefs(ctx, refs);
}

void HandleForInitImportRules(ImportRuleCtx& ctx, const Stmt* loop) {
  for (size_t i = 0; i < loop->for_inits.size(); ++i) {
    const Stmt* init = loop->for_inits[i];
    if (loop->for_init_types[i].kind == DataTypeKind::kImplicit) {
      HandleStmtImportRules(ctx, init);
      continue;
    }
    WrittenNames refs;
    CollectWrittenNames(init->rhs, refs);
    ProcessImportRuleRefs(ctx, refs);
    TrackImportRuleDecl(ctx, ExprIdent(init->lhs), init->range.start);
  }
}

bool OpensImportRuleScope(const Stmt* s) {
  return s->kind == StmtKind::kBlock || s->kind == StmtKind::kFork ||
         s->kind == StmtKind::kFor || s->kind == StmtKind::kForeach;
}

void HandleScopeStmtImportRules(ImportRuleCtx& outer, const Stmt* s) {
  NestedImportRuleScope scope(outer);
  scope.ctx.is_frame = true;
  scope.seen_decls.insert(s->foreach_vars.begin(), s->foreach_vars.end());
  HandleForInitImportRules(scope.ctx, s);
  ProcessStmtOwnRefs(scope.ctx, s);
  ForEachChildStmt(s, [&](Stmt* const& sub) {
    if (std::ranges::find(s->for_inits, sub) == s->for_inits.end()) {
      HandleStmtImportRules(scope.ctx, sub);
    }
  });
}

void HandleStmtImportRules(ImportRuleCtx& ctx, const Stmt* s) {
  if (s == nullptr) return;
  if (s->kind == StmtKind::kBlockItemDecl ||
      s->kind == StmtKind::kCheckerInstantiation) {
    HandleImportRuleItem(ctx, s->decl_item);
    return;
  }
  if (OpensImportRuleScope(s)) {
    HandleScopeStmtImportRules(ctx, s);
    return;
  }
  ProcessStmtOwnRefs(ctx, s);
  ForEachChildStmt(s,
                   [&](Stmt* const& sub) { HandleStmtImportRules(ctx, sub); });
  if (s->kind == StmtKind::kVarDecl) {
    TrackImportRuleDecl(ctx, s->var_name, s->range.start);
  }
}

void HandleGenerateBlockImportRules(ImportRuleCtx& outer,
                                    const std::vector<ModuleItem*>& items,
                                    std::string_view genvar) {
  NestedImportRuleScope scope(outer);
  scope.ctx.generate_depth = outer.generate_depth + 1;
  if (!genvar.empty()) scope.seen_decls.insert(genvar);
  scope.kept_as_written = ItemSubroutineNames(items);
  for (const auto* item : items) HandleImportRuleItem(scope.ctx, item);
}

void HandleSubroutineImportRules(ImportRuleCtx& outer, const ModuleItem* item) {
  TrackImportRuleDecl(outer, item->name, item->loc);
  NestedImportRuleScope scope(outer);
  scope.ctx.is_frame = true;
  scope.seen_decls.insert(item->name);
  for (const FunctionArg& arg : item->func_args) {
    scope.seen_decls.insert(arg.name);
  }
  for (const Stmt* s : item->func_body_stmts) {
    HandleStmtImportRules(scope.ctx, s);
  }
}

void HandleConditionalBlockImportRules(ImportRuleCtx& outer,
                                       const std::vector<ModuleItem*>& items,
                                       bool has_begin_end) {
  if (IsDirectlyNestedBlock(items, has_begin_end)) {
    HandleImportRuleItem(outer, items.front());
  } else {
    HandleGenerateBlockImportRules(outer, items, {});
  }
}

void HandleGenerateImportRules(ImportRuleCtx& ctx, const ModuleItem* item) {
  TrackImportRuleDecl(ctx, item->name, item->loc);
  if (item->kind == ModuleItemKind::kGenerateFor) {
    HandleGenerateBlockImportRules(ctx, item->gen_body,
                                   item->gen_init->lhs->text);
    return;
  }
  WrittenNames refs;
  CollectWrittenNames(item->gen_cond, refs);
  for (const auto& ci : item->gen_case_items) {
    for (Expr* pattern : ci.patterns) CollectWrittenNames(pattern, refs);
  }
  ProcessImportRuleRefs(ctx, refs);
  HandleConditionalBlockImportRules(ctx, item->gen_body,
                                    item->gen_body_has_begin_end);
  if (item->gen_else != nullptr) HandleImportRuleItem(ctx, item->gen_else);
  for (const auto& ci : item->gen_case_items) {
    HandleConditionalBlockImportRules(ctx, ci.body, ci.has_begin_end);
  }
}

void HandleAssertionImportRules(ImportRuleCtx& outer, const ModuleItem* item) {
  const WrittenNames kRefs = NamesWrittenInAssertion(*item);
  if (kRefs.empty()) return;
  NestedImportRuleScope scope(outer);
  scope.ctx.is_frame = true;
  scope.seen_decls.insert(item->prop_formals.begin(), item->prop_formals.end());
  for (const auto* locals : {&item->prop_locals, &item->seq_linear.locals}) {
    for (const SeqLocalDecl& local : *locals)
      scope.seen_decls.insert(local.name);
  }
  ProcessImportRuleRefs(scope.ctx, kRefs);
}

void HandleCovergroupImportRules(ImportRuleCtx& outer,
                                 const CovergroupDecl& group) {
  NestedImportRuleScope scope(outer);
  scope.ctx.is_frame = true;
  for (const auto* formals : {&group.formals, &group.event.sample_formals}) {
    for (const FunctionArg& formal : *formals)
      scope.seen_decls.insert(formal.name);
  }
  ProcessImportRuleRefs(scope.ctx, NamesWrittenInCovergroup(group));
}

void HandleLetImportRules(ImportRuleCtx& ctx, const ModuleItem* item) {
  TrackImportRuleDecl(ctx, item->name, item->loc);
  ctx.lets.emplace(DeclaredNameOf(item->name), item);
  NestedImportRuleScope scope(ctx);
  scope.ctx.is_frame = true;
  for (const FunctionArg& formal : item->func_args)
    scope.seen_decls.insert(formal.name);
  WrittenNames refs;
  CollectWrittenNames(item->init_expr, refs);
  ProcessImportRuleRefs(scope.ctx, refs);
}

void TrackEnumConstants(ImportRuleCtx& ctx, const DataType& type,
                        SourceLoc loc) {
  ForEachEnumTypeIn(type, [&](std::string_view, const DataType& enumeration) {
    for (const EnumMember& member : enumeration.enum_members) {
      WrittenNames refs;
      CollectWrittenNames(member.value, refs);
      ProcessImportRuleRefs(ctx, refs);
      TrackImportRuleDecl(ctx, member.name, loc);
    }
  });
}

void HandleDeclarationImportRules(ImportRuleCtx& ctx, const ModuleItem* item) {
  TrackImportRuleDecl(ctx, item->name, item->loc);
  if (item->kind == ModuleItemKind::kTypedef || DeclaresTypeParam(*item))
    ctx.type_names.insert(DeclaredNameOf(item->name));
  if (item->kind == ModuleItemKind::kSequenceDecl ||
      item->kind == ModuleItemKind::kPropertyDecl)
    ctx.kept_as_written.insert(item->name);
  TrackEnumConstants(ctx, item->typedef_type, item->loc);
  TrackEnumConstants(ctx, item->data_type, item->loc);
  WrittenNames refs;
  CollectWrittenNames(item->init_expr, refs);
  ProcessImportRuleRefs(ctx, refs);
  HandleAssertionImportRules(ctx, item);
  if (item->covergroup != nullptr)
    HandleCovergroupImportRules(ctx, *item->covergroup);
  for (const Stmt* action :
       {item->body, item->assert_pass_stmt, item->assert_fail_stmt})
    HandleStmtImportRules(ctx, action);
}

void EndClaimSearch(const ImportRuleCtx& ctx) {
  WildcardClaimSearch& search = *ctx.search;
  search.reached = true;
  for (const ImportRuleCtx* scope = &ctx; scope != nullptr;
       scope = scope->outer) {
    if (!scope->seen_decls.contains(search.name)) continue;
    const auto kDepth = static_cast<std::size_t>(scope->generate_depth);
    if (!scope->is_frame && scope->wildcard_claimed.contains(search.name))
      search.claimed_at = kDepth;
    search.nearest = {.depth = kDepth, .in_a_procedure = scope->is_frame};
    return;
  }
}

void DeclareForTheSearch(ImportRuleCtx& ctx, const ModuleItem& item) {
  if (item.nested_module_decl != nullptr)
    ctx.seen_decls.insert(item.nested_module_decl->name);
  std::vector<BlockLabel> labels;
  CollectNameSpaceLabels(item.body, labels);
  for (const BlockLabel& label : labels) ctx.seen_decls.insert(label.first);
}

void HandleImportRuleItem(ImportRuleCtx& ctx, const ModuleItem* item) {
  if (ctx.search != nullptr && ctx.search->reached) return;
  ProcessImportRuleRefs(ctx, NamesWrittenInItem(*item));
  ProcessNetNames(ctx, NamesWrittenAsNets(*item));
  if (ctx.search != nullptr && ctx.search->reader == item) {
    EndClaimSearch(ctx);
    return;
  }
  if (ctx.search != nullptr) DeclareForTheSearch(ctx, *item);
  switch (item->kind) {
    case ModuleItemKind::kImportDecl:
      HandleImportDecl(ctx, item);
      break;
    case ModuleItemKind::kGenerateIf:
    case ModuleItemKind::kGenerateCase:
    case ModuleItemKind::kGenerateFor:
      HandleGenerateImportRules(ctx, item);
      break;
    case ModuleItemKind::kInitialBlock:
    case ModuleItemKind::kFinalBlock:
    case ModuleItemKind::kAlwaysBlock:
    case ModuleItemKind::kAlwaysCombBlock:
    case ModuleItemKind::kAlwaysFFBlock:
    case ModuleItemKind::kAlwaysLatchBlock:
      HandleStmtImportRules(ctx, item->body);
      break;
    case ModuleItemKind::kContAssign:
      break;
    case ModuleItemKind::kLetDecl:
      HandleLetImportRules(ctx, item);
      break;
    case ModuleItemKind::kModuleInst:
      TrackImportRuleDecl(ctx, item->inst_name, item->loc);
      break;
    case ModuleItemKind::kGateInst:
    case ModuleItemKind::kUdpInst:
      TrackImportRuleDecl(ctx, item->gate_inst_name, item->loc);
      break;
    case ModuleItemKind::kClassDecl:
      TrackImportRuleDecl(ctx, item->class_decl->name, item->loc);
      ctx.type_names.insert(item->class_decl->name);
      break;
    case ModuleItemKind::kFunctionDecl:
    case ModuleItemKind::kTaskDecl:
      if (item->method_class.empty()) {
        HandleSubroutineImportRules(ctx, item);
      } else {
        TrackImportRuleDecl(ctx, item->name, item->loc);
      }
      break;
    default:
      HandleDeclarationImportRules(ctx, item);
      break;
  }
}

void SeedImportRuleSeenDecls(const ModuleDecl* decl,
                             std::unordered_set<std::string_view>& seen_decls) {
  for (const auto& port : decl->ports) {
    if (!port.name.empty() && !port.is_explicit_named)
      seen_decls.insert(port.name);
  }
  for (const auto& [kPname, kPval] : decl->params) {
    if (!kPname.empty()) seen_decls.insert(kPname);
  }
}

}  // namespace

void Elaborator::ValidatePackageImportRules(const ModuleDecl* decl) {
  WalkImportRules(decl, diag_, nullptr);
}

std::optional<std::size_t> Elaborator::DepthClaimingFromAWildcard(
    const ModuleDecl& decl, std::string_view name, const ModuleItem* reader) {
  DiagEngine unheard(diag_.Sources());
  unheard.SetQuiet(true);
  WildcardClaimSearch search{.name = name, .reader = reader};
  WalkImportRules(&decl, unheard, &search);
  return search.claimed_at;
}

std::optional<NameAhead> Elaborator::NearestNameAhead(
    const ModuleDecl& decl, std::string_view name, const ModuleItem* reader) {
  DiagEngine unheard(diag_.Sources());
  unheard.SetQuiet(true);
  WildcardClaimSearch search{.name = name, .reader = reader};
  WalkImportRules(&decl, unheard, &search);
  return search.nearest;
}

void Elaborator::WalkImportRules(const ModuleDecl* decl, DiagEngine& diag,
                                 WildcardClaimSearch* search) {
  explicit_imports_.clear();
  wildcard_packages_.clear();
  wildcard_claimed_.clear();

  wildcard_packages_.push_back("std");

  std::unordered_set<std::string_view> seen_decls;
  std::unordered_set<std::string_view> type_names = decl->type_param_names;
  std::unordered_set<std::string_view> kept_as_written =
      ItemSubroutineNames(decl->items);
  SeedImportRuleSeenDecls(decl, seen_decls);
  LetsByName lets;
  OuterBoundRefs outer_bound;

  std::vector<std::string_view> body_wildcards;
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kImportDecl &&
        item->import_item.is_wildcard) {
      body_wildcards.push_back(item->import_item.package_name);
    }
  }
  const std::vector<ModuleItem*> kUnitBefore =
      UnitItemsBefore(unit_, decl->range.start);
  const auto kOwnLet = [this, &kUnitBefore](std::string_view n) {
    return IsNameInEnclosingScope(n) ? nullptr : LetAmong(kUnitBefore, n);
  };
  const auto kImported = [this, &kUnitBefore](std::string_view n) {
    return ImportedNameOrigin(unit_, pkg_provided_names_, kUnitBefore, n);
  };
  const LateImportCheck kLate{
      .wildcards = body_wildcards,
      .module_declares =
          [this](std::string_view n) { return IsNameInModuleScope(n); },
      .unit_offer = [&](std::string_view n) -> std::string_view {
        if (UnitDeclaresData(unit_, n, decl->range.start) ||
            UnitDeclaresConstant(unit_, n, decl->range.start) ||
            kOwnLet(n) != nullptr) {
          return "$unit";
        }
        return kImported(n);
      },
      .unit_let = [&](std::string_view n) -> const ModuleItem* {
        const ModuleItem* own = kOwnLet(n);
        return own != nullptr ? own : LetOfPackage(*unit_, kImported(n), n);
      },
      .unit_items = kUnitBefore,
      .declared =
          [this](std::string_view n) { return IsDeclaredNameForRhs(n); }};

  ImportRuleCtx ctx{diag,
                    unit_,
                    pkg_provided_names_,
                    names_bound_outward_,
                    explicit_imports_,
                    wildcard_packages_,
                    wildcard_claimed_,
                    seen_decls,
                    type_names,
                    kept_as_written,
                    lets,
                    outer_bound,
                    nullptr,
                    &kLate,
                    search};

  for (const auto* item : decl->items) HandleImportRuleItem(ctx, item);
  if (search != nullptr && !search->reached) EndClaimSearch(ctx);
}

}  // namespace delta
