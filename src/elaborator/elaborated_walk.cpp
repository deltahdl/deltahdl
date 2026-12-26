#include <algorithm>
#include <cstddef>
#include <functional>
#include <map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/rtlir.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using BuiltBlocks = std::vector<const std::vector<ModuleItem*>*>;

BuiltBlocks BlocksBuiltIn(const RtlirModule& mod) {
  BuiltBlocks blocks;
  blocks.reserve(mod.instantiated_gen_bodies.size());
  for (const auto& [kBlock, kPrefixes] : mod.instantiated_gen_bodies)
    blocks.push_back(kBlock);
  std::ranges::sort(blocks, std::less<>());
  return blocks;
}

}  // namespace

bool ScopedWalk::IsBuilt(const std::vector<ModuleItem*>& block) const {
  return elaborated_ == nullptr ||
         elaborated_->instantiated_gen_bodies.contains(&block);
}

void ScopedWalk::ReachSpecialization(const DataType& type,
                                     const NameScope& scope) const {
  if (scopes_.BindsTypeParameters()) scopes_.TypeOf(type, scope);
}

void ScopedWalk::ReachSpecialization(const Expr& e,
                                     const NameScope& scope) const {
  if (scopes_.BindsTypeParameters() && e.kind == ExprKind::kMemberAccess &&
      e.is_scope_resolution) {
    scopes_.TypeNamedBy(*e.lhs, scope);
  }
}

void ScopedWalk::ReachBaseClass(const ClassDecl& cls,
                                const NameScope& scope) const {
  if (scopes_.BindsTypeParameters() && !cls.base_class.empty())
    scopes_.BaseValueOf(scope);
}

void ScopedWalk::WalkOutOfBlockBodies(const ClassDecl& cls,
                                      const NameScope& scope) {
  const std::vector<ModuleItem*>* around = scope.outer->outer->items;
  if (around == nullptr) return;
  for (const ModuleItem* item : *around) {
    if (item->method_class == cls.name) WalkBody(*item, scope);
  }
}

void ScopedWalk::WalkInstances(const std::vector<RtlirModule*>& tops) {
  std::vector<ReachedModule> reached;
  std::unordered_set<const RtlirModule*> seen;
  for (const RtlirModule* top : tops) {
    seen.insert(top);
    reached.push_back(
        {top, &scopes_.InstanceScope(*top->decl, nullptr, scopes_.Unit())});
  }
  std::map<std::pair<const NameScope*, BuiltBlocks>, InstanceSites> walked;
  for (std::size_t i = 0; i < reached.size(); ++i) {
    const ReachedModule kAt = reached[i];
    const auto [kWalk, kFresh] =
        walked.try_emplace({kAt.scope, BlocksBuiltIn(*kAt.mod)});
    if (kFresh) {
      elaborated_ = kAt.mod;
      instance_sites_ = &kWalk->second;
      WalkModule(*kAt.mod->decl, *kAt.scope);
    }
    for (const ReachedModule& below : InstancesBelow(kAt, kWalk->second)) {
      if (seen.insert(below.mod).second) reached.push_back(below);
    }
  }
  elaborated_ = nullptr;
  instance_sites_ = nullptr;
}

std::vector<ScopedWalk::ReachedModule> ScopedWalk::InstancesBelow(
    const ReachedModule& at, const InstanceSites& sites) const {
  std::vector<ReachedModule> below;
  for (const RtlirModuleInst& child : at.mod->children) {
    if (child.resolved == nullptr) continue;
    const auto kSite = sites.find(child.item);
    const NameScope& from = kSite == sites.end() ? *at.scope : *kSite->second;
    below.push_back(
        {child.resolved,
         &scopes_.InstanceScope(*child.resolved->decl, child.item, from)});
  }
  return below;
}

void ScopedWalk::WalkElaborated(const CompilationUnit& unit,
                                const std::vector<RtlirModule*>& tops) {
  scopes_.BindTypeParameters();
  for (const PackageDecl* package : unit.packages)
    WalkItems(package->items, scopes_.PackageScope(package->name));
  WalkItems(unit.cu_items, scopes_.Unit());
  for (const ClassDecl* cls : unit.classes)
    WalkDeclaredClass(*cls, scopes_.Unit());
  WalkInstances(tops);
  for (std::size_t i = 0; i < scopes_.Specializations().size(); ++i) {
    const NameScope& scope = *scopes_.Specializations()[i];
    WalkClass(*scope.cls, scope);
    WalkOutOfBlockBodies(*scope.cls, scope);
  }
}

}  // namespace delta
