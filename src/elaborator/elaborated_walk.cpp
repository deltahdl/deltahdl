#include <algorithm>
#include <cstddef>
#include <deque>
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

void ScopedWalk::WalkInstances(std::deque<InstancePoint>& reached) {
  std::unordered_set<const RtlirModule*> seen;
  for (const InstancePoint& top : reached) seen.insert(top.mod);
  std::map<std::pair<const NameScope*, BuiltBlocks>, WalkedModule> walked;
  for (std::size_t i = 0; i < reached.size(); ++i) {
    const InstancePoint& at = reached[i];
    scopes_.StandAt(&at);
    const auto [kWalk, kFresh] =
        walked.try_emplace({at.scope, BlocksBuiltIn(*at.mod)});
    WalkedModule& module = kWalk->second;
    if (kFresh || module.depends_on_place) {
      elaborated_ = at.mod;
      instance_sites_ = &module.sites;
      WalkModule(*at.mod->decl, *at.scope);
      module.depends_on_place |= scopes_.LeftInstance();
    }
    for (const InstancePoint& below : InstancesBelow(at, module.sites)) {
      if (seen.insert(below.mod).second) reached.push_back(below);
    }
  }
  scopes_.StandAt(nullptr);
  elaborated_ = nullptr;
  instance_sites_ = nullptr;
}

std::vector<InstancePoint> ScopedWalk::InstancesBelow(
    const InstancePoint& at, const InstanceSites& sites) const {
  std::vector<InstancePoint> below;
  for (const RtlirModuleInst& child : at.mod->children) {
    if (child.resolved == nullptr) continue;
    const auto kSite = sites.find(child.item);
    const NameScope& from = kSite == sites.end() ? *at.scope : *kSite->second;
    below.push_back(
        {child.resolved,
         &scopes_.InstanceScope(*child.resolved->decl, child.item, from), &from,
         &at});
  }
  return below;
}

void ScopedWalk::WalkSpecialization(const NameScope& scope,
                                    const std::deque<InstancePoint>& reached) {
  const NameScope* module = &scope;
  while (module != nullptr && module->module == nullptr) module = module->outer;
  std::vector<const InstancePoint*> places;
  for (const InstancePoint& at : reached) {
    if (at.scope == module) places.push_back(&at);
  }
  if (places.empty()) places.push_back(nullptr);
  for (const InstancePoint* place : places) {
    scopes_.StandAt(place);
    WalkClass(*scope.cls, scope);
    WalkOutOfBlockBodies(*scope.cls, scope);
    if (!scopes_.LeftInstance() && !scopes_.SawBlocks()) break;
  }
  scopes_.StandAt(nullptr);
}

void ScopedWalk::WalkElaborated(const CompilationUnit& unit,
                                const std::vector<RtlirModule*>& tops) {
  scopes_.BindTypeParameters();
  std::deque<InstancePoint> reached;
  for (const RtlirModule* top : tops) {
    reached.push_back(
        {top, &scopes_.InstanceScope(*top->decl, nullptr, scopes_.Unit())});
    scopes_.AddTop(reached.back());
  }
  for (const PackageDecl* package : unit.packages)
    WalkItems(package->items, scopes_.PackageScope(package->name));
  WalkItems(unit.cu_items, scopes_.Unit());
  for (const ClassDecl* cls : unit.classes)
    WalkDeclaredClass(*cls, scopes_.Unit());
  WalkInstances(reached);
  for (std::size_t i = 0; i < scopes_.Specializations().size(); ++i)
    WalkSpecialization(*scopes_.Specializations()[i], reached);
}

}  // namespace delta
