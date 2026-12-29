#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_primitives.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct TreeWalk {
  const TreePatternContext& ctx;
  const std::vector<RtlirModule*>& tops;
  std::vector<TreeFrame> lineage;
  std::unordered_set<const RtlirModule*> seen;
};

struct TreePlace {
  const RtlirModule& mod;
  const GenBlockPrefixes& scopes;
  const GenBlockConsts& consts;
  const ClassDecl* cls;
};

ScopeMap TreeConstants(const TreePlace& at, const ScopeMap& unit_constants) {
  ScopeMap constants = unit_constants;
  BindModuleConstants(at.mod, at.scopes, constants);
  for (const auto& [kName, kValue] : at.consts)
    BindDeclaredConstant(constants, kName, kValue);
  return constants;
}

void CheckTreeBody(const PatternBody& body, const TreePlace& at,
                   const TreeWalk& walk) {
  const ScopeMap kConstants = TreeConstants(at, walk.ctx.unit_constants);
  const ClassBodyPlace kBody =
      at.cls == nullptr ? ClassBodyPlace{.decls = BodyDeclScopes(false),
                                         .constants = kConstants}
                        : OpenClassBody(*at.cls, BodyDeclScopes(false),
                                        kConstants, walk.ctx.unit);
  const TreeSite kSite{.mod = at.mod,
                       .scopes = at.scopes,
                       .ancestors = walk.lineage,
                       .tops = walk.tops};
  CheckBodyPatterns(body,
                    {.outer = &kBody.decls,
                     .constants = &kBody.constants,
                     .module = at.mod.decl,
                     .tree = &kSite,
                     .cls = at.cls,
                     .unit = walk.ctx.unit,
                     .class_names = &walk.ctx.class_names,
                     .unit_constants = &walk.ctx.unit_constants},
                    walk.ctx.rules);
}

void CheckTreeClass(const RtlirModule& mod, const ClassDecl& cls,
                    const TreeWalk& walk) {
  static const GenBlockPrefixes kNoScopes;
  static const GenBlockConsts kNoConsts;
  for (const ClassMember* m : cls.members) {
    if (m->kind == ClassMemberKind::kMethod)
      CheckTreeBody(
          {m->method->func_args, m->method->func_body_stmts},
          {.mod = mod, .scopes = kNoScopes, .consts = kNoConsts, .cls = &cls},
          walk);
    if (m->kind == ClassMemberKind::kClassDecl)
      CheckTreeClass(mod, *m->nested_class, walk);
  }
}

void CheckTreeAssign(const RtlirModule& mod, const RtlirContAssign& assign,
                     const TreeWalk& walk) {
  const ModuleItem* item = assign.source_item;
  if (item == nullptr || item->kind != ModuleItemKind::kContAssign) return;
  const ScopeMap kConstants =
      TreeConstants({.mod = mod,
                     .scopes = assign.gen_block_prefixes,
                     .consts = assign.gen_block_consts,
                     .cls = nullptr},
                    walk.ctx.unit_constants);
  const BodyDeclScopes kNoLocals(false);
  const TreeSite kSite{.mod = mod,
                       .scopes = assign.gen_block_prefixes,
                       .ancestors = walk.lineage,
                       .tops = walk.tops};
  CheckAssignedPattern(item->assign_lhs, item->assign_rhs,
                       {.decls = kNoLocals,
                        .constants = kConstants,
                        .module = mod.decl,
                        .tree = &kSite,
                        .cls = nullptr,
                        .unit = walk.ctx.unit,
                        .typedefs = walk.ctx.rules.typedefs,
                        .class_names = walk.ctx.class_names,
                        .unit_constants = walk.ctx.unit_constants},
                       walk.ctx.rules);
}

void CheckTreeItem(const RtlirModule& mod, const ModuleItem& item,
                   const TreeWalk& walk) {
  static const GenBlockPrefixes kNoScopes;
  static const GenBlockConsts kNoConsts;
  if (item.kind == ModuleItemKind::kClassDecl) {
    CheckTreeClass(mod, *item.class_decl, walk);
    return;
  }
  if (item.kind != ModuleItemKind::kFunctionDecl &&
      item.kind != ModuleItemKind::kTaskDecl)
    return;
  const ClassDecl* cls = nullptr;
  if (!item.method_class.empty()) {
    cls = ClassAtSite(item.method_class,
                      {.items = mod.decl->items, .classes = nullptr});
    if (cls == nullptr) return;
  }
  CheckTreeBody(
      {item.func_args, item.func_body_stmts},
      {.mod = mod, .scopes = kNoScopes, .consts = kNoConsts, .cls = cls}, walk);
}

void CheckTreeSwitches(const RtlirModule& mod, const TreeWalk& walk) {
  for (const RtlirSwitchInst& inst : mod.switch_insts) {
    const ScopeMap kConstants =
        TreeConstants({.mod = mod,
                       .scopes = inst.gen_block_prefixes,
                       .consts = inst.gen_block_consts,
                       .cls = nullptr},
                      walk.ctx.unit_constants);
    const TreeSite kSite{.mod = mod,
                         .scopes = inst.gen_block_prefixes,
                         .ancestors = walk.lineage,
                         .tops = walk.tops};
    CheckSwitchTerminals(*inst.item,
                         {.site = kSite,
                          .constants = kConstants,
                          .unit_constants = walk.ctx.unit_constants},
                         walk.ctx.rules.diag);
  }
}

void CheckTreeBodies(const RtlirModule& mod, const TreeWalk& walk) {
  static const std::vector<FunctionArg> kNoFormals;
  for (const RtlirProcess& process : mod.processes) {
    CheckTreeBody({kNoFormals, {process.body}},
                  {.mod = mod,
                   .scopes = process.gen_block_prefixes,
                   .consts = process.gen_block_consts,
                   .cls = nullptr},
                  walk);
  }
  for (const RtlirContAssign& assign : mod.assigns)
    CheckTreeAssign(mod, assign, walk);
  for (const ModuleItem* item : mod.decl->items)
    CheckTreeItem(mod, *item, walk);
  for (const RtlirGenBlockSubroutine& sub : mod.gen_block_subroutines) {
    CheckTreeBody({sub.decl->func_args, sub.decl->func_body_stmts},
                  {.mod = mod,
                   .scopes = sub.gen_block_prefixes,
                   .consts = sub.gen_block_consts,
                   .cls = nullptr},
                  walk);
  }
}

void CheckTreeInstance(const RtlirModule& mod, TreeWalk& walk) {
  if (!walk.seen.insert(&mod).second) return;
  for (const RtlirModuleInst& child : mod.children) {
    if (child.resolved == nullptr) continue;
    walk.lineage.push_back({.mod = &mod, .below = &child});
    CheckTreeInstance(*child.resolved, walk);
    walk.lineage.pop_back();
  }
  CheckTreeBodies(mod, walk);
  CheckTreeSwitches(mod, walk);
}

}  // namespace

void CheckElaboratedTree(const std::vector<RtlirModule*>& tops,
                         const TreePatternContext& ctx) {
  TreeWalk walk{.ctx = ctx, .tops = tops, .lineage = {}, .seen = {}};
  for (const RtlirModule* top : tops) CheckTreeInstance(*top, walk);
}

}  // namespace delta
