#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/declared_constness.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/nearer_assertion_names.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

bool IsConditionalGenerateConstruct(ModuleItemKind k) {
  return k == ModuleItemKind::kGenerateIf || k == ModuleItemKind::kGenerateCase;
}

bool IsDirectlyNestedBlock(const std::vector<ModuleItem*>& body,
                           bool has_begin_end) {
  return !has_begin_end && body.size() == 1 &&
         IsConditionalGenerateConstruct(body[0]->kind);
}

std::unordered_set<std::string_view> NamesDeclaredIn(
    const std::vector<ModuleItem*>& items) {
  std::unordered_set<std::string_view> names;
  for (const ModuleItem* item : items) {
    names.insert(item->name);
    names.insert(item->inst_name);
    names.insert(item->gate_inst_name);
    ForEachDeclaredEnumMember(
        DeclaredTypeOf(item),
        [&names](std::string_view member) { names.insert(member); });
  }
  return names;
}

static std::unordered_set<std::string_view> LoopIndexNames(
    const GenBlockConsts& loops) {
  std::unordered_set<std::string_view> names;
  for (const auto& loop : loops) names.insert(loop.first);
  return names;
}

void Elaborator::RecordNearerAssertionNames(
    const std::vector<ModuleItem*>& items,
    const std::unordered_set<std::string_view>& others) {
  RecordNearerNames(
      items, others,
      [this](std::string_view package) -> const ProvidedNames& {
        return NamesProvidedBy(unit_, pkg_provided_names_, package);
      },
      property_registry_);
}

void Elaborator::RecordModulesAssertionNames(const ModuleDecl& decl) {
  std::unordered_set<std::string_view> others;
  for (const auto& names : enclosing_scope_names_) {
    others.insert(names.begin(), names.end());
  }
  for (const PortDecl& port : decl.ports) others.insert(port.name);
  for (const auto& param : decl.params) others.insert(param.first);
  RecordNearerAssertionNames(decl.items, others);
}

void Elaborator::ElaborateGenerateBlockBody(
    const std::vector<ModuleItem*>& items, RtlirModule* mod) {
  GenBlockConsts enclosing_loops = gen_loop_consts_;
  const std::unordered_set<std::string_view> kOwnNames = NamesDeclaredIn(items);
  std::erase_if(gen_loop_consts_, [&kOwnNames](const auto& loop) {
    return kOwnNames.contains(loop.first);
  });
  const LocalNameFrame kLoopsInReach(LoopIndexNames(gen_loop_consts_));
  auto enclosing_enum_member_names = enum_member_names_;
  for (std::string_view name : kOwnNames) enum_member_names_.erase(name);
  mod->instantiated_gen_bodies.insert_or_assign(&items, gen_prefix_scopes_);
  gen_body_owners_.push_back(&items);
  EnterFoldedTypeRefOwner(&items);
  const std::size_t kEnclosingNames = property_registry_.NearerCount();
  RecordNearerAssertionNames(items, LoopIndexNames(gen_loop_consts_));
  ElaborateGenerateItems(items, mod);
  property_registry_.ForgetNearer(kEnclosingNames);
  gen_body_owners_.pop_back();
  enum_member_names_ = std::move(enclosing_enum_member_names);
  gen_loop_consts_ = std::move(enclosing_loops);
}

void Elaborator::ElaborateConditionalGenerateBlock(
    const ConditionalGenerateBlock& block, RtlirModule* mod) {
  if (IsDirectlyNestedBlock(block.body, block.has_begin_end)) {
    mod->instantiated_gen_bodies.insert_or_assign(&block.body,
                                                  gen_prefix_scopes_);
    ElaborateGenerateItems(block.body, mod);
    return;
  }
  std::string saved_prefix = gen_prefix_;
  gen_prefix_ = std::format("{}{}_", saved_prefix, block.name);
  gen_prefix_scopes_.push_back(InternedGenPrefix());
  gen_block_path_.push_back(
      {block.name_is_generated ? std::string_view{} : block.name,
       false,
       0,
       block.name,
       {}});
  mod->gen_block_instances.push_back(gen_block_path_);
  ElaborateGenerateBlockBody(block.body, mod);
  gen_block_path_.pop_back();
  gen_prefix_scopes_.pop_back();
  gen_prefix_ = saved_prefix;
}

void Elaborator::ElaborateGenerateIf(ModuleItem* item, RtlirModule* mod,
                                     const ScopeMap& scope) {
  auto cond = EvalConstTypeRefCompare(item->gen_cond, mod);
  if (!cond) cond = ConstEvalInt(item->gen_cond, scope);
  if (!cond) {
    diag_.Error(item->loc, "generate-if condition is not constant",
                Subclause("27.5"));
    return;
  }
  if (*cond) {
    ElaborateConditionalGenerateBlock(
        {item->name, item->name_is_generated, item->gen_body,
         item->gen_body_has_begin_end},
        mod);
    return;
  }
  if (item->gen_else == nullptr) return;

  if (item->gen_else->gen_cond != nullptr) {
    ElaborateGenerateIf(item->gen_else, mod, scope);
    return;
  }
  ElaborateConditionalGenerateBlock(
      {item->gen_else->name, item->gen_else->name_is_generated,
       item->gen_else->gen_body, item->gen_else->gen_body_has_begin_end},
      mod);
}

static bool CaseItemsAreConstant(DiagEngine& diag, const ModuleItem& item,
                                 const ScopeMap& scope) {
  bool all_constant = true;
  for (const auto& ci : item.gen_case_items) {
    for (const auto* pat : ci.patterns) {
      if (ConstEvalInt(pat, scope)) continue;
      diag.Error(pat->range.start,
                 "generate-case item expression is not constant",
                 Subclause("27.3"));
      all_constant = false;
    }
  }
  return all_constant;
}

static bool MatchesCasePattern(const std::vector<Expr*>& patterns,
                               int64_t selector, const ScopeMap& scope) {
  return std::any_of(patterns.begin(), patterns.end(), [&](const Expr* pat) {
    return ConstEvalInt(pat, scope) == selector;
  });
}

void Elaborator::ElaborateGenerateCase(ModuleItem* item, RtlirModule* mod,
                                       const ScopeMap& scope) {
  const bool kTypeSelector =
      ResolveTypeRefOperandArray(item->gen_cond, mod).has_value();
  std::optional<int64_t> selector;
  if (!kTypeSelector) selector = ConstEvalInt(item->gen_cond, scope);
  if (!kTypeSelector && !selector) {
    diag_.Error(item->loc, "generate-case selector is not constant",
                Subclause("27.5"));
    return;
  }
  if (!kTypeSelector && !CaseItemsAreConstant(diag_, *item, scope)) return;
  auto matches = [&](const std::vector<Expr*>& patterns) {
    if (!kTypeSelector) return MatchesCasePattern(patterns, *selector, scope);
    return std::any_of(patterns.begin(), patterns.end(), [&](const Expr* p) {
      return TypeRefsMatch(item->gen_cond, p, mod).value_or(false);
    });
  };
  const GenerateCaseItem* default_item = nullptr;
  for (const auto& ci : item->gen_case_items) {
    if (ci.is_default) {
      default_item = &ci;
      continue;
    }
    if (matches(ci.patterns)) {
      ElaborateConditionalGenerateBlock(
          {ci.label, ci.name_is_generated, ci.body, ci.has_begin_end}, mod);
      return;
    }
  }
  if (default_item == nullptr) return;
  ElaborateConditionalGenerateBlock(
      {default_item->label, default_item->name_is_generated, default_item->body,
       default_item->has_begin_end},
      mod);
}

std::string_view Elaborator::EnterImportStep(const ImportItem& import_item,
                                             RtlirModule* mod) {
  const std::string kOfThisBlock = std::format("{}:import", gen_prefix_);
  const std::string kStep =
      std::format("{}{}:", kOfThisBlock, mod->imports.size());
  const std::string_view kInterned{
      arena_.AllocString(kStep.c_str(), kStep.size()), kStep.size()};
  auto at = gen_prefix_scopes_.end() - 1;
  if (import_item.is_wildcard) {
    at = std::find_if(gen_prefix_scopes_.begin(), at,
                      [&kOfThisBlock](std::string_view step) {
                        return step.starts_with(kOfThisBlock);
                      });
  }
  gen_prefix_scopes_.insert(at, kInterned);
  mod->imports.back().scope_prefix = kInterned;
  mod->instantiated_gen_bodies.insert_or_assign(
      static_cast<const std::vector<ModuleItem*>*>(gen_body_owners_.back()),
      gen_prefix_scopes_);
  return kInterned;
}

void Elaborator::ElaborateGenerateBlockImport(ModuleItem* item,
                                              RtlirModule* mod) {
  mod->gen_block_imports.push_back({item, gen_block_path_});
  ScopeMap enclosing_constants = cu_param_scope_;
  ElaborateGenerateBlockItem(item, mod);
  cu_param_scope_ = std::move(enclosing_constants);
  const std::string_view kStep = EnterImportStep(item->import_item, mod);
  RecordBlockImport(item->import_item, kStep, mod);
  std::erase_if(gen_loop_consts_, [&](const auto& loop) {
    const bool kInReach =
        NearestDeclarationOf(loop.first, *mod, gen_prefix_scopes_).loop_index !=
        nullptr;
    if (!kInReach) ForgetLocalName(loop.first);
    return !kInReach;
  });
}

}  // namespace delta
