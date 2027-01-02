#include <cstddef>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/elaborator.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/sensitivity.h"
#include "elaborator/unit_scope_order.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"

namespace delta {

static const std::vector<ModuleItem*>& ItemsOfBlock(const void* body) {
  return *static_cast<const std::vector<ModuleItem*>*>(body);
}

static GenBlockPrefixes BlocksDownTo(std::size_t depth,
                                     const GenBlockPrefixes& scopes) {
  GenBlockPrefixes outer;
  for (auto step = scopes.begin(); depth > 0; ++step) {
    outer.push_back(*step);
    if (!IsDeclarationStep(*step)) --depth;
  }
  return outer;
}

std::string_view Elaborator::ImportOriginAmong(
    const std::vector<ModuleItem*>& items, std::string_view name) {
  return ImportedNameOrigin(unit_, pkg_provided_names_, items, name);
}

bool Elaborator::BlockSuppliesName(std::size_t depth, std::string_view name) {
  const std::vector<ModuleItem*>& items =
      ItemsOfBlock(gen_body_owners_[depth - 1]);
  return gen_block_path_[depth - 1].genvar == name ||
         NamesDeclaredIn(items).contains(name) ||
         !ImportOriginAmong(items, name).empty();
}

std::size_t Elaborator::NearestSupplier(std::size_t outermost,
                                        std::string_view name) {
  std::size_t nearest = gen_body_owners_.size();
  while (nearest > outermost && !BlockSuppliesName(nearest, name)) --nearest;
  return nearest;
}

std::optional<std::string> Elaborator::PrefixDeclaring(std::size_t depth,
                                                       std::string_view name) {
  if (NearestSupplier(depth, name) == depth) return std::string();
  while (depth > 0 && !BlockSuppliesName(depth, name)) --depth;
  if (depth > 0 && gen_block_path_[depth - 1].genvar == name)
    return std::nullopt;
  const ModuleDecl& decl = *module_decl_path_.back();
  const std::vector<ModuleItem*>& items =
      depth > 0 ? ItemsOfBlock(gen_body_owners_[depth - 1]) : decl.items;
  const bool kDeclared = depth > 0 ? NamesDeclaredIn(items).contains(name)
                                   : ModuleDeclaresName(&decl, name);
  const std::string_view kOrigin =
      kDeclared ? std::string_view{} : ImportOriginAmong(items, name);
  return kOrigin.empty() ? BlockScopeMark(depth) : std::string(kOrigin) + "::";
}

std::vector<const std::vector<ModuleItem*>*> Elaborator::GenerateBodies()
    const {
  std::vector<const std::vector<ModuleItem*>*> bodies;
  bodies.reserve(gen_body_owners_.size());
  for (const void* owner : gen_body_owners_)
    bodies.push_back(&ItemsOfBlock(owner));
  return bodies;
}

void Elaborator::AddInferenceCallees(const Stmt* body, RtlirModule* mod) {
  InferenceFuncs& calls = inference_funcs_;
  calls.entered.clear();
  calls.imported.clear();
  calls.class_names.clear();
  calls.block_depth = gen_body_owners_.size();
  calls.prefix_declaring = [this](std::size_t depth, std::string_view name) {
    return PrefixDeclaring(depth, name);
  };
  calls.constants_at = [this, mod](std::size_t depth) {
    return BuildConstantScope(mod, BlocksDownTo(depth, gen_prefix_scopes_));
  };
  const std::vector<const std::vector<ModuleItem*>*> kBlocks = GenerateBodies();
  const std::function<const ModuleDecl*(std::string_view)> kFind =
      [this](std::string_view name) -> const ModuleDecl* {
    return FindModuleInScope(name);
  };
  const std::function<std::string_view(const std::vector<ModuleItem*>&,
                                       std::string_view)>
      kOrigin =
          [this](const std::vector<ModuleItem*>& items, std::string_view name) {
            return ImportOriginAmong(items, name);
          };
  AddScopedCallFunctions(body,
                         {module_decl_path_, *unit_, kFind, kBlocks, kOrigin},
                         arena_, calls);
}

}  // namespace delta
