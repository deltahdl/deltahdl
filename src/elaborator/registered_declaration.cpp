#include <algorithm>
#include <cstddef>
#include <string_view>
#include <unordered_set>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"

namespace delta {

const RtlirParamDecl* RegisteredParamNamed(std::string_view name) {
  const RtlirModule* mod = RegisteredModule();
  if (mod == nullptr || DeclaresLocalName(name)) return nullptr;
  if (const RtlirParamDecl* param =
          NearestParam(name, *mod, RegisteredGenPrefixes()))
    return param;
  auto specparam =
      std::ranges::find(mod->specparams, name, &RtlirParamDecl::name);
  return specparam == mod->specparams.end() ? nullptr : &*specparam;
}

NearestDeclaration RegisteredDeclarationNamed(std::string_view name) {
  const RtlirModule* mod = RegisteredModule();
  if (mod == nullptr) return {};
  const NearestDeclaration kNearest =
      NearestDeclarationOf(name, *mod, RegisteredGenPrefixes());
  if (kNearest.loop_index == nullptr && DeclaresLocalName(name)) return {};
  return kNearest;
}

ScopeMap RegisteredConstants() {
  ScopeMap scope;
  if (const RtlirModule* mod = RegisteredModule())
    BindModuleConstants(*mod, RegisteredGenPrefixes(), scope);
  return scope;
}

static GenBlockPrefixes BlocksDownTo(std::string_view block) {
  const GenBlockPrefixes& blocks = RegisteredGenPrefixes();
  const std::size_t kDepth = ScopeDepth(block, blocks).value_or(0);
  GenBlockPrefixes down_to = blocks;
  down_to.resize(kDepth);
  return down_to;
}

static std::unordered_set<std::string_view> LoopIndicesInReach() {
  std::unordered_set<std::string_view> names;
  for (const RtlirLoopIndex& index : RegisteredModule()->loop_indices) {
    if (ScopeDepth(index.gen_block_prefix, RegisteredGenPrefixes()) &&
        RegisteredDeclarationNamed(index.name).loop_index != nullptr)
      names.insert(index.name);
  }
  return names;
}

DeclaringBlockFrame::DeclaringBlockFrame(std::string_view gen_block_prefix)
    : blocks_(BlocksDownTo(gen_block_prefix)), names_(LoopIndicesInReach()) {}

}  // namespace delta
