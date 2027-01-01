#include "elaborator/implicit_port_target.h"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

using Kind = ImplicitPortTarget::Kind;

ConnectedSignalType TypeOfConstant(const RtlirParamDecl& param,
                                   const TypedefMap& typedefs) {
  const ParamStorageShape kShape = ParamStorageShapeOf(param);
  if (!param.decl_type_implicit) {
    return {.width = param.is_string_value ? 0 : kShape.width,
            .signing = SignalSigning{
                .is_signed = kShape.is_signed,
                .is_4state = Is4stateType(*param.decl_type, typedefs),
                .is_real = ResolvesToRealType(*param.decl_type, typedefs)}};
  }
  if (param.is_real_value) {
    return {.width = param.value_is_shortreal ? 32U : 64U,
            .signing = SignalSigning{
                .is_signed = false, .is_4state = false, .is_real = true}};
  }
  return {
      .width = kShape.width,
      .signing = SignalSigning{
          .is_signed = kShape.is_signed, .is_4state = true, .is_real = false}};
}

std::size_t BlocksIn(const GenBlockPrefixes& steps) {
  return static_cast<std::size_t>(std::ranges::count_if(
      steps, [](std::string_view step) { return !IsDeclarationStep(step); }));
}

std::string_view InnermostBlock(const GenBlockPrefixes& steps) {
  return BlockAtDepth(steps, BlocksIn(steps));
}

class ImplicitTargetSearch {
 public:
  ImplicitTargetSearch(std::string_view name, const ImplicitTargetScope& scope)
      : name_(name), scope_(scope) {}

  ImplicitPortTarget Run() const {
    const std::size_t kBlocks = BlocksIn(scope_.blocks);
    if (std::ranges::find(scope_.procedure_locals, name_) !=
        scope_.procedure_locals.end())
      return {.kind = Kind::kSignal, .block_depth = kBlocks};
    std::size_t depth = kBlocks + 1;
    for (auto step = scope_.blocks.rbegin(); step != scope_.blocks.rend();
         ++step) {
      const bool kDeclares = IsDeclarationStep(*step);
      if (!kDeclares) --depth;
      std::optional<ImplicitPortTarget> target =
          kDeclares ? ImportedBy(*step, depth) : DeclaredBy(*step);
      if (!target) continue;
      target->block_depth = depth;
      return *target;
    }
    const std::optional<ImplicitPortTarget> kDeclared = DeclaredBy({});
    return kDeclared ? *kDeclared
                     : ImportedBy({}, 0).value_or(ImplicitPortTarget{});
  }

 private:
  std::optional<ImplicitPortTarget> ImportedBy(std::string_view step,
                                               std::size_t depth) const {
    for (const RtlirImport& import : scope_.mod.imports) {
      if (import.scope_prefix != step) continue;
      if (import.from_unit && !scope_.sees_the_unit) continue;
      if (!import.is_wildcard && import.item_name != name_) continue;
      const std::optional<Kind> kKind =
          scope_.kind_in_package(import.package_name, name_);
      if (!kKind) continue;
      if (import.is_wildcard && !scope_.wildcard_counts_at(depth)) continue;
      return ImplicitPortTarget{.kind = *kKind,
                                .package = import.package_name,
                                .type = TypeOfSignal(name_, scope_.mod)};
    }
    return std::nullopt;
  }

  std::optional<ImplicitPortTarget> SignalOf(std::string_view block) const {
    const std::string kStored = std::string(block) + std::string(name_);
    const std::optional<std::string_view> kSignal =
        StoredSignal(kStored, scope_.mod);
    if (!kSignal) return std::nullopt;
    const auto kLabel = std::ranges::find_if(
        scope_.mod.variables, [&](const RtlirVariable& variable) {
          return variable.is_enum_constant && variable.name == *kSignal;
        });
    const bool kIsLabel = kLabel != scope_.mod.variables.end();
    if (kIsLabel && kLabel->is_declared_outside) return std::nullopt;
    return ImplicitPortTarget{
        .kind = kIsLabel ? Kind::kConstant : Kind::kSignal,
        .stored = *kSignal,
        .type = TypeOfSignal(*kSignal, scope_.mod)};
  }

  std::optional<ImplicitPortTarget> DeclaredBy(std::string_view block) const {
    std::optional<ImplicitPortTarget> signal = SignalOf(block);
    if (signal) return signal;
    const auto kLoop = scope_.mod.loop_indices.find(block);
    if (kLoop != scope_.mod.loop_indices.end() && kLoop->second.name == name_) {
      return ImplicitPortTarget{
          .kind = Kind::kConstant,
          .type = {
              .width = 32,
              .signing = SignalSigning{
                  .is_signed = true, .is_4state = true, .is_real = false}}};
    }
    for (const RtlirParamDecl& param : scope_.mod.params) {
      if (param.name != name_ || param.gen_block_prefix != block) continue;
      if (param.is_type_param) return ImplicitPortTarget{};
      return ImplicitPortTarget{.kind = Kind::kConstant,
                                .type = TypeOfConstant(param, scope_.typedefs)};
    }
    const bool kIsType = std::ranges::any_of(
        scope_.mod.block_types, [&](const RtlirBlockType& type) {
          return type.name == name_ && type.gen_block_prefix == block;
        });
    if (kIsType) return ImplicitPortTarget{};
    if (scope_.takes_assertion_items && DeclaresAssertionItem(block))
      return ImplicitPortTarget{.kind = Kind::kAssertionItem};
    return std::nullopt;
  }

  bool DeclaresAssertionItem(std::string_view block) const {
    const bool kSequenceOrProperty = std::ranges::any_of(
        scope_.mod.assertion_item_decls,
        [&](const RtlirAssertionItemDecl& decl) {
          return decl.clocking_block == nullptr && decl.item->name == name_ &&
                 InnermostBlock(decl.gen_block_prefixes) == block;
        });
    return kSequenceOrProperty || DeclaresClockingBlock(block);
  }

  bool DeclaresClockingBlock(std::string_view block) const {
    const auto& in_blocks = scope_.mod.gen_block_clocking;
    if (!block.empty()) {
      return std::ranges::any_of(
          in_blocks, [&](const RtlirGenBlockClocking& clocking) {
            return clocking.block->name == name_ &&
                   InnermostBlock(clocking.gen_block_prefixes) == block;
          });
    }
    return std::ranges::any_of(
        scope_.mod.clocking_blocks, [&](const ModuleItem* clocking) {
          return clocking->name == name_ &&
                 std::ranges::find(in_blocks, clocking,
                                   &RtlirGenBlockClocking::block) ==
                     in_blocks.end();
        });
  }

  std::string_view name_;
  const ImplicitTargetScope& scope_;
};

}  // namespace

ImplicitPortTarget FindImplicitPortTarget(std::string_view name,
                                          const ImplicitTargetScope& scope) {
  return ImplicitTargetSearch(name, scope).Run();
}

}  // namespace delta
