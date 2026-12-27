#include "elaborator/implicit_port_target.h"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"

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
                .is_4state = Is4stateType(*param.decl_type, typedefs)}};
  }
  if (param.is_real_value) {
    return {.width = param.value_is_shortreal ? 32U : 64U,
            .signing = SignalSigning{.is_signed = false, .is_4state = false}};
  }
  return {.width = kShape.width,
          .signing =
              SignalSigning{.is_signed = kShape.is_signed, .is_4state = true}};
}

class ImplicitTargetSearch {
 public:
  ImplicitTargetSearch(std::string_view name, const ImplicitTargetScope& scope,
                       bool wildcard_counts)
      : name_(name), scope_(scope), wildcard_counts_(wildcard_counts) {}

  ImplicitPortTarget Run() const {
    const auto kBlocks = std::ranges::count_if(
        scope_.blocks,
        [](std::string_view step) { return !IsImportStep(step); });
    std::size_t depth = static_cast<std::size_t>(kBlocks) + 1;
    for (auto step = scope_.blocks.rbegin(); step != scope_.blocks.rend();
         ++step) {
      const bool kIsImport = IsImportStep(*step);
      if (!kIsImport) --depth;
      std::optional<ImplicitPortTarget> target =
          kIsImport ? ImportedBy(*step) : DeclaredBy(*step);
      if (!target) continue;
      target->block_depth = depth;
      return *target;
    }
    const std::optional<ImplicitPortTarget> kDeclared = DeclaredBy({});
    return kDeclared ? *kDeclared
                     : ImportedBy({}).value_or(ImplicitPortTarget{});
  }

 private:
  std::optional<ImplicitPortTarget> ImportedBy(std::string_view step) const {
    for (const RtlirImport& import : scope_.mod.imports) {
      if (import.scope_prefix != step) continue;
      if (import.is_wildcard ? !wildcard_counts_ : import.item_name != name_)
        continue;
      const std::optional<Kind> kKind =
          scope_.kind_in_package(import.package_name, name_);
      if (kKind) return ImplicitPortTarget{.kind = *kKind};
    }
    return std::nullopt;
  }

  std::optional<ImplicitPortTarget> DeclaredBy(std::string_view block) const {
    const std::string kStored = std::string(block) + std::string(name_);
    if (const std::optional<std::string_view> kSignal =
            StoredSignal(kStored, scope_.mod)) {
      const bool kIsConstant = std::ranges::any_of(
          scope_.mod.variables, [&](const RtlirVariable& variable) {
            return variable.is_enum_constant && variable.name == *kSignal;
          });
      return ImplicitPortTarget{
          .kind = kIsConstant ? Kind::kConstant : Kind::kSignal,
          .stored = *kSignal,
          .type = TypeOfSignal(*kSignal, scope_.mod)};
    }
    const auto kLoop = scope_.mod.loop_indices.find(block);
    if (kLoop != scope_.mod.loop_indices.end() && kLoop->second.name == name_) {
      return ImplicitPortTarget{
          .kind = Kind::kConstant,
          .type = {
              .width = 32,
              .signing = SignalSigning{.is_signed = true, .is_4state = true}}};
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
    return std::nullopt;
  }

  std::string_view name_;
  const ImplicitTargetScope& scope_;
  bool wildcard_counts_;
};

}  // namespace

ImplicitPortTarget FindImplicitPortTarget(std::string_view name,
                                          const ImplicitTargetScope& scope,
                                          bool wildcard_counts) {
  return ImplicitTargetSearch(name, scope, wildcard_counts).Run();
}

}  // namespace delta
