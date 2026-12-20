#include <cstdint>
#include <optional>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/block_enums.h"
#include "simulator/eval_class_params.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/unit_scope_items.h"
#include "simulator/variable.h"
#include "simulator/vcd_dump_state.h"

namespace delta {

std::optional<int64_t> FoldPackageParamValue(const ModuleItem& item,
                                             const PackageDecl& pkg,
                                             const ScopeMap& values,
                                             const SimContext& ctx) {
  DataType type = InPackageScope(item.data_type, pkg);
  return FoldParamValueAtWidth(item.init_expr, values,
                               SimParamTypeWidth(type, values, ctx),
                               SimParamTypeIsSigned(type, ctx));
}

static std::string ScopedEnumKey(const ModuleItem& item,
                                 std::string_view scope_name,
                                 std::string_view member_path,
                                 const DataType& type) {
  if (item.kind != ModuleItemKind::kTypedef || !member_path.empty())
    return WrittenEnumKey(type);
  return std::string(scope_name) + "::" + std::string(item.name);
}

static void RegisterItemEnumConstantVariables(const ModuleItem* item,
                                              std::string_view scope_name,
                                              ScopeMap& values, SimContext& ctx,
                                              Arena& arena) {
  ForEachEnumTypeOfItem(item, [&](std::string_view path, const DataType& type) {
    uint32_t width = EvalTypeWidth(EnumArrayElement(type), {}, values);
    if (width == 0) width = 32;
    bool is_signed = IsSignedType(type, TypedefMap{});
    auto* key =
        arena.Create<std::string>(ScopedEnumKey(*item, scope_name, path, type));
    EnumTypeInfo info{.type_name = *key,
                      .members = {},
                      .width = width,
                      .is_4state = Is4stateType(type, TypedefMap{}),
                      .is_signed = is_signed,
                      .is_reference = false};
    for (const auto& m : FoldEnumMembers(type.enum_members, values, arena)) {
      values[m.name] = m.value;
      auto* qname = arena.Create<std::string>(std::string(scope_name) + "." +
                                              std::string(m.name));
      ctx.Vcd().MarkVcdEnumConstant(*qname);
      Variable* constant = ctx.CreateVariable(*qname, width);
      const EnumMemberInfo kHeld = EnumMemberInfoOf(m, width, ctx, arena);
      constant->value = MakeLogic4VecVal(arena, width, kHeld.value);
      constant->value.words[0].bval = kHeld.xz;
      constant->is_signed = is_signed;
      info.members.push_back(kHeld);
      ctx.SetStorageEnumType(constant, *key);
    }
    if (ctx.FindEnumType(*key) == nullptr) ctx.RegisterEnumType(*key, info);
  });
}

static void RegisterPackageItemEnumConstants(const ModuleItem* item,
                                             const PackageDecl& pkg,
                                             ScopeMap& values, SimContext& ctx,
                                             Arena& arena) {
  RegisterItemEnumConstantVariables(item, pkg.name, values, ctx, arena);
  if (item->kind != ModuleItemKind::kParamDecl) return;
  if (auto v = FoldPackageParamValue(*item, pkg, values, ctx))
    values[item->name] = *v;
}

void RegisterPackageEnumConstants(const RtlirDesign* design, SimContext& ctx,
                                  Arena& arena) {
  for (auto* pkg : design->packages) {
    ScopeMap values = PackageConstants(design->unit_constants, *pkg);
    for (auto* item : pkg->items)
      RegisterPackageItemEnumConstants(item, *pkg, values, ctx, arena);
  }
  ForEachUnitScope(
      design, arena, [&](const CompilationUnit& unit, std::string_view scope) {
        ScopeMap values = UnitConstants(design->unit_constants, unit.cu_items);
        for (const auto* item : unit.cu_items)
          RegisterItemEnumConstantVariables(item, scope, values, ctx, arena);
      });
}

}  // namespace delta
