#include <algorithm>
#include <cstdint>
#include <format>
#include <span>
#include <string>
#include <string_view>
#include <utility>

#include "common/arena.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/type_eval.h"
#include "parser/ast_type.h"
#include "simulator/block_enums.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {

void Lowerer::RegisterEnumForCast(std::string_view name,
                                  const RtlirVariable& var) {
  ctx_.SetVariableEnumType(name, var.enum_type_name);
}

static uint32_t EnumWidthOf(uint32_t declared_width, const DataType& type,
                            const DataType& written) {
  uint32_t elements = std::max<uint32_t>(
      1, EvalTypeWidth(type) / EvalTypeWidth(EnumArrayElement(type)));
  uint32_t width = declared_width / elements;
  if (written.kind != DataTypeKind::kNamed ||
      written.packed_dim_left == nullptr) {
    return width;
  }
  return width / std::max<uint32_t>(1, PackedDimProduct(written));
}

static void SetModuleEnumShape(const RtlirModule* mod,
                               const RtlirDesign* design, EnumTypeInfo& info) {
  for (const auto& v : mod->variables) {
    if (v.enum_type_name != info.type_name) continue;
    info.width = EnumWidthOf(v.width, *v.dtype, *v.written_type);
    info.is_4state = v.is_4state;
    info.is_signed = v.is_signed;
    return;
  }
  for (const RtlirNet& net : mod->nets) {
    if (net.enum_type == nullptr || net.enum_type_name != info.type_name)
      continue;
    info.width = EnumWidthOf(net.width, *net.enum_type, *net.written_type);
    info.is_4state = true;
    info.is_signed = net.is_signed;
    return;
  }
  if (design == nullptr) return;
  auto it = design->type_enums.find(info.type_name);
  if (it == design->type_enums.end() || it->second == nullptr) return;
  info.width = EvalTypeWidth(EnumArrayElement(*it->second));
  info.is_4state = Is4stateType(*it->second, TypedefMap{});
  info.is_signed = IsSignedType(*it->second, TypedefMap{});
}

static void RegisterEnumOfMembers(EnumTypeInfo info,
                                  std::span<const RtlirEnumMember> members,
                                  SimContext& ctx, Arena& arena) {
  for (const RtlirEnumMember& m : members)
    info.members.push_back(EnumMemberInfoOf(m, info.width, ctx, arena));
  ctx.RegisterEnumType(info.type_name, info);
}

void Lowerer::RegisterEnumTypes(const RtlirModule* mod) {
  for (const auto& [kName, kEnum] : mod->referenced_enum_types) {
    if (ctx_.FindEnumType(kName)) continue;
    RegisterEnumOfMembers({.type_name = kName,
                           .members = {},
                           .width = kEnum.width,
                           .is_4state = kEnum.is_4state,
                           .is_signed = kEnum.is_signed,
                           .is_reference = true},
                          kEnum.members, ctx_, arena_);
  }
  for (const auto& [kName, kMembers] : mod->enum_types) {
    if (ctx_.FindEnumType(kName)) continue;
    EnumTypeInfo info;
    info.type_name = kName;
    SetModuleEnumShape(mod, design_, info);
    RegisterEnumOfMembers(std::move(info), kMembers, ctx_, arena_);
  }
  RegisterBlockEnumTypes(mod, design_, ctx_, arena_);
}

void Lowerer::RecordEnumOfConstant(std::string_view name,
                                   const RtlirVariable& var,
                                   const RtlirModule& mod) {
  auto found = mod.enum_types.find(var.constant_of_enum);
  if (found == mod.enum_types.end()) return;
  const std::string kKey = std::format(
      "$module@{}::{}", static_cast<const void*>(&mod), var.constant_of_enum);
  if (ctx_.FindEnumType(kKey) == nullptr) {
    const DataType& type = *found->second.front().enumeration;
    RegisterEnumOfMembers({.type_name = *arena_.Create<std::string>(kKey),
                           .members = {},
                           .width = var.width,
                           .is_4state = Is4stateType(type, TypedefMap{}),
                           .is_signed = var.is_signed,
                           .is_reference = false},
                          found->second, ctx_, arena_);
  }
  ctx_.SetStorageEnumType(ctx_.FindVariable(name),
                          ctx_.FindEnumType(kKey)->type_name);
}

void Lowerer::RegisterParamEnumTypes(const RtlirModule* mod) {
  for (const auto& p : mod->params) {
    if (p.is_type_param || p.decl_type == nullptr) continue;
    auto* key = arena_.Create<std::string>(
        inst_prefix_ + std::string(p.gen_block_prefix) + std::string(p.name));
    RecordVariableEnumType(*key, *p.decl_type, ctx_);
  }
}

}  // namespace delta
