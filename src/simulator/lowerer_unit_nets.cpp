#include <string>
#include <string_view>

#include "common/arena.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/unit_scope_items.h"

namespace delta {

static DataType UnitNetType(const DataType& written,
                            const CompilationUnit& unit, std::string_view scope,
                            const CompilationUnit& every_unit) {
  DataType type = InUnitScope(written, unit);
  if (type.kind == DataTypeKind::kNamed && type.scope_name.empty()) {
    type.scope_name = ImportedTypeSource(unit.cu_items, unit.cu_items.size(),
                                         type.type_name, every_unit);
  }
  if (type.scope_name == "$unit") type.scope_name = scope;
  return type;
}

static RtlirNet UnitNetRecord(const ModuleItem& item, const DataType& type,
                              const RtlirDesign& design, SimContext& ctx) {
  RtlirNet net;
  net.name = item.name;
  net.loc = item.loc;
  net.net_type = WrittenNetType(item.data_type);
  net.width = DeclaredTypeWidth(type, ctx);
  net.is_signed = item.data_type.is_signed;
  if (item.data_type.packed_dim_left != nullptr) net.dtype = &item.data_type;
  if (const EnumTypeInfo* info = EnumTypeOfDataType(type, ctx))
    net.enum_type_name = info->type_name;
  auto nettype = design.unit_nettype_nets.find(&item);
  if (nettype == design.unit_nettype_nets.end()) return net;
  net.is_signed = DeclaredTypeIsSigned(type, ctx);
  net.is_user_nettype = true;
  net.nettype_name = nettype->second.nettype;
  net.resolve_func = nettype->second.resolve_func;
  net.default_is_zero = nettype->second.default_is_zero;
  net.dtype = nettype->second.dtype;
  net.data_kind = DeclaredTypeKind(type, ctx);
  return net;
}

void CreateUnitNets(const RtlirDesign* design, SimContext& ctx, Arena& arena) {
  ForEachUnitScope(
      design, arena, [&](const CompilationUnit& unit, std::string_view scope) {
        for (const ModuleItem* item : unit.cu_items) {
          if (item->kind != ModuleItemKind::kNetDecl) continue;
          std::string_view key = *arena.Create<std::string>(
              std::string(scope) + "." + std::string(item->name));
          const DataType kType = UnitNetType(
              WithPackageOwnType(item, scope, ctx, arena)->data_type, unit,
              scope, *design->compilation_unit);
          CreateDeclaredNet(key, UnitNetRecord(*item, kType, *design, ctx),
                            design->cu_timescale, ctx, arena);
        }
      });
}

}  // namespace delta
