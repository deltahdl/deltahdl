#include <format>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_decls_internal.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static void CheckPortNameRedeclaration(const ModuleItem* item,
                                       const DeclNameTables& tables,
                                       DiagEngine& diag) {
  if (tables.ansi_port_names.count(item->name)) {
    diag.Error(item->loc,
               std::format("redeclaration of ANSI port '{}'", item->name),
               Subclause("23.2.2.1"));
  }
  if (tables.non_ansi_complete_ports.count(item->name)) {
    diag.Error(
        item->loc,
        std::format("redeclaration of port '{}' that has a complete port "
                    "declaration",
                    item->name),
        Subclause("23.2.2.1"));
  }
}

static const DataType* VectorNamedBy(const DataType& type,
                                     const TypedefMap& typedefs) {
  const DataType* array = PackedArrayType(type, typedefs);
  if (array == nullptr) return nullptr;
  const bool kHoldsScalars =
      IsIntegerVectorType(array->kind) || IsNetTypeKind(array->kind);
  return kHoldsScalars ? array : nullptr;
}

static bool RangesDiffer(const PartialPort& port, const DeclTypeRef& object) {
  const DataType* vector = VectorNamedBy(object.dtype, object.typedefs);
  if (vector != nullptr)
    return PackedRangesOf(*vector, object.scope) != port.ranges;
  if (port.ranges.empty() && object.dtype.packed_dim_left == nullptr)
    return false;
  return EvalTypeWidth(object.dtype, object.typedefs, object.scope) !=
         port.width;
}

static void CheckPartialPortOrNameRedeclaration(const ModuleItem* item,
                                                const DeclTypeRef& decl_type,
                                                DeclNameTables tables,
                                                std::string_view kind_word,
                                                DiagEngine& diag) {
  auto it = tables.non_ansi_partial_ports.find(item->name);
  if (it != tables.non_ansi_partial_ports.end() &&
      RangesDiffer(it->second, decl_type)) {
    diag.Error(item->loc,
               std::format("vector range of {} '{}' does not match its port "
                           "declaration",
                           kind_word, item->name),
               Subclause("23.2.2.1"));
  }
  if (!tables.declared_names.insert(tables.scoped_name).second) {
    diag.Error(item->loc, std::format("redeclaration of '{}'", item->name),
               Subclause(tables.redeclares_net_or_variable ? "6.5" : "23.9"));
  }
}

void CheckDeclRedeclaration(const ModuleItem* item,
                            const DeclTypeRef& decl_type, DeclNameTables tables,
                            std::string_view kind_word, DiagEngine& diag) {
  CheckPortNameRedeclaration(item, tables, diag);
  CheckPartialPortOrNameRedeclaration(item, decl_type, tables, kind_word, diag);
}

void Elaborator::DeclareInModuleNameSpace(std::string_view name,
                                          SourceLoc loc) {
  if (name.empty()) return;
  const std::string_view kWritten = DeclaredNameOf(name);
  if (gen_prefix_.empty() && (ansi_port_names_.contains(kWritten) ||
                              non_ansi_complete_ports_.contains(kWritten) ||
                              non_ansi_partial_ports_.contains(kWritten))) {
    diag_.Error(loc, std::format("redeclaration of port '{}'", kWritten),
                Subclause("3.13"));
    return;
  }
  if (!declared_names_.insert(ScopedName(kWritten)).second) {
    diag_.Error(loc, std::format("redeclaration of '{}'", kWritten),
                Subclause("23.9"));
  }
  declared_names_.insert(ScopedName(name));
}

static void TakeTypeOfBody(const DataType& type, const TypedefMap& typedefs,
                           const ScopeMap& scope, RtlirPort& port) {
  if (port.port_expr == nullptr)
    port.width = EvalTypeWidth(type, typedefs, scope);
  port.data_kind = ResolvedTypeKind(type, typedefs);
  port.is_4state = IsNetTypeKind(type.kind) || Is4stateType(type, typedefs);
}

bool Elaborator::ReconcilePartialPort(const ModuleItem& item, bool decl_signed,
                                      NetType net_type, RtlirModule* mod) {
  const std::string_view kName = item.name;
  const auto kPort = non_ansi_partial_ports_.find(kName);
  if (kPort == non_ansi_partial_ports_.end()) return decl_signed;
  if (kPort->second.direction == Direction::kInout &&
      net_type == NetType::kNone)
    ReportVariableAsInout(item.loc, kName, diag_);
  bool effective = decl_signed || non_ansi_signed_ports_.count(kName) != 0;
  if (effective) non_ansi_signed_ports_.insert(kName);
  for (auto& p : mod->ports) {
    if (!p.Declares(kName)) continue;
    TakeTypeOfBody(item.data_type, typedefs_, BuildParamScope(mod), p);
    if (effective) p.is_signed = true;
    p.is_var = net_type == NetType::kNone;
    p.net_type = net_type;
    p.declared_net_type = net_type;
  }
  return effective;
}

}  // namespace delta
