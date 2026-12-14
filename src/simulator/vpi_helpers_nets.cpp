#include <algorithm>
#include <string>
#include <string_view>
#include <vector>

#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_model_helpers2.h"
#include "simulator/vpi_model_helpers3.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_simple_expr_uses.h"
#include "simulator/vpi_user.h"

namespace delta {

bool VpiIsInterfaceExprType(int type) {
  return type == vpiInterface || type == vpiModport ||
         type == vpiVirtualInterfaceVar || type == vpiRefObj ||
         type == vpiConstant;
}

bool VpiInterfaceExprIsValid(VpiHandle expr) {
  if (!expr) return false;
  switch (expr->type) {
    case vpiRefObj:
      return expr->actual && (expr->actual->type == vpiInterface ||
                              expr->actual->type == vpiModport);
    case vpiConstant:
      return expr->const_type == vpiNullConst;
    case vpiInterface:
    case vpiModport:
    case vpiVirtualInterfaceVar:
      return true;
    default:
      return false;
  }
}

VpiHandle VpiVirtualInterfaceExpr(VpiHandle var) {
  if (!var || var->type != vpiVirtualInterfaceVar) return nullptr;
  for (auto* child : var->children) {
    if (VpiIsInterfaceExprType(child->type) && VpiInterfaceExprIsValid(child)) {
      return child;
    }
  }
  return nullptr;
}

const char* VpiInterfaceTypespecDefName(VpiHandle interface_typespec) {
  if (!interface_typespec || interface_typespec->type != vpiInterfaceTypespec) {
    return nullptr;
  }
  return interface_typespec->def_name.empty()
             ? nullptr
             : interface_typespec->def_name.c_str();
}

VpiHandle VpiInterfaceTypespecParent(VpiHandle interface_typespec) {
  if (!interface_typespec || interface_typespec->type != vpiInterfaceTypespec) {
    return nullptr;
  }
  return interface_typespec->is_modport ? interface_typespec->parent : nullptr;
}

VpiHandle VpiClockingBlockPrefix(VpiHandle block) {
  if (!block || block->type != vpiClockingBlock) return nullptr;
  if (block->prefix != nullptr) return block->prefix;
  for (auto* child : block->children) {
    if (child->type == vpiVirtualInterfaceVar) return child;
  }
  return nullptr;
}

VpiHandle VpiClockingBlockActual(VpiHandle block) {
  if (!block || block->type != vpiClockingBlock) return nullptr;
  if (block->prefix != nullptr) return block->actual;
  VpiHandle prefix = VpiClockingBlockPrefix(block);
  if (prefix && prefix->actual == nullptr) return nullptr;
  return block->actual;
}

bool VpiIsClockingIODeclExprType(int type) {
  return type == vpiRefObj || VpiIsNetsType(type) || VpiIsVariablesType(type);
}

VpiHandle VpiClockingIODeclExpr(VpiHandle io_decl) {
  if (!io_decl || io_decl->type != vpiClockingIODecl) return nullptr;
  for (auto* child : io_decl->children) {
    if (VpiIsClockingIODeclExprType(child->type)) return child;
  }
  return nullptr;
}

VpiHandle VpiClockingBlockClockingEvent(VpiHandle block) {
  if (!block || block->type != vpiClockingBlock) return nullptr;
  for (auto* child : block->children) {
    if (child->type == vpiEventControl) return child;
  }
  return nullptr;
}

bool VpiIsIoDeclExprType(int type) {
  return type == vpiRefObj || type == vpiInterfaceTfDecl ||
         type == vpiVirtualInterfaceVar || VpiIsNetsType(type) ||
         type == kVpiReg;
}

int VpiIoDeclDirection(int declared_direction, bool passed_by_reference,
                       bool expr_is_ref_obj_to_interface_or_modport,
                       bool expr_is_virtual_interface_var) {
  if (expr_is_ref_obj_to_interface_or_modport ||
      expr_is_virtual_interface_var) {
    return vpiNoDirection;
  }
  if (passed_by_reference) return vpiRef;
  return declared_direction;
}

VpiHandle VpiIoDeclExpr(VpiHandle io_decl) {
  if (!io_decl || io_decl->type != vpiIODecl) return nullptr;
  if (io_decl->io_expr != nullptr) return io_decl->io_expr;
  for (auto* child : io_decl->children) {
    if (VpiIsIoDeclExprType(child->type)) return child;
  }
  return nullptr;
}

int VpiPortTypeFromFormal(bool formal_is_interface, bool formal_is_modport) {
  if (formal_is_modport) return vpiModportPort;
  if (formal_is_interface) return vpiInterfacePort;
  return vpiPort;
}

bool VpiPortDelaysApplicable(int port_type) {
  return port_type != vpiInterfacePort;
}

VpiHandle VpiHighConn(VpiHandle obj) { return obj->high_conn; }

VpiHandle VpiLowConn(VpiHandle obj) {
  if (obj->null_port) return nullptr;
  return obj->low_conn;
}

bool VpiPortScalar(int port_width) { return port_width == 1; }

bool VpiPortVector(int port_width) { return port_width > 1; }

const char* VpiPortName(bool explicitly_named, std::string_view explicit_name,
                        std::string_view inferred_name) {
  if (explicitly_named && !explicit_name.empty()) {
    return explicit_name.data();
  }
  if (!inferred_name.empty()) return inferred_name.data();
  return nullptr;
}

int VpiPortSize(bool is_null_port, int port_width) {
  return is_null_port ? 0 : port_width;
}

static bool VpiIsIntegralTypedNet(int net_type) {
  switch (net_type) {
    case vpiIntegerNet:
    case vpiTimeNet:
    case vpiByteNet:
    case vpiShortIntNet:
    case vpiIntNet:
    case vpiLongIntNet:
    case vpiPackedArrayNet:
      return true;
    default:
      return false;
  }
}

bool VpiNetIsArrayMember(VpiHandle net) {
  return net != nullptr && net->parent != nullptr &&
         net->parent->type == vpiNetArray;
}

bool VpiNetIsPackedArrayMember(VpiHandle net) {
  if (!net || !net->parent || net->parent->type != vpiPackedArrayNet) {
    return false;
  }
  switch (net->type) {
    case vpiStructNet:
    case vpiUnionNet:
    case vpiEnumNet:
    case vpiPackedArrayNet:
      return true;
    default:
      return false;
  }
}

VpiPortGranularity VpiPortsReferenceGranularity(int ref_type) {
  if (ref_type == vpiNetBit) return VpiPortGranularity::kPortBits;
  return VpiPortGranularity::kEntirePort;
}

VpiPortGranularity VpiPortInstReferenceGranularity(
    bool ref_is_bit_or_scalar, bool ref_is_entire_net_or_array,
    bool highconn_bit_index_undeterminable) {
  if (ref_is_entire_net_or_array) return VpiPortGranularity::kEntirePort;
  if (ref_is_bit_or_scalar) {
    return highconn_bit_index_undeterminable ? VpiPortGranularity::kEntirePort
                                             : VpiPortGranularity::kPortBits;
  }
  return VpiPortGranularity::kEntirePort;
}

bool VpiPortInstReferenceQualifies(bool connected_to_any_port_bit) {
  return connected_to_any_port_bit;
}

int VpiNetLineNo(bool implicit, int declared_line) {
  return implicit ? 0 : declared_line;
}

bool VpiHasLocationProperties(int type) {
  switch (type) {
    case vpiCallback:
    case vpiDelayTerm:
    case vpiDelayDevice:
    case vpiInterModPath:
    case vpiIterator:
    case vpiTimeQueue:
    case vpiGenScopeArray:
    case vpiGenScope:
      return false;
    default:
      return true;
  }
}

int VpiNetNettypeValue(bool is_part_of_nettype_net) {
  return is_part_of_nettype_net ? vpiNettypeNetSelect : vpiNettypeNet;
}

bool VpiNetDriverIterationSupported(int nettype_value) {
  return nettype_value != vpiNettypeNetSelect;
}

std::vector<VpiHandle> VpiNetContAssigns(VpiHandle net) {
  std::vector<VpiHandle> assigns;
  const bool kBit = net->type == vpiNetBit;
  const VpiObject* holder = kBit ? net->parent : net;
  if (holder == nullptr) return assigns;
  if (!kBit && std::ranges::any_of(net->children, [](const VpiObject* child) {
        return child->type == vpiNetBit;
      })) {
    return assigns;
  }
  for (VpiObject* child : holder->children) {
    if (child->type == vpiContAssign && (!kBit || VpiUsesExpr(*child, *net))) {
      assigns.push_back(child);
    }
  }
  return assigns;
}

bool VpiNetBitExpanded(VpiHandle net_bit) {
  if (!net_bit->parent) return true;
  return !net_bit->parent->is_vectored;
}

bool VpiNetConstantSelect(bool has_parent, bool all_indices_constant,
                          bool all_elements_static_members) {
  if (!has_parent) return true;
  return all_indices_constant && all_elements_static_members;
}

int VpiNetSize(const VpiNetSizeQuery& query) {
  switch (query.net_type) {
    case vpiInterconnectArray:
      return query.interconnect_array_count;
    case vpiInterconnectNet:
      return query.connected_net_size;
    case vpiNetArray:
      return query.array_element_count;
    case vpiNetBit:
      return 1;
    case vpiStructNet:
    case vpiUnionNet:
      return query.packed ? query.bit_width : query.member_count;
    default:
      break;
  }
  if (VpiIsIntegralTypedNet(query.net_type) || query.net_type == vpiNet ||
      query.net_type == vpiBitNet || query.net_type == vpiEnumNet) {
    return query.bit_width;
  }
  return 0;
}

bool VpiNetScalar(const VpiNetScalarVectorQuery& query) {
  if (query.net_type == vpiNet || query.net_type == vpiBitNet) {
    return !query.has_packed_dimension;
  }
  if (query.net_type == vpiNetBit) return true;
  if (query.net_type == vpiEnumNet) return query.base_is_scalar;
  if (query.net_type == vpiNetArray) return query.element_is_scalar;
  return false;
}

bool VpiNetVector(const VpiNetScalarVectorQuery& query) {
  if (query.net_type == vpiNet || query.net_type == vpiBitNet) {
    return query.has_packed_dimension;
  }
  if (query.net_type == vpiNetBit) return false;
  if (query.net_type == vpiEnumNet) return query.base_is_vector;
  if (query.net_type == vpiStructNet || query.net_type == vpiUnionNet) {
    return query.packed;
  }
  if (query.net_type == vpiNetArray) return query.element_is_vector;
  return VpiIsIntegralTypedNet(query.net_type);
}

bool VpiNetElementIteratorApplies(int net_type) {
  return net_type == vpiPackedArrayNet;
}

bool VpiNetStructUnionMember(VpiHandle net) {
  if (net->type == vpiNetBit || !net->parent) return false;
  return net->parent->type == vpiStructNet || net->parent->type == vpiUnionNet;
}

bool VpiIsInterconnectSubelementType(int type) {
  return type == vpiInterconnectArray || type == vpiInterconnectNet;
}

bool VpiIsInterconnectArrayDataTypespec(int typespec_type) {
  return typespec_type == vpiArrayTypespec ||
         typespec_type == vpiPackedArrayTypespec;
}

bool VpiIsInterconnectStructDataTypespec(int typespec_type) {
  return typespec_type == vpiStructTypespec ||
         typespec_type == vpiUnionTypespec;
}

int VpiInterconnectNetTypespecType(VpiHandle interconnect_net) {
  for (auto* child : interconnect_net->children) {
    if (VpiIsTypespecType(child->type)) return child->type;
  }
  return 0;
}

bool VpiIsPrimitiveArrayType(int type) {
  switch (type) {
    case vpiPrimitiveArray:
    case vpiGateArray:
    case vpiSwitchArray:
    case vpiUdpArray:
      return true;
    default:
      return false;
  }
}

bool VpiIsNetsType(int type) {
  switch (type) {
    case kVpiNet:
    case vpiNetBit:
    case vpiNetArray:
    case vpiStructNet:
    case vpiUnionNet:
    case vpiEnumNet:
    case vpiIntegerNet:
    case vpiTimeNet:
    case vpiBitNet:
    case vpiByteNet:
    case vpiShortIntNet:
    case vpiIntNet:
    case vpiLongIntNet:
    case vpiRealNet:
    case vpiShortRealNet:
    case vpiPackedArrayNet:
    case vpiInterconnectNet:
    case vpiInterconnectArray:
      return true;
    default:
      return false;
  }
}

bool VpiIsNetClassType(int type) {
  return VpiIsNetsType(type) && type != vpiNetBit && type != vpiNetArray &&
         type != vpiInterconnectArray;
}

bool VpiIsBitObjectType(int type) {
  return type == vpiPortBit || type == vpiNetBit || type == vpiRegBit ||
         type == vpiContAssignBit;
}

static bool VpiModPathTermMatches(int type, VpiHandle term) {
  const bool kIsOut = term->direction == kVpiOutput;
  if (type == vpiModPathOut) return kIsOut;
  if (kIsOut) return false;
  return type == vpiModDataPathIn ? term->data_path_term
                                  : !term->data_path_term;
}

std::vector<VpiHandle> VpiModPathTerms(int type, VpiHandle path) {
  std::vector<VpiHandle> terms;
  for (auto* child : path->children) {
    if (child->type != vpiPathTerm) continue;
    if (VpiModPathTermMatches(type, child)) terms.push_back(child);
  }
  return terms;
}

bool VpiIsInstanceArrayType(int type) {
  switch (type) {
    case vpiInstanceArray:
    case vpiModuleArray:
    case vpiInterfaceArray:
    case vpiProgramArray:
      return true;
    default:
      return VpiIsPrimitiveArrayType(type);
  }
}

VpiHandle VpiInstanceArrayConnections(VpiHandle instance_array) {
  if (!instance_array) return nullptr;
  if (!VpiIsInstanceArrayType(instance_array->type)) return nullptr;
  for (auto* child : instance_array->children) {
    if (child->type == vpiOperation) return child;
  }
  return nullptr;
}

}  // namespace delta
