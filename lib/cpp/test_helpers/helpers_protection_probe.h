#pragma once

#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "preprocessor/protect_processing.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {

struct WrittenItemsSeen {
  int cont_assign = -1;
  int process = -1;
  int block = -1;
  int assertion = -1;
};

struct ProtectionSeen {
  int sealed_protected = -1;
  int sealed_type = -1;
  bool sealed_nets_reached = true;
  int inner_net_protected = -1;
  int clear_protected = -1;
  bool clear_nets_reached = false;
  WrittenItemsSeen sealed_items;
  WrittenItemsSeen clear_items;
};

inline ProtectionSeen g_protection_seen;

inline VpiObject* NetNamedIn(vpiHandle scope, std::string_view name) {
  if (scope == nullptr) return nullptr;
  for (VpiObject* child : VpiObjectOf(scope)->children) {
    if (child->name == name) return child;
  }
  return nullptr;
}

inline VpiObject* ChildOfType(VpiObject* obj, int type) {
  if (obj == nullptr) return nullptr;
  for (VpiObject* child : obj->children) {
    if (child->type == type) return child;
  }
  return nullptr;
}

inline int ProtectionOf(VpiObject* obj) {
  return obj == nullptr ? -1 : vpi_get(vpiIsProtected, VpiHandleOf(obj));
}

inline WrittenItemsSeen ReadWrittenItems(vpiHandle scope) {
  VpiObject* instance = VpiObjectOf(scope);
  VpiObject* process = ChildOfType(instance, vpiInitial);
  return {ProtectionOf(ChildOfType(instance, vpiContAssign)),
          ProtectionOf(process),
          ProtectionOf(process == nullptr ? nullptr : process->body),
          ProtectionOf(ChildOfType(instance, vpiAssert))};
}

inline PLI_INT32 ReadProtectionCalltf(PLI_BYTE8*) {
  vpiHandle sealed = vpi_handle_by_name(VpiText("u"), nullptr);
  if (sealed != nullptr) {
    g_protection_seen.sealed_protected = vpi_get(vpiIsProtected, sealed);
    g_protection_seen.sealed_type = vpi_get(vpiType, sealed);
    g_protection_seen.sealed_nets_reached =
        vpi_iterate(vpiNet, sealed) != nullptr;
    VpiObject* inner = NetNamedIn(sealed, "inner");
    if (inner != nullptr)
      g_protection_seen.inner_net_protected = inner->is_protected;
    g_protection_seen.sealed_items = ReadWrittenItems(sealed);
  }
  vpiHandle clear = vpi_handle_by_name(VpiText("c"), nullptr);
  if (clear != nullptr) {
    g_protection_seen.clear_protected = vpi_get(vpiIsProtected, clear);
    vpiHandle nets = vpi_iterate(vpiNet, clear);
    g_protection_seen.clear_nets_reached = nets != nullptr;
    if (nets != nullptr) vpi_free_object(nets);
    g_protection_seen.clear_items = ReadWrittenItems(clear);
  }
  return 0;
}

inline constexpr std::string_view kProtectionExchangeKey =
    "protection-exchange-key";

inline std::string SealedProtectedDesignSource() {
  const std::string kAuthored =
      "`pragma protect begin\n"
      "module secret(input a, output y);\n"
      "  wire inner;\n"
      "  assign y = a;\n"
      "  initial begin end\n"
      "  a1: assert property (@(posedge a) a);\n"
      "endmodule\n"
      "`pragma protect end\n"
      "module clear(input a);\n"
      "  wire seen, z;\n"
      "  assign z = a;\n"
      "  initial begin end\n"
      "  a1: assert property (@(posedge a) a);\n"
      "endmodule\n"
      "module t;\n"
      "  wire a, y;\n"
      "  secret u(.a(a), .y(y));\n"
      "  clear c(.a(a));\n"
      "  initial $probe;\n"
      "endmodule\n";
  return EncryptEnvelopes(kAuthored, kProtectionExchangeKey);
}

inline void RegisterProtectionProbe() {
  g_protection_seen = ProtectionSeen();
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$probe");
  data.calltf = &ReadProtectionCalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
}

}  // namespace delta
