#pragma once

#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "preprocessor/protect_processing.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {

struct ViewportSeen {
  bool read_reached = false;
  int read_size = -1;
  int read_protected = -1;
  bool read_put_refused = false;
  bool read_write_reached = false;
  int read_write_value = -1;
  bool shut_reached = true;
  bool shut_refused = false;
};

inline ViewportSeen g_viewport_seen;

inline bool ErrorRecorded() {
  s_vpi_error_info info = {};
  return vpi_chk_error(&info) != 0;
}

inline void PutInt(vpiHandle obj, int value) {
  s_vpi_value v = {};
  v.format = vpiIntVal;
  v.value.integer = value;
  vpi_put_value(obj, &v, nullptr, vpiNoDelay);
}

inline PLI_INT32 ReadViewportsCalltf(PLI_BYTE8*) {
  vpiHandle read = vpi_handle_by_name(VpiText("t.u.open_r"), nullptr);
  g_viewport_seen.read_reached = read != nullptr;
  if (read != nullptr) {
    g_viewport_seen.read_size = vpi_get(vpiSize, read);
    g_viewport_seen.read_protected = vpi_get(vpiIsProtected, read);
    PutInt(read, 3);
    g_viewport_seen.read_put_refused = ErrorRecorded();
  }
  vpiHandle read_write = vpi_handle_by_name(VpiText("t.u.open_rw"), nullptr);
  g_viewport_seen.read_write_reached = read_write != nullptr;
  if (read_write != nullptr) {
    PutInt(read_write, 9);
    s_vpi_value v = {};
    v.format = vpiIntVal;
    vpi_get_value(read_write, &v);
    g_viewport_seen.read_write_value = v.value.integer;
  }
  g_viewport_seen.shut_reached =
      vpi_handle_by_name(VpiText("t.u.shut"), nullptr) != nullptr;
  g_viewport_seen.shut_refused = ErrorRecorded();
  return 0;
}

inline constexpr std::string_view kViewportExchangeKey =
    "viewport-exchange-key";

inline std::string SealedViewportDesignSource() {
  const std::string kAuthored =
      "`pragma protect begin\n"
      "`pragma protect viewport = (object = \"secret.open_r\", access = "
      "\"r\")\n"
      "`pragma protect viewport = (object = \"secret.open_rw\", access = "
      "\"rw\")\n"
      "module secret;\n"
      "  logic [7:0] open_r;\n"
      "  logic [7:0] open_rw;\n"
      "  logic [7:0] shut;\n"
      "endmodule\n"
      "`pragma protect end\n"
      "module t;\n"
      "  secret u();\n"
      "  initial $probe;\n"
      "endmodule\n";
  return EncryptEnvelopes(kAuthored, kViewportExchangeKey);
}

inline void RegisterViewportProbe() {
  g_viewport_seen = ViewportSeen();
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$probe");
  data.calltf = &ReadViewportsCalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
}

}  // namespace delta
