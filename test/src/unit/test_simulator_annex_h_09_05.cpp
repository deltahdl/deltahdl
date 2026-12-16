#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_vpi_run.h"
#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_scope_names.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/vpi_user.h"

using namespace delta;

namespace {

class VpiFromAContextImport : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    Run("module top; initial $noop; endmodule\n");

    DpiRtFunction scan;
    scan.sv_name = "scan_design";
    scan.is_context = true;
    scan.return_type = DataTypeKind::kInt;
    scan.impl = [](const std::vector<DpiArgValue>&) -> DpiArgValue {
      int tops = 0;
      vpiHandle it = vpi_iterate(vpiModule, nullptr);
      while (it != nullptr && vpi_scan(it) != nullptr) ++tops;
      vpiHandle call_site = vpi_handle(vpiSysTfCall, nullptr);
      return DpiArgValue::FromInt(call_site == nullptr ? tops : -1);
    };
    rt_.RegisterImport(scan);
  }

  int ScanFromTheImport() {
    DpiScope decl_scope;
    decl_scope.name = "top";
    rt_.EnterContextImportCall("scan_design", decl_scope);
    DpiArgValue result = rt_.CallImport("scan_design", {});
    rt_.LeaveImportCall();
    return result.AsInt();
  }

  DpiRuntime rt_;
};

TEST_F(VpiFromAContextImport, TheImportScansTheTopModulesAndHasNoCallSite) {
  EXPECT_EQ(ScanFromTheImport(), 1);
}

class VpiFromADesignsImport : public VpiDesignRun {
 protected:
  void RunImport(const std::string& qualifier, int (*body)()) {
    std::string src = "module t;\n  import \"DPI-C\" ";
    src += qualifier;
    src += " function int from_c();\n  int r;\n  initial r = from_c();\n";
    src += "endmodule\n";
    RunDesignWithC(src, f_, {{"from_c", CAddress(body)}}, "annex_h_09_05");
  }
};

PLI_INT32 AskForTheCallSiteInACalltf(PLI_BYTE8*) {
  vpiHandle call_site = vpi_handle(vpiSysTfCall, nullptr);
  const PLI_INT32 kLevel = vpi_chk_error(nullptr);
  SeeInC({call_site == nullptr, kLevel != 0});
  return 0;
}

PLI_BYTE8* TaskNameSeen() {
  static PLI_BYTE8 name[] = "$see_site";
  return name;
}

TEST_F(VpiFromADesignsImport, ASystemTaskAskingForItsCallSiteIsNoError) {
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = TaskNameSeen();
  data.calltf = &AskForTheCallSiteInACalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
  SeenInC().clear();
  Run("module t;\n"
      "  initial $see_site;\n"
      "endmodule\n");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{0, 0}));
}

}  // namespace
