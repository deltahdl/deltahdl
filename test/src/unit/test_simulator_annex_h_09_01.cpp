#include <gtest/gtest.h>

#include <algorithm>
#include <optional>
#include <string>
#include <vector>

#include "fixture_vpi_run.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

using namespace delta;

namespace {

struct ModuleInstantiatedTwice {
  DpiRuntime rt;

  ModuleInstantiatedTwice() {
    Register("top.i1_m", 1);
    Register("top.i2_m", 2);
  }

  void Register(const char* scope_name, int instance) {
    DpiRtExport exp;
    exp.sv_name = "sv_export";
    exp.scope_name = scope_name;
    exp.impl = [instance](const std::vector<DpiArgValue>&) -> DpiArgValue {
      return DpiArgValue::FromInt(instance);
    };
    rt.RegisterExport(exp);
  }

  int InstanceReachedFrom(const char* import_scope,
                          std::optional<const char*> set_scope) {
    DpiScope decl_scope;
    decl_scope.name = import_scope;
    rt.EnterContextImportCall("ctx", decl_scope);
    DpiScope named;
    if (set_scope.has_value()) {
      named.name = *set_scope;
      rt.SetScope(&named);
    }
    DpiArgValue result = DpiArgValue::FromInt(-1);
    rt.CallExportFromImport("sv_export", {}, &result);
    rt.LeaveImportCall();
    return result.AsInt();
  }
};

TEST(DpiAndVpiContext, TheRuntimeHasOneExportInstancePerInstantiatedScope) {
  ModuleInstantiatedTwice m;
  EXPECT_EQ(m.rt.Exports().size(), 2u);
  EXPECT_EQ(m.InstanceReachedFrom("top.i2_m", std::nullopt), 2);
  EXPECT_EQ(m.InstanceReachedFrom("top.i1_m", std::nullopt), 1);
}

TEST(DpiAndVpiContext, TheRuntimeRunsTheInstanceSvSetScopeNamedBeforeTheCall) {
  ModuleInstantiatedTwice m;
  EXPECT_EQ(m.InstanceReachedFrom("top.i2_m", "top.i1_m"), 1);
}

std::vector<std::string>& CallSiteScopes() {
  static std::vector<std::string> names;
  return names;
}

PLI_INT32 NoteTheScopeOfTheCallSite(PLI_BYTE8*) {
  vpiHandle call = vpi_handle(vpiSysTfCall, nullptr);
  vpiHandle scope = call == nullptr ? nullptr : vpi_handle(vpiScope, call);
  const char* name =
      scope == nullptr ? nullptr : vpi_get_str(vpiFullName, scope);
  CallSiteScopes().emplace_back(name == nullptr ? "" : name);
  return 0;
}

class VpiContextOfASystemTask : public VpiDesignRun {};

TEST_F(VpiContextOfASystemTask, ItIsTheScopeOfEachCallSite) {
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$where");
  data.calltf = &NoteTheScopeOfTheCallSite;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
  CallSiteScopes().clear();
  Run("module m; initial $where; endmodule\n"
      "module top;\n"
      "  m i1();\n"
      "  m i2();\n"
      "  initial $where;\n"
      "endmodule\n");
  std::vector<std::string> seen = CallSiteScopes();
  std::ranges::sort(seen);
  EXPECT_EQ(seen, (std::vector<std::string>{"top", "top.i1", "top.i2"}));
}

}  // namespace
