#include <gtest/gtest.h>

#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_in_process.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

struct ExportedGInScope {
  DpiRuntime rt;

  ExportedGInScope() {
    DpiRtExport g;
    g.sv_name = "g";
    g.scope_name = "top.i1_m";
    g.impl = [](const std::vector<DpiArgValue>&) -> DpiArgValue {
      return DpiArgValue::FromInt(7);
    };
    rt.RegisterExport(g);
  }
};

TEST(DpiSubroutineContext, AContextImportInTheSameScopeCallsTheExportAlike) {
  ExportedGInScope design;
  DpiScope decl_scope;
  decl_scope.name = "top.i1_m";
  design.rt.EnterContextImportCall("f_prime", decl_scope);
  DpiArgValue result = DpiArgValue::FromInt(-1);
  EXPECT_EQ(design.rt.CallExportFromImport("g", {}, &result),
            DpiExportCallStatus::kOk);
  EXPECT_EQ(result.AsInt(), 7);
  design.rt.LeaveImportCall();
}

TEST(DpiSubroutineContext, AContextImportInAnotherScopeNeedsSvSetScope) {
  ExportedGInScope design;
  DpiScope decl_scope;
  decl_scope.name = "top.i2_m";
  design.rt.EnterContextImportCall("f_prime", decl_scope);
  DpiArgValue result = DpiArgValue::FromInt(-1);
  EXPECT_EQ(design.rt.CallExportFromImport("g", {}, &result),
            DpiExportCallStatus::kScopeMismatch);
  DpiScope named;
  named.name = "top.i1_m";
  design.rt.SetScope(&named);
  EXPECT_EQ(design.rt.CallExportFromImport("g", {}, &result),
            DpiExportCallStatus::kOk);
  EXPECT_EQ(result.AsInt(), 7);
  design.rt.LeaveImportCall();
}

TEST(DpiSubroutineContext, TheContextIsResetWhenTheExportReturns) {
  DpiRuntime rt;
  DpiScope elsewhere;
  elsewhere.name = "top.elsewhere";
  DpiRtExport g;
  g.sv_name = "g";
  g.scope_name = "top.i1_m";
  g.impl = [&rt, &elsewhere](const std::vector<DpiArgValue>&) -> DpiArgValue {
    rt.SetScope(&elsewhere);
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterExport(g);

  DpiScope decl_scope;
  decl_scope.name = "top.i1_m";
  rt.EnterContextImportCall("f_prime", decl_scope);
  const DpiScope* before = rt.CurrentScope();
  ASSERT_NE(before, nullptr);
  EXPECT_EQ(rt.CallExportFromImport("g", {}, nullptr),
            DpiExportCallStatus::kOk);
  EXPECT_EQ(rt.CurrentScope(), before);
  EXPECT_EQ(rt.CurrentScope()->name, "top.i1_m");
  rt.LeaveImportCall();
}

DpiArgValue CallInstG(std::vector<DpiArgValue>&) {
  return ExportCalledFromC("inst_g", {});
}

TEST(DpiContextInADesign, AnInstancesImportCallsThatInstancesExport) {
  SimFixture f;
  RunWithForeignFunctions(
      "module m #(int ID);\n"
      "  int v = ID;\n"
      "  function int inst_g(); return v; endfunction\n"
      "  export \"DPI-C\" function inst_g;\n"
      "  import \"DPI-C\" context function int f_prime();\n"
      "endmodule\n"
      "module t;\n"
      "  m #(40) u1();\n"
      "  m #(80) u2();\n"
      "  int a, b;\n"
      "  initial #1 begin a = u1.f_prime(); b = u2.f_prime(); end\n"
      "endmodule\n",
      f, {{"f_prime", CallInstG}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 40u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 80u);
}

TEST(DpiContextInADesign, AGenerateBlocksImportCallsThatBlocksExport) {
  SimFixture f;
  RunWithForeignFunctions(
      "module t;\n"
      "  int a, b, c;\n"
      "  function int inst_g(); return 7; endfunction\n"
      "  export \"DPI-C\" function inst_g;\n"
      "  import \"DPI-C\" context function int f_prime();\n"
      "  initial c = f_prime();\n"
      "  if (1) begin : g\n"
      "    function int inst_g(); return 40; endfunction\n"
      "    export \"DPI-C\" function inst_g;\n"
      "    import \"DPI-C\" context function int f_prime();\n"
      "    initial a = f_prime();\n"
      "  end\n"
      "  if (1) begin : h\n"
      "    function int inst_g(); return 80; endfunction\n"
      "    export \"DPI-C\" function inst_g;\n"
      "    import \"DPI-C\" context function int f_prime();\n"
      "    initial b = f_prime();\n"
      "  end\n"
      "endmodule\n",
      f, {{"f_prime", CallInstG}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 40u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 80u);
  EXPECT_EQ(f.ctx.FindVariable("c")->value.ToUint64(), 7u);
}

}  // namespace
