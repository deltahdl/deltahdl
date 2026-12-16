#include <gtest/gtest.h>

#include <vector>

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

}  // namespace
