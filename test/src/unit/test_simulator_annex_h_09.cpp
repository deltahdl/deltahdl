#include <gtest/gtest.h>

#include <string_view>
#include <utility>
#include <vector>

#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

DpiRuntime RuntimeWithExport(DpiRtCallback export_body) {
  DpiRuntime rt;
  DpiRtFunction ctx;
  ctx.c_name = "c_ctx";
  ctx.sv_name = "ctx_import";
  ctx.is_context = true;
  ctx.impl = [](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(ctx);
  DpiRtFunction plain;
  plain.c_name = "c_plain";
  plain.sv_name = "plain_import";
  plain.impl = [](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(plain);
  DpiRtExport exported;
  exported.c_name = "c_exp";
  exported.sv_name = "sv_exp";
  exported.scope_name = "top";
  exported.impl = std::move(export_body);
  rt.RegisterExport(exported);
  DpiRtExport probe;
  probe.c_name = "c_probe";
  probe.sv_name = "sv_probe";
  probe.impl = [](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterExport(probe);
  return rt;
}

DpiScope Top() {
  DpiScope scope;
  scope.name = "top";
  return scope;
}

DpiExportCallStatus ProbeFrom(DpiRuntime& rt) {
  DpiArgValue result;
  return rt.CallExportFromImport("sv_probe", {}, &result);
}

TEST(DpiContextCallChain, AChainStartsWhenSystemVerilogCallsAnImport) {
  DpiRuntime rt = RuntimeWithExport(nullptr);
  EXPECT_EQ(rt.CurrentImportName(), "");
  EXPECT_EQ(ProbeFrom(rt), DpiExportCallStatus::kNoncontextChain);
  rt.EnterDeclaredImportCall("ctx_import", Top());
  EXPECT_EQ(rt.CurrentImportName(), "ctx_import");
  EXPECT_EQ(ProbeFrom(rt), DpiExportCallStatus::kOk);
  rt.LeaveImportCall();
  EXPECT_EQ(rt.CurrentImportName(), "");
  EXPECT_EQ(ProbeFrom(rt), DpiExportCallStatus::kNoncontextChain);
}

TEST(DpiContextCallChain, ANoncontextImportOpensNoContextChain) {
  DpiRuntime rt = RuntimeWithExport(nullptr);
  rt.EnterDeclaredImportCall("plain_import", Top());
  EXPECT_EQ(rt.CurrentImportName(), "plain_import");
  EXPECT_EQ(ProbeFrom(rt), DpiExportCallStatus::kNoncontextChain);
  rt.LeaveImportCall();
}

struct Observed {
  std::string_view import_inside;
  DpiExportCallStatus probe_inside = DpiExportCallStatus::kOk;
};

TEST(DpiContextCallChain, AnExportCallEndsTheChainAndItsImportsStartAnother) {
  Observed observed;
  DpiRuntime* runtime = nullptr;
  DpiRuntime rt =
      RuntimeWithExport([&observed, &runtime](const std::vector<DpiArgValue>&) {
        runtime->EnterDeclaredImportCall("plain_import", Top());
        observed.import_inside = runtime->CurrentImportName();
        observed.probe_inside = ProbeFrom(*runtime);
        runtime->LeaveImportCall();
        return DpiArgValue::FromInt(0);
      });
  runtime = &rt;
  rt.EnterDeclaredImportCall("ctx_import", Top());
  DpiArgValue result;
  EXPECT_EQ(rt.CallExportFromImport("sv_exp", {}, &result),
            DpiExportCallStatus::kOk);
  EXPECT_EQ(observed.import_inside, "plain_import");
  EXPECT_EQ(observed.probe_inside, DpiExportCallStatus::kNoncontextChain);
  EXPECT_EQ(rt.CurrentImportName(), "ctx_import");
  EXPECT_EQ(ProbeFrom(rt), DpiExportCallStatus::kOk);
  rt.LeaveImportCall();
}

TEST(DpiContextCallChain, TheContextPropertyIsTheInnermostImports) {
  DpiRuntime rt = RuntimeWithExport(nullptr);
  rt.EnterDeclaredImportCall("ctx_import", Top());
  rt.EnterDeclaredImportCall("plain_import", Top());
  EXPECT_EQ(ProbeFrom(rt), DpiExportCallStatus::kNoncontextChain);
  rt.LeaveImportCall();
  EXPECT_EQ(ProbeFrom(rt), DpiExportCallStatus::kOk);
  rt.LeaveImportCall();
}

}  // namespace
