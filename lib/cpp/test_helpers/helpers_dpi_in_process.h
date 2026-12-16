#pragma once

#include <gtest/gtest.h>

#include <functional>
#include <map>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_simulator.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/lowerer.h"

using ForeignFunctions =
    std::map<std::string, delta::DpiRtArgCallback, std::less<>>;

inline void RunWithForeignFunctions(const std::string& src, SimFixture& f,
                                    const ForeignFunctions& functions) {
  const delta::RtlirDesign* design = ElaborateSrc(src, f);
  ASSERT_NE(design, nullptr);
  delta::Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  for (delta::DpiRtFunction& import : f.ctx.AcquireDpiRuntime().Imports()) {
    auto found = functions.find(import.c_name);
    if (found != functions.end()) import.arg_impl = found->second;
  }
  f.scheduler.Run();
}

inline delta::DpiArgValue ExportCalledFromC(
    std::string_view name, const std::vector<delta::DpiArgValue>& args,
    std::vector<delta::DpiArgValue>* written = nullptr) {
  delta::DpiArgValue result = delta::DpiArgValue::FromInt(-1);
  EXPECT_EQ(delta::DpiForeignRuntime()->CallExportFromImport(name, args,
                                                             &result, written),
            delta::DpiExportCallStatus::kOk)
      << name;
  return result;
}
