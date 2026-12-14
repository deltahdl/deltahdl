#pragma once

#include <gtest/gtest.h>

#include <string_view>
#include <vector>

#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

inline delta::DpiArgValue CalledFromAContextImport(
    delta::DpiRuntime& rt, std::string_view export_name,
    const std::vector<delta::DpiArgValue>& args) {
  delta::DpiScope scope;
  scope.name = "top";
  rt.EnterContextImportCall("ctx_import", scope);
  delta::DpiArgValue result = delta::DpiArgValue::FromInt(-1);
  EXPECT_EQ(rt.CallExportFromImport(export_name, args, &result),
            delta::DpiExportCallStatus::kOk)
      << export_name;
  rt.LeaveImportCall();
  return result;
}
