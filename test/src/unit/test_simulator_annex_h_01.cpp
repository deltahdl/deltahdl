#include <gtest/gtest.h>

#include <vector>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

TEST(DpiForeignSide, EachSideKnowsASubroutineByItsOwnName) {
  DpiRuntime rt;
  DpiRtFunction import;
  import.c_name = "c_side_name";
  import.sv_name = "sv_side_name";
  import.return_type = DataTypeKind::kInt;
  import.impl = [](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(1);
  };
  rt.RegisterImport(import);
  EXPECT_EQ(DpiGlobalName(import), "c_side_name");
  EXPECT_NE(rt.FindImport("sv_side_name"), nullptr);
  EXPECT_EQ(rt.FindImport("c_side_name"), nullptr);

  DpiRtExport exported;
  exported.c_name = "c_exported";
  exported.sv_name = "sv_exported";
  exported.impl = [](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(2);
  };
  rt.RegisterExport(exported);
  EXPECT_EQ(DpiGlobalName(exported), "c_exported");
  EXPECT_NE(rt.FindExport("sv_exported"), nullptr);
  EXPECT_EQ(rt.FindExport("c_exported"), nullptr);

  DpiRtFunction unnamed;
  unnamed.sv_name = "same_on_both";
  unnamed.return_type = DataTypeKind::kInt;
  unnamed.impl = [](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(3);
  };
  rt.RegisterImport(unnamed);
  EXPECT_EQ(DpiGlobalName(unnamed), "same_on_both");
  EXPECT_NE(rt.FindImport("same_on_both"), nullptr);

  DpiRtExport unnamed_export;
  unnamed_export.sv_name = "exported_on_both";
  unnamed_export.impl = [](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(4);
  };
  rt.RegisterExport(unnamed_export);
  EXPECT_EQ(DpiGlobalName(unnamed_export), "exported_on_both");
  EXPECT_NE(rt.FindExport("exported_on_both"), nullptr);
}

}  // namespace
