#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_declared_import.h"
#include "helpers_dpi_in_process.h"
#include "helpers_reported_error.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_binding.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

TEST(DpiRuntime, RegisterImportAndCall) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_add";
  func.sv_name = "sv_add";
  func.return_type = DataTypeKind::kInt;
  func.impl = [](const std::vector<DpiArgValue>& args) -> DpiArgValue {
    return DpiArgValue::FromInt(args[0].AsInt() + args[1].AsInt());
  };
  rt.RegisterImport(func);

  EXPECT_EQ(rt.Imports().size(), 1u);
  EXPECT_NE(rt.FindImport("sv_add"), nullptr);
  EXPECT_EQ(rt.FindImport("missing"), nullptr);

  auto result = rt.CallImport(
      "sv_add", {DpiArgValue::FromInt(10), DpiArgValue::FromInt(20)});
  EXPECT_EQ(result.AsInt(), 30);
}

TEST(DpiImportLowering, AnImportedFunctionOfTheDesignIsRegistered) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  import \"DPI-C\" function int add_one(input int a);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* dpi = f.ctx.GetDpiRuntime();
  ASSERT_NE(dpi, nullptr);
  EXPECT_NE(ImportNamed(*dpi, "add_one"), nullptr);
}

TEST(DpiImportLowering, AnImportedFunctionCarriesItsFormalsDirections) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  import \"DPI-C\" function void swap(input int a, output int b,\n"
      "                                     inout int c);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* dpi = f.ctx.GetDpiRuntime();
  ASSERT_NE(dpi, nullptr);
  const DpiRtFunction* import = ImportNamed(*dpi, "swap");
  ASSERT_NE(import, nullptr);
  ASSERT_EQ(import->args.size(), 3u);
  EXPECT_EQ(import->args[0].direction, Direction::kInput);
  EXPECT_EQ(import->args[1].direction, Direction::kOutput);
  EXPECT_EQ(import->args[2].direction, Direction::kInout);
  EXPECT_EQ(import->args[1].type, DataTypeKind::kInt);
}

TEST(DpiImportLowering, AnImportedFunctionCarriesItsPackedFormalsWidth) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  import \"DPI-C\" function void take_key(input bit [127:0] key,\n"
      "                                         input int n);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* dpi = f.ctx.GetDpiRuntime();
  ASSERT_NE(dpi, nullptr);
  const DpiRtFunction* import = ImportNamed(*dpi, "take_key");
  ASSERT_NE(import, nullptr);
  ASSERT_EQ(import->args.size(), 2u);
  EXPECT_EQ(import->args[0].width, 128U);
  EXPECT_EQ(import->args[1].width, 0U);
}

TEST(DpiImportLowering, AFormalWithUnpackedDimensionsIsRecordedAsSuch) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  import \"DPI-C\" function void take_arrays(input int open [],\n"
      "                                            input bit [7:0] b [0:3],\n"
      "                                            input bit [7:0] c);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* dpi = f.ctx.GetDpiRuntime();
  ASSERT_NE(dpi, nullptr);
  const DpiRtFunction* import = ImportNamed(*dpi, "take_arrays");
  ASSERT_NE(import, nullptr);
  ASSERT_EQ(import->args.size(), 3u);
  EXPECT_TRUE(import->args[0].has_unpacked_dimensions);
  EXPECT_TRUE(import->args[1].has_unpacked_dimensions);
  EXPECT_FALSE(import->args[2].has_unpacked_dimensions);
}

TEST(DpiImportLowering, ACallToAnUnresolvedImportIsReported) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  import \"DPI-C\" function int add_one(input int a);\n"
      "  int r;\n"
      "  initial r = add_one(1);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "imported subroutine 'add_one' is bound to no foreign implementation", 4,
      "35.5.4"));
}

TEST(DpiImportLowering, AnImportDeclaredInAPackageIsRegistered) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  import \"DPI-C\" function int p_add(input int a, input int b);\n"
      "endpackage\n"
      "module t;\n"
      "  import p::*;\n"
      "  int r;\n"
      "  initial r = p_add(50, 8);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* dpi = f.ctx.GetDpiRuntime();
  ASSERT_NE(dpi, nullptr);
  EXPECT_NE(ImportNamed(*dpi, "p_add"), nullptr);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "imported subroutine 'p_add' is bound to no foreign implementation", 7,
      "35.5.4"));
}

TEST(DpiImportLowering, AnImportDeclaredInAPackageIsReachedThroughItsScope) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p;\n"
      "  import \"DPI-C\" function int p_mul(input int a, input int b);\n"
      "endpackage\n"
      "module t;\n"
      "  int r;\n"
      "  initial r = p::p_mul(7, 8);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "imported subroutine 'p_mul' is bound to no foreign implementation", 6,
      "35.5.4"));
}

TEST(DpiImportLowering, AnImportDeclaredInAChildModuleIsRegistered) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  import \"DPI-C\" function int m_get(input int a);\n"
      "  int r;\n"
      "  initial r = m_get(3);\n"
      "endmodule\n"
      "module t;\n"
      "  m u1();\n"
      "  m u2();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* dpi = f.ctx.GetDpiRuntime();
  ASSERT_NE(dpi, nullptr);
  EXPECT_NE(ImportNamed(*dpi, "m_get"), nullptr);
  EXPECT_EQ(dpi->Imports().size(), 1u);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "imported subroutine 'm_get' is bound to no foreign implementation", 4,
      "35.5.4"));
}

TEST(DpiImportLowering, AnImportDeclaredInAnInterfaceIsRegistered) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "interface ifc;\n"
      "  import \"DPI-C\" function int i_sub(input int a);\n"
      "  int r;\n"
      "  initial r = i_sub(42);\n"
      "endinterface\n"
      "module t;\n"
      "  ifc i();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* dpi = f.ctx.GetDpiRuntime();
  ASSERT_NE(dpi, nullptr);
  EXPECT_NE(ImportNamed(*dpi, "i_sub"), nullptr);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "imported subroutine 'i_sub' is bound to no foreign implementation", 4,
      "35.5.4"));
}

TEST(DpiImportLowering, AnImportDeclaredInTheCompilationUnitIsRegistered) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "import \"DPI-C\" function int unit_add(input int a);\n"
      "module t;\n"
      "  int r;\n"
      "  initial r = unit_add(10);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  auto* dpi = f.ctx.GetDpiRuntime();
  ASSERT_NE(dpi, nullptr);
  EXPECT_NE(ImportNamed(*dpi, "unit_add"), nullptr);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "imported subroutine 'unit_add' is bound to no foreign implementation", 4,
      "35.5.4"));
}

int ReportsADisableOnSeven(int a) { return a == 7 ? 1 : 0; }

void CallsAnIntFunctionOfAnInt(void (*symbol)(), void** args, void* result) {
  auto function = reinterpret_cast<int (*)(int)>(symbol);
  *static_cast<int*>(result) = function(*static_cast<int*>(args[0]));
}

TEST(DpiImportBinding, ABoundImportedTaskReturnsTheIntItsCFunctionReturns) {
  DpiRtFunction task;
  task.sv_name = "t";
  task.c_name = "t";
  task.is_task = true;
  task.return_type = DataTypeKind::kVoid;
  DpiArg formal;
  formal.name = "a";
  formal.type = DataTypeKind::kInt;
  task.args.push_back(formal);
  BindImport(task, reinterpret_cast<void*>(&ReportsADisableOnSeven),
             reinterpret_cast<void*>(&CallsAnIntFunctionOfAnInt));
  ASSERT_TRUE(task.impl);
  EXPECT_EQ(task.impl({DpiArgValue::FromInt(7)}).AsInt(), 1);
  EXPECT_EQ(task.impl({DpiArgValue::FromInt(3)}).AsInt(), 0);
}

void GivesAnInt(int* o) { *o = 84; }

void CallsAGiverOfAnInt(void (*symbol)(), void** args, void*) {
  reinterpret_cast<void (*)(int*)>(symbol)(static_cast<int*>(args[0]));
}

TEST(DpiImportBinding, ABoundImportGivesBackTheOutputItsCFunctionWrites) {
  DpiRtFunction import;
  import.sv_name = "give";
  import.c_name = "give";
  DpiArg formal;
  formal.name = "o";
  formal.type = DataTypeKind::kInt;
  formal.direction = Direction::kOutput;
  import.args.push_back(formal);
  BindImport(import, reinterpret_cast<void*>(&GivesAnInt),
             reinterpret_cast<void*>(&CallsAGiverOfAnInt));
  ASSERT_TRUE(import.arg_impl);
  std::vector<DpiArgValue> args = {DpiArgValue::FromInt(5)};
  import.arg_impl(args);
  EXPECT_EQ(args[0].AsInt(), 84);
}

DpiArgValue GiveSum(std::vector<DpiArgValue>& args) {
  args[2] = DpiArgValue::FromInt(args[0].AsInt() + args[1].AsInt());
  return DpiArgValue::FromInt(0);
}

TEST(DpiImportInADesign, EachGenerateBlockCallsTheImportItDeclares) {
  SimFixture f;
  RunWithForeignFunctions(
      "module t;\n"
      "  int a, b;\n"
      "  if (1) begin : g\n"
      "    import \"DPI-C\" f_one = function int f();\n"
      "    initial a = f();\n"
      "  end\n"
      "  if (1) begin : h\n"
      "    import \"DPI-C\" f_two = function int f();\n"
      "    initial b = f();\n"
      "  end\n"
      "endmodule\n",
      f,
      {{"f_one",
        [](std::vector<DpiArgValue>&) { return DpiArgValue::FromInt(1); }},
       {"f_two",
        [](std::vector<DpiArgValue>&) { return DpiArgValue::FromInt(2); }}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 2u);
}

constexpr const char* kEnablesAnImportedTask =
    "module t;\n"
    "  import \"DPI-C\" task c_sum(input int a, input int b,\n"
    "                            output int sum);\n"
    "  int r, after;\n"
    "  initial begin\n"
    "    c_sum(6, 7, r);\n"
    "    after = r + 1;\n"
    "  end\n"
    "endmodule\n";

TEST(DpiImportInADesign, AnImportedTaskWritesItsOutputBeforeTheNextStatement) {
  SimFixture f;
  RunWithForeignFunctions(kEnablesAnImportedTask, f, {{"c_sum", GiveSum}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 13u);
  EXPECT_EQ(f.ctx.FindVariable("after")->value.ToUint64(), 14u);
}

TEST(DpiImportInADesign, AnImportedTaskBoundToNothingIsReported) {
  SimFixture f;
  RunWithForeignFunctions(kEnablesAnImportedTask, f, {});
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "imported subroutine 'c_sum' is bound to no foreign implementation", 6,
      "35.5.4"));
}

}  // namespace
