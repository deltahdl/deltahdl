#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

namespace {

constexpr std::string_view kOperand = "$unit::w";

::testing::AssertionResult PrecedesItsDeclaration(ElabFixture& f,
                                                  std::string_view name,
                                                  uint32_t line) {
  return ReportedError(f.diag.Diagnostics(),
                       "'$unit::" + std::string(name) +
                           "' precedes its declaration in the compilation unit",
                       line, "3.12.1");
}

uint32_t LineOfOperand(const std::string& source) {
  const auto kAbove = source.substr(0, source.find(kOperand));
  return 1 + static_cast<uint32_t>(std::ranges::count(kAbove, '\n'));
}

struct UnitNamePlace {
  std::string_view name;
  std::string_view body;
  std::string_view declaration = "int w;\n";
};

class UnitScopedNames : public ::testing::TestWithParam<UnitNamePlace> {};

TEST_P(UnitScopedNames, AboveTheUnitsDeclarationAreReported) {
  const std::string kSource =
      std::string(GetParam().body) + std::string(GetParam().declaration);
  SCOPED_TRACE(kSource);
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_TRUE(PrecedesItsDeclaration(f, "w", LineOfOperand(kSource)));
}

TEST_P(UnitScopedNames, BelowTheUnitsDeclarationAreAccepted) {
  const std::string kSource =
      std::string(GetParam().declaration) + std::string(GetParam().body);
  SCOPED_TRACE(kSource);
  EXPECT_TRUE(ElabOk(kSource));
}

TEST_P(UnitScopedNames, NeverDeclaredByTheUnitAreReported) {
  std::string source(GetParam().body);
  const uint32_t kLine = LineOfOperand(source);
  source.replace(source.find(kOperand), kOperand.size(), "$unit::nope");
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "undeclared identifier '$unit::nope'", kLine,
                            "3.12.1"));
}

std::string PlaceName(const ::testing::TestParamInfo<UnitNamePlace>& info) {
  return std::string(info.param.name);
}

INSTANTIATE_TEST_SUITE_P(
    EveryPlaceATypeIsWritten, UnitScopedNames,
    ::testing::Values(
        UnitNamePlace{"UnitTypedef",
                      "typedef type($unit::w) tw;\ntw v;\n"
                      "module t;\nendmodule\n"},
        UnitNamePlace{"UnitDeclaration",
                      "var type($unit::w) v;\nmodule t;\nendmodule\n"},
        UnitNamePlace{"UnitParameterType",
                      "localparam type($unit::w) p = 0;\n"
                      "module t;\nendmodule\n"},
        UnitNamePlace{"UnitTypeParameter",
                      "localparam type tp = type($unit::w);\n"
                      "module t;\nendmodule\n"},
        UnitNamePlace{"UnitFunctionReturn",
                      "function type($unit::w) f();\n  return 0;\n"
                      "endfunction\nmodule t;\nendmodule\n"},
        UnitNamePlace{"UnitTaskArgument",
                      "task tk(input var type($unit::w) a);\nendtask\n"
                      "module t;\nendmodule\n"},
        UnitNamePlace{"UnitTaskLocal",
                      "task tk;\n  var type($unit::w) v;\nendtask\n"
                      "module t;\nendmodule\n"},
        UnitNamePlace{"UnitFunctionTypedef",
                      "function void f();\n  typedef type($unit::w) tw;\n"
                      "  tw v;\nendfunction\nmodule t;\nendmodule\n"},
        UnitNamePlace{"ModuleTypedef",
                      "module t;\n  typedef type($unit::w) tw;\n  tw v;\n"
                      "endmodule\n"},
        UnitNamePlace{"ModuleDeclaration",
                      "module t;\n  var type($unit::w) v;\nendmodule\n"},
        UnitNamePlace{"ModuleParameterType",
                      "module t;\n  localparam type($unit::w) p = 0;\n"
                      "endmodule\n"},
        UnitNamePlace{"ModuleTypeParameter",
                      "module t;\n  localparam type tp = type($unit::w);\n"
                      "endmodule\n"},
        UnitNamePlace{"ModuleFunctionReturn",
                      "module t;\n  function type($unit::w) f();\n"
                      "    return 0;\n  endfunction\nendmodule\n"},
        UnitNamePlace{"ModuleTaskArgument",
                      "module t;\n  task tk(input var type($unit::w) a);\n"
                      "  endtask\nendmodule\n"},
        UnitNamePlace{"ModuleTaskLocal",
                      "module t;\n  task tk;\n    var type($unit::w) v;\n"
                      "  endtask\nendmodule\n"},
        UnitNamePlace{"ModuleFunctionTypedef",
                      "module t;\n  function void f();\n"
                      "    typedef type($unit::w) tw;\n    tw v;\n"
                      "  endfunction\nendmodule\n"},
        UnitNamePlace{"ModuleBlockLocal",
                      "module t;\n  initial begin\n"
                      "    var type($unit::w) v;\n  end\nendmodule\n"},
        UnitNamePlace{"ModuleBlockTypedef",
                      "module t;\n  initial begin\n"
                      "    typedef type($unit::w) tw;\n    tw v;\n"
                      "  end\nendmodule\n"},
        UnitNamePlace{"InterfaceTypedef",
                      "interface w0;\n  typedef type($unit::w) tw;\n"
                      "  tw v;\nendinterface\n"
                      "module t;\n  w0 u();\nendmodule\n"},
        UnitNamePlace{"InterfaceDeclaration",
                      "interface w0;\n  var type($unit::w) v;\n"
                      "endinterface\nmodule t;\n  w0 u();\nendmodule\n"},
        UnitNamePlace{"ProgramTypedef",
                      "program w0;\n  typedef type($unit::w) tw;\n"
                      "  tw v;\nendprogram\n"
                      "module t;\n  w0 u();\nendmodule\n"},
        UnitNamePlace{"ProgramDeclaration",
                      "program w0;\n  var type($unit::w) v;\n"
                      "endprogram\nmodule t;\n  w0 u();\nendmodule\n"},
        UnitNamePlace{"CheckerTypedef",
                      "checker w0;\n  typedef type($unit::w) tw;\n"
                      "  tw v;\nendchecker\n"
                      "module t;\n  w0 u();\nendmodule\n"},
        UnitNamePlace{"CheckerDeclaration",
                      "checker w0;\n  var type($unit::w) v;\n"
                      "endchecker\nmodule t;\n  w0 u();\nendmodule\n"}),
    PlaceName);

INSTANTIATE_TEST_SUITE_P(
    EveryNestedScopeAndHeader, UnitScopedNames,
    ::testing::Values(
        UnitNamePlace{"GenerateInitializer",
                      "module t;\n  if (1) begin : g\n    int y = $unit::w;\n  "
                      "end\nendmodule\n"},
        UnitNamePlace{"GenerateAssignment",
                      "module t;\n  if (1) begin : g\n    wire [31:0] y;\n    "
                      "assign y = $unit::w;\n  end\nendmodule\n"},
        UnitNamePlace{"GenerateProcedure",
                      "module t;\n  if (1) begin : g\n    int y;\n    initial "
                      "y = $unit::w;\n  end\nendmodule\n"},
        UnitNamePlace{"GenerateTypedef",
                      "module t;\n  if (1) begin : g\n    typedef "
                      "type($unit::w) tw;\n    tw y;\n  end\nendmodule\n"},
        UnitNamePlace{"GenerateElse",
                      "module t;\n  if (0) begin : g\n  end else begin : h\n   "
                      " int y = $unit::w;\n  end\nendmodule\n"},
        UnitNamePlace{"NestedGenerate",
                      "module t;\n  if (1) begin : g\n    if (1) begin : h\n   "
                      "   int y = $unit::w;\n    end\n  end\nendmodule\n"},
        UnitNamePlace{"GenerateRegion",
                      "module t;\n  generate\n    int y = $unit::w;\n  "
                      "endgenerate\nendmodule\n"},
        UnitNamePlace{
            "GenerateCondition",
            "module t;\n  if ($unit::w) begin : g\n  end\nendmodule\n",
            "localparam int w = 1;\n"},
        UnitNamePlace{"CaseGenerateBody",
                      "module t;\n  case (1)\n    1: begin : g\n      int y = "
                      "$unit::w;\n    end\n  endcase\nendmodule\n"},
        UnitNamePlace{"CaseGeneratePattern",
                      "module t;\n  case (1)\n    $unit::w: begin : g\n    "
                      "end\n  endcase\nendmodule\n",
                      "localparam int w = 1;\n"},
        UnitNamePlace{"LoopGenerateBody",
                      "module t;\n  for (genvar i = 0; i < 1; i++) begin : g\n "
                      "   int y = $unit::w;\n  end\nendmodule\n"},
        UnitNamePlace{"LoopGenerateInit",
                      "module t;\n  for (genvar i = $unit::w; i < 2; i++) "
                      "begin : g\n  end\nendmodule\n",
                      "localparam int w = 1;\n"},
        UnitNamePlace{"LoopGenerateBound",
                      "module t;\n  for (genvar i = 0; i < $unit::w; i++) "
                      "begin : g\n  end\nendmodule\n",
                      "localparam int w = 1;\n"},
        UnitNamePlace{"LoopGenerateStep",
                      "module t;\n  for (genvar i = 0; i < 2; i += $unit::w) "
                      "begin : g\n  end\nendmodule\n",
                      "localparam int w = 1;\n"},
        UnitNamePlace{
            "UnitClassProperty",
            "class c;\n  int y = $unit::w;\nendclass\nmodule t;\nendmodule\n"},
        UnitNamePlace{"UnitClassPropertyType",
                      "class c;\n  var type($unit::w) y;\nendclass\nmodule "
                      "t;\nendmodule\n"},
        UnitNamePlace{"UnitClassTypedef",
                      "class c;\n  typedef type($unit::w) "
                      "tw;\nendclass\nmodule t;\nendmodule\n"},
        UnitNamePlace{"UnitClassMethod",
                      "class c;\n  function int f();\n    return $unit::w;\n  "
                      "endfunction\nendclass\nmodule t;\nendmodule\n"},
        UnitNamePlace{
            "UnitClassParameter",
            "class c #(int P = $unit::w);\nendclass\nmodule t;\nendmodule\n",
            "localparam int w = 1;\n"},
        UnitNamePlace{
            "UnitClassExtendsArgument",
            "class b;\n  function new(int a);\n  endfunction\nendclass\nclass "
            "c extends b($unit::w);\nendclass\nmodule t;\nendmodule\n"},
        UnitNamePlace{"NestedClass",
                      "class c;\n  class d;\n    int y = $unit::w;\n  "
                      "endclass\nendclass\nmodule t;\nendmodule\n"},
        UnitNamePlace{"ModuleClassProperty",
                      "module t;\n  class c;\n    int y = $unit::w;\n  "
                      "endclass\nendmodule\n"},
        UnitNamePlace{
            "ModuleClassMethod",
            "module t;\n  class c;\n    function int f();\n      return "
            "$unit::w;\n    endfunction\n  endclass\nendmodule\n"},
        UnitNamePlace{"ModuleParameterPort",
                      "module t #(parameter int P = $unit::w);\nendmodule\n",
                      "localparam int w = 1;\n"},
        UnitNamePlace{
            "ModuleParameterPortType",
            "module t #(parameter type($unit::w) p = 0);\nendmodule\n"},
        UnitNamePlace{
            "ModuleTypeParameterPort",
            "module t #(parameter type T = type($unit::w));\nendmodule\n"},
        UnitNamePlace{"ModulePortType",
                      "module t(input var type($unit::w) p);\nendmodule\n"},
        UnitNamePlace{"ModulePortDefault",
                      "module t(input var int p = $unit::w);\nendmodule\n",
                      "localparam int w = 1;\n"},
        UnitNamePlace{
            "InterfaceParameterPort",
            "interface w0 #(parameter int P = $unit::w);\nendinterface\nmodule "
            "t;\n  w0 u();\nendmodule\n",
            "localparam int w = 1;\n"},
        UnitNamePlace{
            "ProgramParameterPort",
            "program w0 #(parameter int P = $unit::w);\nendprogram\nmodule "
            "t;\n  w0 u();\nendmodule\n",
            "localparam int w = 1;\n"},
        UnitNamePlace{"UnitTaskArgumentDefault",
                      "task tk(input int a = $unit::w);\nendtask\nmodule "
                      "t;\nendmodule\n"},
        UnitNamePlace{"ModuleFunctionArgumentDefault",
                      "module t;\n  function int f(int a = $unit::w);\n    "
                      "return a;\n  endfunction\nendmodule\n"}),
    PlaceName);

INSTANTIATE_TEST_SUITE_P(
    PastALocalOfTheSameName, UnitScopedNames,
    ::testing::Values(
        UnitNamePlace{"UnitTask",
                      "task tk;\n  int w;\n  var type($unit::w) "
                      "v;\nendtask\nmodule t;\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{"UnitFunction",
                      "function void f();\n  int w;\n  var type($unit::w) "
                      "v;\nendfunction\nmodule t;\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{"ModuleTask",
                      "module t;\n  task tk;\n    int w;\n    var "
                      "type($unit::w) v;\n  endtask\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{"ModuleFunction",
                      "module t;\n  function void f();\n    int w;\n    var "
                      "type($unit::w) v;\n  endfunction\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{"InitialBlock",
                      "module t;\n  initial begin\n    int w;\n    var "
                      "type($unit::w) v;\n  end\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{"NestedBlock",
                      "module t;\n  initial begin\n    int w;\n    begin\n     "
                      " var type($unit::w) v;\n    end\n  end\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{
            "GenerateBlock",
            "module t;\n  if (1) begin : g\n    initial begin\n      int w;\n  "
            "    var type($unit::w) v;\n    end\n  end\nendmodule\n",
            "byte w;\n"},
        UnitNamePlace{"ClassMethodLocal",
                      "class c;\n  function void f();\n    int w;\n    var "
                      "type($unit::w) v;\n  endfunction\nendclass\nmodule "
                      "t;\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{
            "ClassProperty",
            "class c;\n  int w;\n  function void f();\n    var type($unit::w) "
            "v;\n  endfunction\nendclass\nmodule t;\nendmodule\n",
            "byte w;\n"},
        UnitNamePlace{
            "ModuleVariable",
            "module t;\n  int w;\n  var type($unit::w) v;\nendmodule\n",
            "byte w;\n"},
        UnitNamePlace{
            "InterfaceTask",
            "interface w0;\n  task tk;\n    int w;\n    var type($unit::w) "
            "v;\n  endtask\nendinterface\nmodule t;\n  w0 u();\nendmodule\n",
            "byte w;\n"},
        UnitNamePlace{
            "ProgramInitialBlock",
            "program w0;\n  initial begin\n    int w;\n    var type($unit::w) "
            "v;\n  end\nendprogram\nmodule t;\n  w0 u();\nendmodule\n",
            "byte w;\n"},
        UnitNamePlace{
            "CheckerFunction",
            "checker w0;\n  function automatic int f();\n    int w;\n    var "
            "type($unit::w) v;\n    return 0;\n  "
            "endfunction\nendchecker\nmodule t;\n  w0 u();\nendmodule\n",
            "byte w;\n"},
        UnitNamePlace{"ProceduralTypedef",
                      "function void f();\n  int w;\n  typedef type($unit::w) "
                      "tw;\n  tw v;\nendfunction\nmodule t;\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{"EarlierArgument",
                      "function void f(int w);\n  var type($unit::w) "
                      "v;\nendfunction\nmodule t;\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{"ArgumentType",
                      "function void f(input int w, input var type($unit::w) "
                      "v);\nendfunction\nmodule t;\nendmodule\n",
                      "byte w;\n"},
        UnitNamePlace{"ForLoopVariable",
                      "module t;\n  initial for (int w = 0; w < 1; w++) "
                      "begin\n    var type($unit::w) v;\n  end\nendmodule\n",
                      "byte w;\n"}),
    PlaceName);

TEST(UnitScopedTypeOperandPair, NamingEachOthersLaterVariablesIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "typedef type($unit::w) tv;\n"
      "tv v;\n"
      "typedef type($unit::v) tw;\n"
      "tw w;\n"
      "module t;\nendmodule\n",
      f);
  EXPECT_TRUE(PrecedesItsDeclaration(f, "w", 1));
  EXPECT_FALSE(PrecedesItsDeclaration(f, "v", 3));
}

TEST(UnitScopedTypeOperandPair, NamingEarlierVariablesIsAccepted) {
  EXPECT_TRUE(
      ElabOk("int w;\n"
             "typedef type($unit::w) tv;\n"
             "tv v;\n"
             "typedef type($unit::v) tw;\n"
             "tw x;\n"
             "module t;\nendmodule\n"));
}

TEST(UnitScopedTypeOperand, AnEarlierUnitVariableGivesItsType) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "byte w;\nmodule t;\n  var type($unit::w) v;\nendmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const RtlirVariable* v = FindVar(design, "t", "v");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->width, 8u);
}

}  // namespace
