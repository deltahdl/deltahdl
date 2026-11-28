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

constexpr std::string_view kOperand = "type($unit::w)";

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

struct TypeOperandPlace {
  std::string_view name;
  std::string_view body;
};

class UnitScopedTypeOperands
    : public ::testing::TestWithParam<TypeOperandPlace> {};

TEST_P(UnitScopedTypeOperands, AboveTheUnitsDeclarationAreReported) {
  const std::string kSource = std::string(GetParam().body) + "int w;\n";
  SCOPED_TRACE(kSource);
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_TRUE(PrecedesItsDeclaration(f, "w", LineOfOperand(kSource)));
}

TEST_P(UnitScopedTypeOperands, BelowTheUnitsDeclarationAreAccepted) {
  const std::string kSource = "int w;\n" + std::string(GetParam().body);
  SCOPED_TRACE(kSource);
  EXPECT_TRUE(ElabOk(kSource));
}

INSTANTIATE_TEST_SUITE_P(
    EveryPlaceATypeIsWritten, UnitScopedTypeOperands,
    ::testing::Values(
        TypeOperandPlace{"UnitTypedef",
                         "typedef type($unit::w) tw;\ntw v;\n"
                         "module t;\nendmodule\n"},
        TypeOperandPlace{"UnitDeclaration",
                         "var type($unit::w) v;\nmodule t;\nendmodule\n"},
        TypeOperandPlace{"UnitParameterType",
                         "localparam type($unit::w) p = 0;\n"
                         "module t;\nendmodule\n"},
        TypeOperandPlace{"UnitTypeParameter",
                         "localparam type tp = type($unit::w);\n"
                         "module t;\nendmodule\n"},
        TypeOperandPlace{"UnitFunctionReturn",
                         "function type($unit::w) f();\n  return 0;\n"
                         "endfunction\nmodule t;\nendmodule\n"},
        TypeOperandPlace{"UnitTaskArgument",
                         "task tk(input var type($unit::w) a);\nendtask\n"
                         "module t;\nendmodule\n"},
        TypeOperandPlace{"UnitTaskLocal",
                         "task tk;\n  var type($unit::w) v;\nendtask\n"
                         "module t;\nendmodule\n"},
        TypeOperandPlace{"UnitFunctionTypedef",
                         "function void f();\n  typedef type($unit::w) tw;\n"
                         "  tw v;\nendfunction\nmodule t;\nendmodule\n"},
        TypeOperandPlace{"ModuleTypedef",
                         "module t;\n  typedef type($unit::w) tw;\n  tw v;\n"
                         "endmodule\n"},
        TypeOperandPlace{"ModuleDeclaration",
                         "module t;\n  var type($unit::w) v;\nendmodule\n"},
        TypeOperandPlace{"ModuleParameterType",
                         "module t;\n  localparam type($unit::w) p = 0;\n"
                         "endmodule\n"},
        TypeOperandPlace{"ModuleTypeParameter",
                         "module t;\n  localparam type tp = type($unit::w);\n"
                         "endmodule\n"},
        TypeOperandPlace{"ModuleFunctionReturn",
                         "module t;\n  function type($unit::w) f();\n"
                         "    return 0;\n  endfunction\nendmodule\n"},
        TypeOperandPlace{"ModuleTaskArgument",
                         "module t;\n  task tk(input var type($unit::w) a);\n"
                         "  endtask\nendmodule\n"},
        TypeOperandPlace{"ModuleTaskLocal",
                         "module t;\n  task tk;\n    var type($unit::w) v;\n"
                         "  endtask\nendmodule\n"},
        TypeOperandPlace{"ModuleFunctionTypedef",
                         "module t;\n  function void f();\n"
                         "    typedef type($unit::w) tw;\n    tw v;\n"
                         "  endfunction\nendmodule\n"},
        TypeOperandPlace{"ModuleBlockLocal",
                         "module t;\n  initial begin\n"
                         "    var type($unit::w) v;\n  end\nendmodule\n"},
        TypeOperandPlace{"ModuleBlockTypedef",
                         "module t;\n  initial begin\n"
                         "    typedef type($unit::w) tw;\n    tw v;\n"
                         "  end\nendmodule\n"},
        TypeOperandPlace{"InterfaceTypedef",
                         "interface w0;\n  typedef type($unit::w) tw;\n"
                         "  tw v;\nendinterface\n"
                         "module t;\n  w0 u();\nendmodule\n"},
        TypeOperandPlace{"InterfaceDeclaration",
                         "interface w0;\n  var type($unit::w) v;\n"
                         "endinterface\nmodule t;\n  w0 u();\nendmodule\n"},
        TypeOperandPlace{"ProgramTypedef",
                         "program w0;\n  typedef type($unit::w) tw;\n"
                         "  tw v;\nendprogram\n"
                         "module t;\n  w0 u();\nendmodule\n"},
        TypeOperandPlace{"ProgramDeclaration",
                         "program w0;\n  var type($unit::w) v;\n"
                         "endprogram\nmodule t;\n  w0 u();\nendmodule\n"},
        TypeOperandPlace{"CheckerTypedef",
                         "checker w0;\n  typedef type($unit::w) tw;\n"
                         "  tw v;\nendchecker\n"
                         "module t;\n  w0 u();\nendmodule\n"},
        TypeOperandPlace{"CheckerDeclaration",
                         "checker w0;\n  var type($unit::w) v;\n"
                         "endchecker\nmodule t;\n  w0 u();\nendmodule\n"}),
    [](const ::testing::TestParamInfo<TypeOperandPlace>& info) {
      return std::string(info.param.name);
    });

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
