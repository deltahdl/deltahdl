#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

int64_t ResolvedParam(RtlirDesign* design, std::string_view name) {
  if (!design || design->top_modules.empty()) return -1;
  for (const auto& p : design->top_modules[0]->params) {
    if (p.name == name) return p.is_resolved ? p.resolved_value : -1;
  }
  return -1;
}

TEST(ConstantFunctionElaboration, PackageFunctionThroughPackageScopeFolds) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package pk;\n"
      "  function automatic int twice(int a); return a * 2; endfunction\n"
      "endpackage\n"
      "module m;\n"
      "  localparam int P = pk::twice(6);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ResolvedParam(design, "P"), 12);
}

TEST(ConstantFunctionElaboration, ImportedPackageFunctionWithDefaultFolds) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package pk;\n"
      "  function automatic int twice(int a, int b = 2); return a * b;\n"
      "  endfunction\n"
      "endpackage\n"
      "module m;\n"
      "  import pk::*;\n"
      "  localparam int P = twice(6);\n"
      "  localparam int Q = pk::twice(7, 1);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ResolvedParam(design, "P"), 12);
  EXPECT_EQ(ResolvedParam(design, "Q"), 7);
}

TEST(ConstantFunctionElaboration, ExplicitImportBringsInTheNamedFunctionAlone) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package pk;\n"
      "  function automatic int twice(int a); return a * 2; endfunction\n"
      "  function automatic int thrice(int a); return a * 3; endfunction\n"
      "endpackage\n"
      "module m;\n"
      "  import pk::twice;\n"
      "  localparam int P = twice(5);\n"
      "  localparam int Q = thrice(5);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ResolvedParam(design, "P"), 10);
  EXPECT_EQ(ResolvedParam(design, "Q"), -1);
}

TEST(ConstantFunctionElaboration, ForLoopDeclaredVariableIsLocal) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f();\n"
      "    int s = 0;\n"
      "    for (int j = 0; j < 4; j++) s = s + j;\n"
      "    return s;\n"
      "  endfunction\n"
      "  localparam int P = f();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "P"), 6);
}

TEST(ConstantFunctionElaboration, BuiltinMethodOnParameterAllowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  localparam string S = \"abc\";\n"
      "  function automatic int f(); return S.len(); endfunction\n"
      "  localparam int P = f();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "P"), 3);
}

TEST(ConstantFunctionElaboration, CaseStatementFolds) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f(int s);\n"
      "    case (s) 0: return 8; 1, 2: return 6; default: return 4; endcase\n"
      "  endfunction\n"
      "  localparam int W = f(0);\n"
      "  localparam int X = f(2);\n"
      "  localparam int Y = f(5);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "W"), 8);
  EXPECT_EQ(ResolvedParam(design, "X"), 6);
  EXPECT_EQ(ResolvedParam(design, "Y"), 4);
}

TEST(ConstantFunctionElaboration, CasezStatementFolds) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f(logic [3:0] s);\n"
      "    casez (s) 4'b1???: return 8; 4'b01??: return 6; default: return 4;\n"
      "    endcase\n"
      "  endfunction\n"
      "  localparam int W = f(4'b1010);\n"
      "  localparam int X = f(4'b0110);\n"
      "  localparam int Y = f(4'b0010);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "W"), 8);
  EXPECT_EQ(ResolvedParam(design, "X"), 6);
  EXPECT_EQ(ResolvedParam(design, "Y"), 4);
}

TEST(ConstantFunctionElaboration, CaseInsideStatementFolds) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f(int s);\n"
      "    case (s) inside [0:3]: return 8; 7, [10:12]: return 6;\n"
      "      default: return 4;\n"
      "    endcase\n"
      "  endfunction\n"
      "  localparam int W = f(2);\n"
      "  localparam int X = f(11);\n"
      "  localparam int Y = f(5);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "W"), 8);
  EXPECT_EQ(ResolvedParam(design, "X"), 6);
  EXPECT_EQ(ResolvedParam(design, "Y"), 4);
}

TEST(ConstantFunctionElaboration, RealLocalsAndResultKeepTheirValues) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic real f();\n"
      "    real x;\n"
      "    x++;\n"
      "    x++;\n"
      "    x++;\n"
      "    x--;\n"
      "    return x / 4;\n"
      "  endfunction\n"
      "  function automatic real g();\n"
      "    real y = 0.5;\n"
      "    y = y + 0.25;\n"
      "    return y;\n"
      "  endfunction\n"
      "  localparam int P = f() * 4;\n"
      "  localparam int Q = g() * 8;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "P"), 2);
  EXPECT_EQ(ResolvedParam(design, "Q"), 6);
}

TEST(ConstantFunctionElaboration, CaseItemXAndZBitsFold) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int fx(logic [3:0] s);\n"
      "    casex (s) 4'b1x0?: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  function automatic int fc(logic [3:0] s);\n"
      "    case (s) 4'b00x0: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  function automatic int fz(logic [3:0] s);\n"
      "    casez (s) 4'bz1: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  function automatic int fd(logic [3:0] s);\n"
      "    casez (s) 4'dz: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  localparam int A = fx(4'b1101);\n"
      "  localparam int B = fx(4'b0101);\n"
      "  localparam int C = fc(4'b0000);\n"
      "  localparam int D = fz(4'b0101);\n"
      "  localparam int E = fz(4'b0100);\n"
      "  localparam int G = fd(4'b0110);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "A"), 8);
  EXPECT_EQ(ResolvedParam(design, "B"), 4);
  EXPECT_EQ(ResolvedParam(design, "C"), 4);
  EXPECT_EQ(ResolvedParam(design, "D"), 8);
  EXPECT_EQ(ResolvedParam(design, "E"), 4);
  EXPECT_EQ(ResolvedParam(design, "G"), 8);
}

TEST(ConstantFunctionElaboration, UnsignedCaseInsideRangeFolds) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f(logic [3:0] s);\n"
      "    case (s) inside [4'd2:4'd5]: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  localparam int W = f(4'd3);\n"
      "  localparam int X = f(4'd9);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "W"), 8);
  EXPECT_EQ(ResolvedParam(design, "X"), 4);
}

TEST(ConstantFunctionElaboration, RealFormalKeepsItsValue) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic real h(real a); return a * 2; endfunction\n"
      "  localparam int R = h(1.25) * 4;\n"
      "  localparam int S = h(1.25);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "R"), 10);
  EXPECT_EQ(ResolvedParam(design, "S"), 3);
}

TEST(ConstantFunctionElaboration, CaseItemDigitsOfEveryBaseFold) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int fh(logic [7:0] s);\n"
      "    casez (s) 8'hA_Z: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  function automatic int fo(logic [7:0] s);\n"
      "    casex (s) 8'o2X1: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  function automatic int fl(logic [3:0] s);\n"
      "    casex (s) 4'bx0: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  function automatic int fd(logic [3:0] s);\n"
      "    casex (s) 4'dx: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  function automatic int fw(longint s);\n"
      "    casez (s)\n"
      "      128'h0000_0000_0000_0000_0000_0000_0000_00?1: return 8;\n"
      "      default: return 4;\n"
      "    endcase\n"
      "  endfunction\n"
      "  localparam int H1 = fh(8'hA7);\n"
      "  localparam int H2 = fh(8'hB7);\n"
      "  localparam int O1 = fo(8'hA9);\n"
      "  localparam int O2 = fo(8'hC1);\n"
      "  localparam int L1 = fl(4'b1110);\n"
      "  localparam int L2 = fl(4'b1111);\n"
      "  localparam int D1 = fd(4'b0110);\n"
      "  localparam int W1 = fw(64'h31);\n"
      "  localparam int W2 = fw(64'h30);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "H1"), 8);
  EXPECT_EQ(ResolvedParam(design, "H2"), 4);
  EXPECT_EQ(ResolvedParam(design, "O1"), 8);
  EXPECT_EQ(ResolvedParam(design, "O2"), 4);
  EXPECT_EQ(ResolvedParam(design, "L1"), 8);
  EXPECT_EQ(ResolvedParam(design, "L2"), 4);
  EXPECT_EQ(ResolvedParam(design, "D1"), 8);
  EXPECT_EQ(ResolvedParam(design, "W1"), 8);
  EXPECT_EQ(ResolvedParam(design, "W2"), 4);
}

TEST(ConstantFunctionElaboration, CaseWithAnUnfoldedOperandDoesNotFold) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int bad();\n"
      "    forever break;\n"
      "    return 1;\n"
      "  endfunction\n"
      "  function automatic int fs(int s);\n"
      "    case (bad()) 1: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  function automatic int fi(int s);\n"
      "    case (s) bad(): return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  function automatic int fr(int s);\n"
      "    case (s) inside [0:bad()]: return 8; default: return 4; endcase\n"
      "  endfunction\n"
      "  localparam int S = fs(1);\n"
      "  localparam int I = fi(1);\n"
      "  localparam int R = fr(1);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ResolvedParam(design, "S"), -1);
  EXPECT_EQ(ResolvedParam(design, "I"), -1);
  EXPECT_EQ(ResolvedParam(design, "R"), -1);
}

TEST(ConstantFunctionElaboration, ShortrealAndRealtimeKeepTheirValues) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic realtime g(shortreal a);\n"
      "    realtime t = a;\n"
      "    return t * 3;\n"
      "  endfunction\n"
      "  localparam int Q = g(0.5) * 4;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "Q"), 6);
}

TEST(ConstantFunctionElaboration, RealComparisonsFold) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int g();\n"
      "    real x = 1.5;\n"
      "    int n = 0;\n"
      "    if (x < 2.0) n = n + 1;\n"
      "    if (x <= 1.5) n = n + 2;\n"
      "    if (x > 1.0) n = n + 4;\n"
      "    if (x >= 2.0) n = n + 8;\n"
      "    if (x == 1.5) n = n + 16;\n"
      "    if (x != 1.5) n = n + 32;\n"
      "    if (x > 1.0 && x < 1.2) n = n + 64;\n"
      "    if (x < 1.0 || x > 1.2) n = n + 128;\n"
      "    if (!(x == 0.0)) n = n + 256;\n"
      "    while (x < 3.0) x = x + 0.5;\n"
      "    n = n + ((x == 3.0) ? 512 : 0);\n"
      "    return n;\n"
      "  endfunction\n"
      "  localparam int P = g();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "P"), 919);
}

TEST(ConstantFunctionElaboration, RealForLoopVariableKeepsItsValue) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f1();\n"
      "    int n = 0;\n"
      "    for (real r = 0.5; r != 2.0; r = r + 0.5) n++;\n"
      "    return n;\n"
      "  endfunction\n"
      "  function automatic real f2();\n"
      "    real r = 9.5;\n"
      "    int n = 0;\n"
      "    for (real r = 0.5; r < 1.0; r = r + 0.25) n++;\n"
      "    return r + n;\n"
      "  endfunction\n"
      "  function automatic real f3();\n"
      "    real k = 1.5;\n"
      "    int n = 0;\n"
      "    for (int k = 0; k < 2; k++) n++;\n"
      "    return k + n;\n"
      "  endfunction\n"
      "  localparam int P1 = f1();\n"
      "  localparam int P2 = f2() * 2;\n"
      "  localparam int P3 = f3() * 2;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "P1"), 3);
  EXPECT_EQ(ResolvedParam(design, "P2"), 23);
  EXPECT_EQ(ResolvedParam(design, "P3"), 7);
}

TEST(ConstantFunctionElaboration, SeverityTaskInBodyReportsWhileFolding) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f(int n);\n"
      "    if (n > 3) $error(\"n is %0d, above 3\", n);\n"
      "    return n;\n"
      "  endfunction\n"
      "  localparam int P = f(5);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "n is 5, above 3", 3, "20.10.1"));
}

TEST(ConstantFunctionElaboration, SeverityTaskNotReachedReportsNothing) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f(int n);\n"
      "    if (n > 3) $warning(\"n is %0d\", n);\n"
      "    return n;\n"
      "  endfunction\n"
      "  localparam int P = f(2);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
  EXPECT_EQ(ResolvedParam(design, "P"), 2);
}

TEST(ConstantFunctionElaboration, ConstantCallInALocalParameterError) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int g(int n); return n * 2; endfunction\n"
      "  function automatic int f(int n);\n"
      "    localparam int L = g(2);\n"
      "    return n + L;\n"
      "  endfunction\n"
      "  function automatic int h(int n);\n"
      "    localparam int L = 4;\n"
      "    return n + L;\n"
      "  endfunction\n"
      "  localparam int P = f(1);\n"
      "  localparam int Q = h(1);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "constant function 'f' calls a function in a local "
                            "parameter's initializer",
                            11, "13.4.3"));
  EXPECT_EQ(ResolvedParam(design, "Q"), 5);
}

TEST(ConstantFunctionElaboration, EverySeverityTaskReportsWhileFolding) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f(int n);\n"
      "    if (n == 1) $fatal(1, \"fatal %0d\", n);\n"
      "    if (n == 2) $warning(\"warning %0d\", n);\n"
      "    if (n == 3) $info(\"info %0d\", n);\n"
      "    if (n == 4) $display(\"ignored %0d\", n);\n"
      "    if (n == 5) $error(\"error %0d\", n);\n"
      "    return n;\n"
      "  endfunction\n"
      "  localparam int A = f(1);\n"
      "  localparam int B = f(2);\n"
      "  localparam int C = f(3);\n"
      "  localparam int D = f(4);\n"
      "  localparam int E = f(5);\n"
      "  localparam int G = f(5);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "elaboration FATAL in scope 'm.f': fatal 1", 3,
                            "20.10.1"));
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "elaboration WARNING in scope 'm.f': warning 2",
                              4, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "elaboration INFO in scope 'm.f': info 3", 5,
                              "20.10.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "elaboration ERROR in scope 'm.f': error 5", 7,
                            "20.10.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  EXPECT_EQ(FindDiag(f, "ignored"), nullptr);
  EXPECT_EQ(ResolvedParam(design, "D"), 4);
}

TEST(ConstantFunctionElaboration, ASeverityMessageIsWrittenAsDisplayWritesIt) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  function automatic int f(int n);\n"
      "    $info(\"\"\"\"n\"=%0d\"\"\", n, , \"end\");\n"
      "    return n;\n"
      "  endfunction\n"
      "  function automatic int g(int n);\n"
      "    $info(\"\"\"\"n\"=%0d\"\"\", n, , \"end\");\n"
      "    $info(\"%0d %0d\", n);\n"
      "    return n;\n"
      "  endfunction\n"
      "  localparam int A = f(1);\n"
      "  localparam int B = g(1);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "elaboration INFO in scope 'm.f': \"n\"=1 end", 3,
                              "20.10.1"));
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "elaboration INFO in scope 'm.g': \"n\"=1 end", 7,
                              "20.10.1"));
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "$info: a string literal has more format "
                              "specifications than arguments after it",
                              8, "21.2.1"));
}

TEST(ConstantFunctionElaboration, ARealLocalHoldsAValueNoIntegerCan) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int f();\n"
      "    real x = 1.0e308;\n"
      "    x = x * 10.0;\n"
      "    if (x > 1.0e300) return 7;\n"
      "    return 3;\n"
      "  endfunction\n"
      "  localparam int P = f();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "P"), 7);
}

TEST(ConstantFunctionElaboration, AModuleVariableIsReportedWhereverItIsRead) {
  const char* const kFunctions[] = {
      "int f(); int x = v; return x;",
      "int f(); real x; x = v; return 1;",
      "int f(); real x = 1.5; if (x > v) return 1; return 0;",
      "int f(); if (v) return 1; return 0;",
      "int f(); for (int i = v; i < 3; i++) ; return 1;",
      "int f(); for (int i = 0; i < v; i++) ; return 1;",
      "int f(); for (int i = 0; i < 3; i = i + v) ; return 1;",
      "int f(); while (v) ; return 1;",
      "int f(); int n = 0; do n++; while (v); return n;",
      "int f(); int n = 0; repeat (v) n++; return n;",
      "real f(); return v;",
  };
  for (const char* function : kFunctions) {
    ElabFixture f;
    auto* design = ElaborateSrc(std::string("module m;\n"
                                            "  int v;\n"
                                            "  function automatic ") +
                                    function +
                                    " endfunction\n"
                                    "  localparam int P = f();\n"
                                    "endmodule\n",
                                f);
    ASSERT_NE(design, nullptr) << function;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "constant function 'f' references identifier 'v' "
                              "that is not a parameter, function name, or "
                              "local declaration",
                              4, "13.4.3"))
        << function;
    EXPECT_EQ(ResolvedParam(design, "P"), -1) << function;
  }
}

TEST(ConstantFunctionElaboration, AVariableGivenToARealFormalIsReported) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int v;\n"
      "  function automatic int h(real r); return 1; endfunction\n"
      "  localparam int P = h(v);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "constant function call 'h' has a non-constant argument", 4, "13.4.3"));
  EXPECT_EQ(ResolvedParam(design, "P"), -1);
}

TEST(ConstantFunctionElaboration, AMethodOfAStringParameterBesideANewArray) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  localparam string S = \"abc\";\n"
      "  function automatic int g(int n);\n"
      "    int d[];\n"
      "    if (n > 9) d = new[n];\n"
      "    return S.getc(1);\n"
      "  endfunction\n"
      "  localparam int P = g(4);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "P"), 98);
}

TEST(ConstantFunctionElaboration, AStructureParametersMemberIsRead) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct { int a; int b; } s_t;\n"
      "  localparam s_t K = '{a: 4, b: 7};\n"
      "  function automatic int f(int n); return K.b * n; endfunction\n"
      "  localparam int P = f(3);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "P"), 21);
}

TEST(ConstantFunctionElaboration, APartOfALocalIsReadAndAModuleArrayIsNot) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct { int a; int b; } s_t;\n"
      "  string mv[2];\n"
      "  int mi;\n"
      "  function automatic int f(int n);\n"
      "    s_t s;\n"
      "    s_t t[2];\n"
      "    string w[2];\n"
      "    if (n > 9) return s.b + t[1].a + w[n - 10].len();\n"
      "    return n;\n"
      "  endfunction\n"
      "  function automatic int g(); return mv[0].len(); endfunction\n"
      "  function automatic int h();\n"
      "    string w[2];\n"
      "    return w[mi].len();\n"
      "  endfunction\n"
      "  localparam int P = f(5);\n"
      "  localparam int Q = g();\n"
      "  localparam int R = h();\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 17));
  EXPECT_EQ(ResolvedParam(design, "P"), 5);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "constant function 'g' references identifier 'mv' "
                            "that is not a parameter, function name, or local "
                            "declaration",
                            18, "13.4.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "constant function 'h' references identifier 'mi' "
                            "that is not a parameter, function name, or local "
                            "declaration",
                            19, "13.4.3"));
}

TEST(ConstantFunctionElaboration, ACallInsideABlocksLocalParameterError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  function automatic int g(int n); return n; endfunction\n"
      "  function automatic int f(int n);\n"
      "    begin\n"
      "      localparam int L = g(1) + 1;\n"
      "      n = n + L;\n"
      "    end\n"
      "    return n;\n"
      "  endfunction\n"
      "  localparam int P = f(1);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "constant function 'f' calls a function in a local "
                            "parameter's initializer",
                            10, "13.4.3"));
}

TEST(ConstantFunctionElaboration, ACallIntoAnElementOfAnInstanceArrayError) {
  ElabFixture f;
  ElaborateSrc(
      "module other;\n"
      "  function automatic int of(int n); return n * 3; endfunction\n"
      "endmodule\n"
      "module m;\n"
      "  localparam int N = 1;\n"
      "  other oa [2] ();\n"
      "  localparam int C = oa[N].of(2);\n"
      "  localparam int D = oa[N - 1].of(2);\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "call of 'oa[N].of' is not a constant function "
                            "call, since its function is declared in another "
                            "design element",
                            7, "13.4.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "call of 'oa[...].of' is not a constant function "
                            "call, since its function is declared in another "
                            "design element",
                            8, "13.4.3"));
}

TEST(ConstantFunctionElaboration, AStepOfAHierarchicalReferenceIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module u;\n"
      "  int n;\n"
      "endmodule\n"
      "module t;\n"
      "  u i();\n"
      "  function automatic int f();\n"
      "    i.n++;\n"
      "    return 1;\n"
      "  endfunction\n"
      "  localparam int P = f();\n"
      "endmodule\n",
      f, "t");
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "constant function 'f' uses a hierarchical reference, "
                    "which constant functions are barred from",
                    10, "13.4.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
}

}  // namespace
