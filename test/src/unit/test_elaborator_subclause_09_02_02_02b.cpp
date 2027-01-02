#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

void ExpectFunctionTargetDrivenTwice(const std::string& stmt) {
  ElabFixture f;
  std::string src =
      "module m;\n"
      "  logic a, y, z, ok;\n"
      "  logic [3:0] w;\n"
      "  int arr[4];\n"
      "  int q[$];\n"
      "  function automatic logic f();\n"
      "    y = a;\n"
      "    return a;\n"
      "  endfunction\n"
      "  always_comb\n"
      "    " +
      stmt +
      "\n"
      "  initial y = a;\n"
      "endmodule\n";
  ElaborateSrc(src, f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "variable 'y' driven by always_comb and another process",
                    LineHolding(src, "always_comb"), "9.2.2.2"));
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAnAssertionPassStmtIsADriver) {
  ExpectFunctionTargetDrivenTwice("assert (ok) z = f();");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAnAssertionFailStmtIsADriver) {
  ExpectFunctionTargetDrivenTwice("assert (ok) else z = f();");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromARandcaseItemIsADriver) {
  ExpectFunctionTargetDrivenTwice("randcase 1: z = f(); endcase");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromARandsequenceCodeBlockIsADriver) {
  ExpectFunctionTargetDrivenTwice(
      "begin\n"
      "      randsequence(main)\n"
      "        main : { z = f(); };\n"
      "      endsequence\n"
      "    end");
}

TEST(AlwaysCombMultiDriver,
     FunctionCalledFromARandsequenceWeightCodeBlockIsADriver) {
  ExpectFunctionTargetDrivenTwice(
      "begin\n"
      "      randsequence(main)\n"
      "        main : alt := 1 { z = f(); };\n"
      "        alt : { z = a; };\n"
      "      endsequence\n"
      "    end");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromABlockVarInitializerIsADriver) {
  ExpectFunctionTargetDrivenTwice(
      "begin\n"
      "      int r = f();\n"
      "      z = a;\n"
      "    end");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAnAssignmentTargetIsADriver) {
  ExpectFunctionTargetDrivenTwice("w[f()] = a;");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAnIntraAssignmentDelayIsADriver) {
  ExpectFunctionTargetDrivenTwice("z <= #(f()) a;");
}

TEST(AlwaysCombMultiDriver,
     FunctionCalledFromAnIntraAssignmentCycleDelayIsADriver) {
  ExpectFunctionTargetDrivenTwice("z <= ##(f()) a;");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAnEventExpressionIsADriver) {
  ExpectFunctionTargetDrivenTwice("z <= @(f()) a;");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAnEventIffConditionIsADriver) {
  ExpectFunctionTargetDrivenTwice("z <= @(posedge a iff f()) 1'b1;");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromARepeatEventCountIsADriver) {
  ExpectFunctionTargetDrivenTwice("z <= repeat (f()) @(posedge a) 1'b1;");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAnAssertedExpressionIsADriver) {
  ExpectFunctionTargetDrivenTwice("assert (f());");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromACaseItemPatternIsADriver) {
  ExpectFunctionTargetDrivenTwice(
      "case (a)\n"
      "      f(): z = 1'b1;\n"
      "      default: z = 1'b0;\n"
      "    endcase");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromARandcaseWeightIsADriver) {
  ExpectFunctionTargetDrivenTwice("randcase f(): z = a; endcase");
}

TEST(AlwaysCombMultiDriver,
     FunctionCalledFromABlockUnpackedDimensionIsADriver) {
  ExpectFunctionTargetDrivenTwice(
      "begin\n"
      "      int u[f()];\n"
      "      z = a;\n"
      "    end");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAPartSelectUpperBoundIsADriver) {
  ExpectFunctionTargetDrivenTwice("z = w[3:f()];");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAWithClauseIsADriver) {
  ExpectFunctionTargetDrivenTwice("z = q.sum() with (f());");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAReplicationCountIsADriver) {
  ExpectFunctionTargetDrivenTwice("z = {f(){1'b0}};");
}

TEST(AlwaysCombMultiDriver, FunctionCalledFromAnAssignmentPatternKeyIsADriver) {
  ExpectFunctionTargetDrivenTwice("arr = '{f(): 1};");
}

TEST(AlwaysCombLatchWarning, AssertionPassStatementAssignmentInfersLatch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, y;\n"
      "  always_comb assert (a) y = a;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "always_comb may infer latched behavior", 3,
                              "9.2.2.2"));
}

TEST(AlwaysCombLatchWarning, AssertionFailStatementAssignmentInfersLatch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, y;\n"
      "  always_comb assert (a) else y = a;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "always_comb may infer latched behavior", 3,
                              "9.2.2.2"));
}

TEST(AlwaysCombLatchWarning, AssertionBothActionArmsStillInferLatch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, y;\n"
      "  always_comb assert (a) y = a; else y = 1'b0;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "always_comb may infer latched behavior", 3,
                              "9.2.2.2"));
}

TEST(AlwaysCombLatchWarning, RandcaseItemAssignmentInfersLatch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, y;\n"
      "  always_comb randcase 1: y = a; endcase\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "always_comb may infer latched behavior", 3,
                              "9.2.2.2"));
}

TEST(AlwaysCombLatchWarning, RandsequenceCodeBlockAssignmentInfersLatch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, y;\n"
      "  always_comb\n"
      "    randsequence(main)\n"
      "      main : { y = a; };\n"
      "    endsequence\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "always_comb may infer latched behavior", 3,
                              "9.2.2.2"));
}

TEST(AlwaysCombLatchWarning, ForkJoinNoneArmAssignmentInfersLatch) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic a, y;\n"
      "  always_comb fork y = a; join_none\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "always_comb shall not contain fork-join "
                            "statements",
                            3, "9.2.2.2.2"));
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "always_comb may infer latched behavior", 3,
                              "9.2.2.2"));
}

TEST(AlwaysCombLatchWarning, ForInitializationAssignmentIsCombinational) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic sel, a, y;\n"
      "  int i;\n"
      "  always_comb begin\n"
      "    for (y = 1'b0; i < 2; i++)\n"
      "      if (sel) y = a;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(AlwaysCombLatchWarning, ForStepAssignmentIsCombinational) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic sel, a, y;\n"
      "  int i;\n"
      "  always_comb begin\n"
      "    for ( ; i < 2; i++, y = a)\n"
      "      if (sel) y = a;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(AlwaysCombMultiDriver, ForHeaderVariablesOfTwoProceduresAreNotShared) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a[3], not_a[3], b[3], z[3];\n"
      "  always_comb begin\n"
      "    for (int j = 0; j < 3; j++) not_a[j] = !a[j];\n"
      "  end\n"
      "  always_comb begin : a1\n"
      "    for (int j = 0; j < 3; j++) z[j] = a[j] | b[j];\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AlwaysCombMultiDriver, BlockVariablesOfThreeProceduresAreNotShared) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, b, y, z;\n"
      "  always_comb begin\n"
      "    logic tmp;\n"
      "    tmp = !a; y = tmp;\n"
      "  end\n"
      "  always_comb begin\n"
      "    logic tmp;\n"
      "    tmp = a | b; z = tmp;\n"
      "  end\n"
      "  initial begin\n"
      "    logic tmp;\n"
      "    tmp = 1'b0;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AlwaysCombMultiDriver,
     ModuleVariableAssignedAfterAForHeaderLocalIsShared) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic a, y[2];\n"
      "  int j;\n"
      "  always_comb begin\n"
      "    for (int j = 0; j < 2; j++) y[j] = a;\n"
      "    j = 0;\n"
      "  end\n"
      "  always_comb j = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'j' driven by multiple", 8, "9.2.2.2"));
}

TEST(AlwaysCombMultiDriver, ModuleVariableAssignedOutsideABlockLocalIsShared) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic a, b, y;\n"
      "  always_comb begin\n"
      "    begin\n"
      "      logic y;\n"
      "      y = a;\n"
      "    end\n"
      "    y = b;\n"
      "  end\n"
      "  always_comb y = a;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'y' driven by multiple", 10, "9.2.2.2"));
}

TEST(AlwaysCombMultiDriver, CalledFunctionsOwnNamesAreNoDrivers) {
  ElabFixture f;
  ElaborateSrc(
      "module m; logic a, b, y, z;\n"
      "  function automatic logic inv(logic x);\n"
      "    logic t; t = !x; x = t; inv = t;\n"
      "  endfunction\n"
      "  always_comb y = inv(a);\n"
      "  always_comb z = inv(b);\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "driven by multiple", 6, "9.2.2.2"));
}

TEST(AlwaysCombMultiDriver, AWriteThroughAnotherProcessesFunctionIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m; logic a, y;\n"
      "  function void set_y(); y = 1; endfunction\n"
      "  always_comb y = a;\n"
      "  initial set_y();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'y' driven by always_comb and another "
                            "process",
                            3, "9.2.2.2"));
}

TEST(AlwaysProceduresOfTheDesign, WhatTheyAssignIsWrittenByNoOtherProcess) {
  ElabFixture f;
  ElaborateSrc(R"(module mid;
  logic a, b, q;
  logic clk;
  always_comb a = q;
  always_ff @(posedge clk) b <= q;
endmodule
module t;
  logic c, q;
  struct packed { logic hi, lo; } s;
  mid m();
  initial begin
    #1 q = 1;
  end
  initial m.a = 1;
  always @(q) m.b = q;
  if (1) begin : g
    always_comb c = q;
  end
  if (1) begin : h
    always_comb c = !q;
  end
  if (1) begin : k
    always_comb s.hi = q;
  end
  always_comb s.lo = q;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'a' driven by always_comb and another process", 4, "9.2.2.2"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'b' driven by always_ff and another process", 5, "9.2.2.4"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'c' driven by multiple "
                            "always_comb/always_latch/always_ff processes",
                            20, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(AlwaysProceduresOfTheDesign, ASubroutineThatAnotherProcessCallsCounts) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  logic v, w, q;
  always_comb v = q;
  initial set();
  task set();
    v = 1;
  endtask
  if (1) begin : g
    always_comb w = q;
    initial put();
    function void put();
      w = 1;
    endfunction
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' driven by always_comb and another process", 3, "9.2.2.2"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'w' driven by always_comb and another process", 9, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(PropertyBehindAHandle, ItIsNoPartOfAnInput) {
  ElabFixture f;
  ElaborateSrc(R"(class C;
  bit x;
endclass
module low(input var C h, input logic a);
  always_comb if (a) h.x = a;
endmodule
module top;
  C h = new;
  logic a = 0;
  low u(h, a);
  initial #1 a = 1;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(PropertyBehindAHandle, ItIsNoPartOfAHandleAPortDrives) {
  ElabFixture f;
  ElaborateSrc(R"(class C;
  bit x;
endclass
module give(output C h);
  initial h = new;
endmodule
module top;
  C h;
  give d(h);
  initial #1 h.x = 1;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(PropertyBehindAHandle, ThatOfAnInterfaceIsNoPartOfAnInput) {
  ElabFixture f;
  ElaborateSrc(R"(interface ifc;
  logic x;
endinterface
class C;
  virtual ifc v;
endclass
module low(input var C h);
  initial #1 h.v.x = 1;
endmodule
module top;
  ifc i();
  C h = new;
  low u(h);
  initial h.v = i;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(StaticPropertyBehindAHandle, ThatOfALikeNamedClassIsWrittenBesideIt) {
  ElabFixture f;
  ElaborateSrc(R"(module low;
  class C;
    static bit s;
  endclass
  C h;
  logic a = 1;
  always_comb h.s = a;
endmodule
module top;
  class C;
    static bit s;
  endclass
  C h;
  logic b = 0;
  low u();
  always_comb h.s = b;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(WritersOfAStaticProperty, OneInABlockIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module top;
  if (1) begin : g
    class C;
      static bit s;
    endclass
    C h;
    logic a = 1;
    initial h = new;
    always_comb h.s = a;
    initial C::s = 0;
  end
endmodule
)",
               f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "variable 'h.s' driven by always_comb and another process",
                    9, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(PropertyBehindAHandle, ThatOfAMemberIsReportedTwiceWritten) {
  ElabFixture f;
  ElaborateSrc(R"(module top;
  class C;
    bit x;
  endclass
  struct {C c;} s;
  logic a = 0;
  initial s.c = new;
  always_comb if (a) s.c.x = a;
  always_comb if (a) s.c.x = !a;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 's.c.x' driven by multiple "
                            "always_comb/always_latch/always_ff processes",
                            9, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(PropertyBehindAHandle, ItIsReportedWrittenFromAboveToo) {
  ElabFixture f;
  ElaborateSrc(R"(module low;
  class C;
    bit x;
  endclass
  C h = new;
  logic a = 1;
  always_comb h.x = a;
endmodule
module top;
  low u();
  initial
    #1 u.h.x = 0;
endmodule
)",
               f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "variable 'h.x' driven by always_comb and another process",
                    7, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(FunctionCalledByAlwaysComb, OneOfAPackageOrTheUnitWritesForIt) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  logic v;
  logic x;
  function void f();
    v = 1;
  endfunction
  function void h();
    x = 1;
  endfunction
endpackage
logic w;
function void g();
  w = 1;
endfunction
module t;
  import p::h;
  always_comb p::f();
  always_comb p::v = 0;
  always_comb g();
  always_comb w = 0;
  always_comb h();
  always_comb p::x = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            18, "9.2.2.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'w' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            20, "9.2.2.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'x' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            22, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(FunctionCalledByAlwaysComb, OneCalledByAnotherWritesForIt) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  logic v;
  logic w;
  function void inner();
    v = 1;
  endfunction
  function void f();
    inner();
  endfunction
  function void g();
    w = 1;
  endfunction
endpackage
module t;
  function void k();
    p::g();
  endfunction
  always_comb p::f();
  always_comb p::v = 0;
  always_comb k();
  always_comb p::w = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            19, "9.2.2.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'w' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            21, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(FunctionCalledByAlwaysComb, OneThatTwoModulesCallWritesForBoth) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  logic v;
  function void f(logic i);
    v = i;
  endfunction
endpackage
module low;
  always_comb p::f(1);
endmodule
module t;
  always_comb p::f(0);
  low m();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            11, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(FunctionCalledByAlwaysComb, OneNamedByAPathWritesForIt) {
  ElabFixture f;
  ElaborateSrc(R"(module low;
  int v;
  function int put();
    v = 1;
    return 1;
  endfunction
endmodule
module t;
  int a, b, c, d, e;
  low m();
  low k[1:0]();
  function int put();
    a = 1;
    return 1;
  endfunction
  if (1) begin : g
    int w;
    function int put();
      w = 1;
      return 1;
    endfunction
  end
  always_comb b = t.put();
  always_comb a = 2;
  always_comb c = m.put();
  always_comb m.v = 2;
  always_comb d = g.put();
  always_comb g.w = 2;
  always_comb e = $root.t.k[1].put();
  always_comb k[1].v = 2;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'a' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            24, "9.2.2.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            26, "9.2.2.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'w' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            28, "9.2.2.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            30, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(AlwaysCombBesideAnotherWriter, OneOfEachInstanceWritesTheSameVariable) {
  ElabFixture f;
  ElaborateSrc(R"(module m;
  always_comb t.v = 1;
endmodule
module t;
  logic v;
  m a();
  m b();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 't.v' driven by multiple always_comb/alwa"
                            "ys_latch/always_ff processes",
                            2, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(AlwaysCombBesideAnotherWriter, AContinuousAssignmentMeetsItsFunction) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  struct { logic a; logic b; } s;
  assign s.a = 1;
  function void f(); s.a = 0; endfunction always_comb f();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 's.a' driven by always_comb and continuou"
                            "s assignment",
                            4, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(AlwaysCombBesideAnotherWriter, AnOutputPortDrivesItsVariable) {
  ElabFixture f;
  ElaborateSrc(R"(module m(output logic q);
  assign q = 1;
endmodule
module t;
  logic v;
  m u(v);
  always_comb v = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' driven by output port has procedural "
                            "assignments",
                            6, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(FunctionCalledByAlwaysComb, OneThatCallsItselfByItsPathWritesForItOnce) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  int a, b;
  function int put(int n);
    a = n;
    return n == 0 ? 0 : t.put(n - 1);
  endfunction
  always_comb b = t.put(2);
  always_comb a = 3;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'a' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            8, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(FunctionCalledByAlwaysComb, OneThatABlockDoesNotDeclareWritesNothing) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  logic b;
  if (1) begin : g
    logic w;
  end
  always_comb b = g.nosuch();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'nosuch' is not declared in generate block 'g'", 6,
                            "23.6"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(FunctionCalledByAlwaysComb, OneOfAnOpenInterfacePortWritesNothing) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  logic v;
  function logic f();
    v = 1;
    return v;
  endfunction
endinterface
module t(bus b);
  logic x;
  always_comb x = b.f();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'b' of module 't' cannot be left un"
                            "connected",
                            8, "23.3.3.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
