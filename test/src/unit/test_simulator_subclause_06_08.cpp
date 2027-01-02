#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/net.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(VariableDeclaration, VariableCreation) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial x = 42;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("x");
  ASSERT_NE(var, nullptr);
}

TEST(VariableDeclaration, MultipleVariableCreation) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int a, b, c;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  EXPECT_NE(f.ctx.FindVariable("a"), nullptr);
  EXPECT_NE(f.ctx.FindVariable("b"), nullptr);
  EXPECT_NE(f.ctx.FindVariable("c"), nullptr);
}

TEST(VariableDeclaration, Logic4StateDefaultInit) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] data;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("data");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.words[0].bval & 0xFFU, 0xFFu);
}

TEST(VariableDeclaration, Logic4StateArrayElementDefaultInit) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] arr [0:2];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("arr[1]");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.words[0].bval & 0xFFU, 0xFFu);
}

TEST(VariableDeclaration, ArrayElementDefaultXMatchesScalarDefaultX) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] data;\n"
      "  logic [7:0] arr [0:2];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* scalar = f.ctx.FindVariable("data");
  auto* element = f.ctx.FindVariable("arr[1]");
  ASSERT_NE(scalar, nullptr);
  ASSERT_NE(element, nullptr);

  ASSERT_EQ(element->value.nwords, scalar->value.nwords);
  EXPECT_EQ(element->value.words[0].aval, scalar->value.words[0].aval);
  EXPECT_EQ(element->value.words[0].bval, scalar->value.words[0].bval);
}

TEST(VariableDeclaration, Bit2StateArrayElementDefaultIsZero) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit [7:0] arr [0:2];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("arr[1]");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.words[0].bval & 0xFFU, 0u);
}

TEST(VariableDeclaration, Int2StateDefaultIsZero) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  int x;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("x");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.words[0].aval, 0u);
}

TEST(VariableDeclaration, Bit2StateDefaultIsZero) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  bit [7:0] b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("b");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].aval & 0xFFU, 0u);
}

TEST(VariableDeclaration, RealDefaultIsZero) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  real r;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("r");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.words[0].aval, 0u);
}

TEST(VariableDeclaration, ShortrealDefaultIsZero) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  shortreal sr;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("sr");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].aval, 0u);
}

TEST(VariableDeclaration, StaticInitializerAppliesBeforeInitialBlock) {
  auto val = RunAndGet(
      "module t;\n"
      "  int x = 42;\n"
      "  int observed;\n"
      "  initial observed = x;\n"
      "endmodule\n",
      "observed");
  EXPECT_EQ(val, 42u);
}

TEST(VariableDeclaration, ChandleDefaultIsNull) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  chandle h;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("h");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].aval, 0u);
  EXPECT_EQ(var->value.words[0].bval, 0u);
}

TEST(VariableDeclaration, StringDefaultIsRegisteredAsString) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  string s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("s");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(f.ctx.IsStringVariable("s"));
}

TEST(VariableDeclaration, EventDefaultIsNewEvent) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  event e;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("e");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->is_event);
  EXPECT_FALSE(var->is_null_event);
}

TEST(VariableDeclaration, StaticInitializerWithBinaryExpression) {
  auto val = RunAndGet(
      "module t;\n"
      "  int x = 10 * 4 + 2;\n"
      "  int observed;\n"
      "  initial observed = x;\n"
      "endmodule\n",
      "observed");
  EXPECT_EQ(val, 42u);
}

TEST(VariableDeclaration, StaticInitializerReferencesEarlierStatic) {
  auto val = RunAndGet(
      "module t;\n"
      "  int base = 7;\n"
      "  int derived = base * 6;\n"
      "  int observed;\n"
      "  initial observed = derived;\n"
      "endmodule\n",
      "observed");
  EXPECT_EQ(val, 42u);
}

TEST(VariableDeclaration, StaticInitializerWithClassNew) {
  auto val = RunAndGet(
      "class C;\n"
      "  int v;\n"
      "  function new(int initial_v);\n"
      "    v = initial_v;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C handle = new(42);\n"
      "  int observed;\n"
      "  initial observed = handle.v;\n"
      "endmodule\n",
      "observed");
  EXPECT_EQ(val, 42u);
}

TEST(VariableDeclaration,
     EnumImplicitBaseDefaultsToBaseTypeZeroNotFirstMember) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  enum { A = 5, B } e;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("e");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].aval, 0u);
  EXPECT_EQ(var->value.words[0].bval, 0u);
}

TEST(VariableDeclaration, Enum4StateBaseDefaultsToX) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  enum logic [1:0] { A, B } e;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("e");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].bval & 0x3u, 0x3u);
}

TEST(VariableDeclaration, ClassHandleDefaultIsNull) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int v;\n"
      "endclass\n"
      "module t;\n"
      "  C h;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("h");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.words[0].aval, 0u);
  EXPECT_EQ(var->value.words[0].bval, 0u);
}

TEST(VariableDeclaration, VariableStoresValueBetweenAssignmentAndRead) {
  auto val = RunAndGet(
      "module t;\n"
      "  int x;\n"
      "  int observed;\n"
      "  initial begin\n"
      "    x = 99;\n"
      "    observed = x;\n"
      "  end\n"
      "endmodule\n",
      "observed");
  EXPECT_EQ(val, 99u);
}

TEST(VariableDeclaration,
     KeyedPatternUncoveredElementTakesItsDefaultInitialValue) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] a [0:2] = '{int: 8'h05};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("a[0]");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "xxxxxxxx");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "keyed array pattern does not cover all elements",
                            2, "10.9.1"));
}

TEST(VariableDeclaration,
     KeyedPatternStatementUncoveredElementTakesItsDefaultInitialValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a [0:2];\n"
      "  initial a = '{int: 8'h05};\n"
      "endmodule\n",
      f, "a[0]");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToString(), "xxxxxxxx");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "keyed array pattern does not cover all elements",
                            3, "10.9.1"));
}

TEST(VariableDeclaration, Logic4StateSubroutineLocalDefaultsToX) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  function automatic void fa();\n"
          "    logic l; logic [3:0] v; int n; string s; real r;\n"
          "    $display(\"fa: l=%0h v=%b n=%0d s=[%s] r=%f\", l, v, n, s,"
          " r);\n"
          "  endfunction\n"
          "  task automatic ta();\n"
          "    logic l;\n"
          "    $display(\"ta: l=%0h\", l);\n"
          "  endtask\n"
          "  function void fs();\n"
          "    logic [3:0] i;\n"
          "    $display(\"fs: i=%b\", i);\n"
          "  endfunction\n"
          "  class C;\n"
          "    function void m();\n"
          "      logic l;\n"
          "      $display(\"m: l=%0h\", l);\n"
          "    endfunction\n"
          "  endclass\n"
          "  C c;\n"
          "  initial begin\n"
          "    fa(); ta(); fs(); c = new; c.m();\n"
          "  end\n"
          "endmodule\n",
          f),
      "fa: l=x v=xxxx n=0 s=[] r=0.000000\nta: l=x\nfs: i=xxxx\nm: l=x\n");
}

TEST(VariableDeclaration, UrandomInitializerAtModuleScopeMatchesTheSameCall) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int r = $urandom;\n"
                       "  int s = $urandom(7);\n"
                       "  int e;\n"
                       "  initial begin\n"
                       "    e = $urandom(7);\n"
                       "    $display(\"%0d\", s == e);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n");
}

TEST(VariableDeclaration, MailboxInitializedByNewIsUsableAtTimeZero) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  mailbox mb = new;\n"
                       "  int v;\n"
                       "  initial begin\n"
                       "    mb.put(42);\n"
                       "    mb.get(v);\n"
                       "    $display(\"%0d\", v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "42\n");
}

TEST(VariableDeclaration,
     FunctionCallInitializerIsSetBeforeAnyProcedureStarts) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  function int f();\n"
                       "    return 9;\n"
                       "  endfunction\n"
                       "  function int g(int a);\n"
                       "    return a + 1;\n"
                       "  endfunction\n"
                       "  int v = f();\n"
                       "  int w = g(4);\n"
                       "  logic clk = 0;\n"
                       "  initial $display(\"%0d %0d\", v, w);\n"
                       "  always @(clk) $display(\"always %0d\", v);\n"
                       "  initial #1 clk = 1;\n"
                       "endmodule\n",
                       f),
            "9 5\nalways 9\n");
}

TEST(VariableDeclaration, FunctionCallInitializerInAnInterfaceOrProgramIsSet) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface i;\n"
                       "  function int h();\n"
                       "    return 5;\n"
                       "  endfunction\n"
                       "  int iv = h();\n"
                       "  mailbox mb = new;\n"
                       "endinterface\n"
                       "program p;\n"
                       "  function int f();\n"
                       "    return 6;\n"
                       "  endfunction\n"
                       "  int qv = f();\n"
                       "  initial $display(\"p %0d\", qv);\n"
                       "endprogram\n"
                       "module t;\n"
                       "  i ii();\n"
                       "  p pp();\n"
                       "  int v;\n"
                       "  initial begin\n"
                       "    ii.mb.put(1);\n"
                       "    ii.mb.get(v);\n"
                       "    $display(\"m %0d %0d\", ii.iv, v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "m 5 1\np 6\n");
}

TEST(VariableDeclaration, RunTimeInitializersInAPackageAreSetBeforeProcedures) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package k;\n"
                       "  function int f();\n"
                       "    return 3;\n"
                       "  endfunction\n"
                       "  int pv = f();\n"
                       "  int pu = $urandom(7) * 0 + 4;\n"
                       "  mailbox mb = new;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  int v;\n"
                       "  initial begin\n"
                       "    k::mb.put(8);\n"
                       "    k::mb.get(v);\n"
                       "    $display(\"%0d %0d %0d\", k::pv, k::pu, v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 4 8\n");
}

TEST(VariableDeclaration, StaticInitializerIsNoChangeAnAlwaysProcedureSees) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int i = 5;\n"
                       "  int n = 0;\n"
                       "  always @(i) n++;\n"
                       "  initial #1 $display(\"%0d %0d\", i, n);\n"
                       "endmodule\n",
                       f),
            "5 0\n");
}

TEST(VariableDeclaration, StaticClassMemberInitializerIsSetBeforeProcedures) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  static int s = 5;\n"
                       "endclass\n"
                       "module t;\n"
                       "  initial $display(\"%0d\", C::s);\n"
                       "endmodule\n",
                       f),
            "5\n");
}

TEST(VariableDeclaration, EveryIntegralTypeStartsAtItsTableDefault) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  integer a; time b; reg c; logic [2:0] d;\n"
          "  byte e; shortint g; longint h; int i; bit [2:0] j;\n"
          "  struct packed {bit [1:0] p; bit q;} k;\n"
          "  struct packed {bit [1:0] p; logic q;} l;\n"
          "  initial $display(\"%b %b %b %b %0d %0d %0d %0d %b %b %b\",\n"
          "                   a[1:0], b[1:0], c, d, e, g, h, i, j, k, l);\n"
          "endmodule\n",
          f),
      "xx xx x xxx 0 0 0 0 000 000 xxx\n");
}

TEST(VariableDeclaration,
     StringInterfaceClassAndVirtualInterfaceStartEmptyOrNull) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface class IC;\n"
                       "endclass\n"
                       "interface I;\n"
                       "endinterface\n"
                       "module t;\n"
                       "  IC ic;\n"
                       "  virtual I vi;\n"
                       "  string s;\n"
                       "  initial $display(\"%0d %0d [%s] %0d\", ic == null,\n"
                       "                   vi == null, s, s.len());\n"
                       "endmodule\n",
                       f),
            "1 1 [] 0\n");
}

TEST(VariableDeclaration, OnlySignedTypesKeepTheSignOfANegativeValue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  byte a; shortint b; int c; integer d; longint e;\n"
          "  logic [7:0] g; bit [7:0] h; reg [7:0] i; time j;\n"
          "  logic signed [7:0] k; bit signed [7:0] l; reg signed [7:0] m;\n"
          "  initial begin\n"
          "    a = -1; b = -1; c = -1; d = -1; e = -1;\n"
          "    g = -1; h = -1; i = -1; j = -1;\n"
          "    k = -1; l = -1; m = -1;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", a, b, c, d, e);\n"
          "    $display(\"%0d %0d %0d %0d\", g, h, i, j < 0);\n"
          "    $display(\"%0d %0d %0d\", k, l, m);\n"
          "  end\n"
          "endmodule\n",
          f),
      "-1 -1 -1 -1 -1\n255 255 255 0\n-1 -1 -1\n");
}

TEST(VariableDeclaration, StaticInitializerReadsAParameterThroughAHierarchy) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  parameter P = 9;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  sub u();\n"
                       "  if (1) begin : a\n"
                       "    if (1) begin : b\n"
                       "      localparam logic [3:0] LP = 4'd6;\n"
                       "    end\n"
                       "  end\n"
                       "  int v = u.P;\n"
                       "  logic [3:0] x = a.b.LP;\n"
                       "  initial $display(\"%0d %0d\", v, x);\n"
                       "endmodule\n",
                       f),
            "9 6\n");
}

TEST(VariableDeclaration,
     HierarchicalInitializerInAnInterfaceProgramBlockOrStaticSubroutine) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module sub;\n"
                 "  parameter P = 9;\n"
                 "endmodule\n"
                 "interface j;\n"
                 "  parameter Q = 7;\n"
                 "endinterface\n"
                 "interface i;\n"
                 "  j jj();\n"
                 "  int iv = jj.Q;\n"
                 "endinterface\n"
                 "program p;\n"
                 "  int qv = t.u.P;\n"
                 "  initial $display(\"p %0d\", qv);\n"
                 "endprogram\n"
                 "module t;\n"
                 "  sub u();\n"
                 "  i ii();\n"
                 "  p pp();\n"
                 "  if (1) begin : g\n"
                 "    int gv = u.P + 1;\n"
                 "  end\n"
                 "  function int f();\n"
                 "    static int s = u.P + 2;\n"
                 "    return s;\n"
                 "  endfunction\n"
                 "  initial $display(\"m %0d %0d %0d\", ii.iv, g.gv, f());\n"
                 "endmodule\n",
                 f),
      "m 7 10 11\np 9\n");
}

TEST(VariableDeclaration, InitializerReadingAnUnsetVariableThroughAHierarchy) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  logic [3:0] y;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  sub u();\n"
                       "  logic [3:0] x = u.y;\n"
                       "  initial $display(\"%b\", x);\n"
                       "endmodule\n",
                       f),
            "xxxx\n");
}

TEST(VariableDeclaration, ADeclarationsConstructorCallsAFunctionOfItsModule) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  function int f(int x); return x + 5; endfunction\n"
                       "  class C;\n"
                       "    int v;\n"
                       "    function new(); v = f(3); endfunction\n"
                       "  endclass\n"
                       "  C h = new;\n"
                       "  initial $display(\"%0d\", h.v);\n"
                       "endmodule\n",
                       f),
            "8\n");
}

TEST(VariableDeclaration,
     AChildDeclarationsConstructorCallsTheChildsFunctions) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  int sink;\n"
                       "  function int f(int x); return x + 5; endfunction\n"
                       "  function automatic void put(output int o = sink);\n"
                       "    o = 42;\n"
                       "  endfunction\n"
                       "  class C;\n"
                       "    int v;\n"
                       "    function new(); v = f(3); put(); endfunction\n"
                       "  endclass\n"
                       "  C h = new;\n"
                       "  initial $display(\"%0d %0d\", h.v, sink);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  child c();\n"
                       "endmodule\n",
                       f),
            "8 42\n");
}

TEST(VariableDeclaration, AChildClassStaticPropertyCallsTheChildsFunction) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module child;\n"
                       "  function int f(int x); return x + 5; endfunction\n"
                       "  class S;\n"
                       "    static int s = f(2);\n"
                       "  endclass\n"
                       "  initial $display(\"%0d\", S::s);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  child c();\n"
                       "endmodule\n",
                       f),
            "7\n");
}

TEST(VariableDeclaration, ClassPropertyOfANamedTypeTakesItsStateAndSigning) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef logic [3:0] un_t;\n"
          "typedef logic signed [7:0] us_t;\n"
          "typedef logic [5:0] u6_t;\n"
          "typedef real ur_t;\n"
          "typedef struct packed { bit [1:0] p; logic q; } up_t;\n"
          "typedef struct packed { bit [1:0] p; bit q; } ub_t;\n"
          "package pk;\n"
          "  typedef logic [3:0] pn_t;\n"
          "  typedef logic signed [7:0] ps_t;\n"
          "endpackage\n"
          "class C #(type T = logic [3:0], type S = logic signed [7:0],\n"
          "          type B = bit [3:0]);\n"
          "  typedef logic [3:0] bt;\n"
          "  typedef logic signed [7:0] cs_t;\n"
          "  un_t v;\n"
          "  pk::pn_t pv;\n"
          "  T x;\n"
          "  T [1:0] a;\n"
          "  bt [1:0] b;\n"
          "  un_t [1:0] u;\n"
          "  B [1:0] ab;\n"
          "  up_t [1:0] sa;\n"
          "  up_t pq;\n"
          "  ub_t bq;\n"
          "  ur_t r;\n"
          "  static un_t sv;\n"
          "  static bt [1:0] sb;\n"
          "  static T [1:0] st;\n"
          "  us_t su;\n"
          "  pk::ps_t sp;\n"
          "  S sx;\n"
          "  cs_t sc;\n"
          "  us_t [1:0] ua;\n"
          "  function void t(bit bare);\n"
          "    $display(\"%b %b %b %b %b %b %b %b %b %b %b %b %0.1f\", v, pv, "
          "a,\n"
          "             b, u, ab, sa, pq, bq, sv, sb, st, r);\n"
          "    if (bare) $display(\"%b\", x);\n"
          "    v = 'x;\n"
          "    pv = 'z;\n"
          "    su = 8'h80;\n"
          "    sp = 8'h80;\n"
          "    sc = 8'h80;\n"
          "    ua = 16'h8080;\n"
          "    $display(\"%b %b %0d %0d %0d %0d\", v, pv, su, sp, sc, ua);\n"
          "    if (bare) begin\n"
          "      sx = 8'h88;\n"
          "      $display(\"%0d\", sx);\n"
          "    end\n"
          "  endfunction\n"
          "endclass\n"
          "module m;\n"
          "  C c;\n"
          "  C #(bit [1:0], logic signed [3:0]) d;\n"
          "  C #(u6_t, us_t, u6_t) e;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    c.t(0);\n"
          "    d = new;\n"
          "    d.t(1);\n"
          "    e = new;\n"
          "    e.t(1);\n"
          "  end\n"
          "endmodule\n",
          f),
      "xxxx xxxx xxxxxxxx xxxxxxxx xxxxxxxx 00000000 xxxxxx xxx 000 "
      "xxxx xxxxxxxx xxxxxxxx 0.0\n"
      "xxxx zzzz -128 -128 -128 32896\n"
      "xxxx xxxx 0000 xxxxxxxx xxxxxxxx 00000000 xxxxxx xxx 000 "
      "xxxx xxxxxxxx 0000 0.0\n"
      "00\n"
      "xxxx zzzz -128 -128 -128 32896\n"
      "-8\n"
      "xxxx xxxx xxxxxxxxxxxx xxxxxxxx xxxxxxxx xxxxxxxxxxxx xxxxxx xxx 000 "
      "xxxx xxxxxxxx xxxxxxxxxxxx 0.0\n"
      "xxxxxx\n"
      "xxxx zzzz -128 -128 -128 32896\n"
      "-120\n");
}

TEST(VariableDeclaration, AnArraysInitializerIsEvaluatedOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef int a2_t [2];\n"
                       "  int calls [8];\n"
                       "  function automatic a2_t both();\n"
                       "    calls[0] = calls[0] + 1; return '{4, 5};\n"
                       "  endfunction\n"
                       "  function automatic int one(int i);\n"
                       "    calls[i] = calls[i] + 1; return i + 5;\n"
                       "  endfunction\n"
                       "  int d [] = both();\n"
                       "  int q [$] = {one(1)};\n"
                       "  int a [2] = '{one(2), 9};\n"
                       "  int m [string] = '{\"k\": one(3)};\n"
                       "  int c [2] = {one(4), 9};\n"
                       "  int w [1][$] = '{'{one(5)}};\n"
                       "  int s [1] = {>>{one(6)}};\n"
                       "  int v = one(7);\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d\", d.size(), d[1]);\n"
                       "    $display(\"%0d %0d %0d\", q[0], a[0], m[\"k\"]);\n"
                       "    $display(\"%0d %0d\", c[0], w[0][0]);\n"
                       "    $display(\"%0d %0d\", s[0], v);\n"
                       "    foreach (calls[i]) $write(\"%0d \", calls[i]);\n"
                       "    $display;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 5\n6 7 8\n9 10\n11 12\n1 1 1 1 1 1 1 1 \n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VariableDeclaration, APackedMemberOfAStructureStartsAtXAsAWhole) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef struct packed { bit a; logic b; } mix;
typedef struct packed { bit a; bit b; } none;
typedef two [1:0] pair;
module t;
  struct { mix m; int k; } a;
  struct { two m[2]; int k; } b;
  struct { two [1:0] m; int k; } c;
  struct { pair m; int k; } d;
  struct { struct packed { bit a; logic b; } [1:0] m; int k; } e;
  struct { none m; int k; } f;
  struct { none [1:0] m; int k; } g;
  initial begin
    $display("%b %b%b %b %b %b", a.m, b.m[0], b.m[1], c.m, d.m, e.m);
    $display("%b %b %0d", f.m, g.m, a.k);
  end
endmodule
)",
                       f),
            "xx xxxx xxxx xxxx xxxx\n00 0000 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VariableDeclaration, APackedMemberInAnObjectOrACallStartsAtX) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
typedef struct packed { bit a; logic b; } mix;
module t;
  typedef struct { mix m; two [1:0] n; } holder;
  class C;
    holder h;
    mix p;
    two [1:0] q;
  endclass
  C c;
  function automatic void f();
    holder l;
    $display("%b %b", l.m, l.n);
  endfunction
  initial begin
    c = new;
    $display("%b %b %b %b", c.h.m, c.h.n, c.p, c.q);
    f();
  end
endmodule
)",
                       f),
            "xx xxxx xx xxxx\nxx xxxx\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
