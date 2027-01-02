#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_final_output.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

void ExpectNestedOwnsNetAndOuterReadsZ(SimFixture& f, const char* nested_net) {
  auto* owned = f.ctx.FindVariable(nested_net);
  ASSERT_NE(owned, nullptr);
  EXPECT_EQ(owned->value.ToUint64(), 1u);

  auto* r = f.ctx.FindVariable("r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.words[0].aval & 1u, 0u);
  EXPECT_EQ(r->value.words[0].bval & 1u, 1u);
}

void ExpectOuterReadsThroughNestedAssign(SimFixture& f, const char* src,
                                         uint64_t expected) {
  auto* design = ElaborateSrc(src, f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  LowerAndRun(design, f);

  auto* r = f.ctx.FindVariable("r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.ToUint64(), expected);
}

TEST(NestedModuleSimulation, OuterScopeVariableAccessibleFromNestedModule) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  module inner;\n"
      "    initial x = 8'd42;\n"
      "  endmodule\n"
      "  inner i1();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  for (const Diagnostic& d : f.diag.Diagnostics()) {
    EXPECT_NE(d.severity, DiagSeverity::kError) << d.message;
  }
  LowerAndRun(design, f);
  auto* v = f.ctx.FindVariable("x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 42u);
}

TEST(NestedModuleSimulation, LocalNameShadowsOuterInSimulation) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd10;\n"
      "  module inner;\n"
      "    logic [7:0] x;\n"
      "    initial x = 8'd99;\n"
      "  endmodule\n"
      "  inner i1();\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 10u);
}

TEST(NestedModuleSimulation, PortlessNestedModuleInitialBlockRuns) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  module inner;\n"
      "    initial x = 8'd77;\n"
      "  endmodule\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 77u);
}

TEST(NestedModuleSimulation, PortedNestedModuleNotInstantiatedDoesNotRun) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  initial x = 8'd10;\n"
      "  module inner(input a);\n"
      "    initial x = 8'd99;\n"
      "  endmodule\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 10u);
}

TEST(NestedModuleSimulation, OuterScopeVariableReadFromNestedModule) {
  SimFixture f;
  auto* v = RunAndFindVar(
      "module m;\n"
      "  logic [7:0] x;\n"
      "  logic [7:0] y;\n"
      "  initial x = 8'd5;\n"
      "  module inner;\n"
      "    initial #1 y = x;\n"
      "  endmodule\n"
      "  inner i1();\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 5u);
}

TEST(NestedModuleSimulation, OuterNameIsVisibleToANestedDeclarationOnly) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module outer;\n"
      "  logic [7:0] seen;\n"
      "  initial #1 seen = x;\n"
      "endmodule\n"
      "module m;\n"
      "  logic [7:0] x;\n"
      "  logic [7:0] nested_seen;\n"
      "  initial x = 8'd42;\n"
      "  module inner;\n"
      "    initial #1 nested_seen = x;\n"
      "  endmodule\n"
      "  inner i1();\n"
      "  outer o1();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  auto* nested_seen = f.ctx.FindVariable("nested_seen");
  ASSERT_NE(nested_seen, nullptr);
  EXPECT_EQ(nested_seen->value.ToUint64(), 42u);

  auto* seen = f.ctx.FindVariable("o1.seen");
  ASSERT_NE(seen, nullptr);
  EXPECT_NE(seen->value.ToUint64(), 42u);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to unresolved identifier 'x'", 3,
                            "23.9"));
}

TEST(NestedModuleSimulation, EachInstanceOfANestedDeclarationOwnsItsNets) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  logic a, b;\n"
      "  logic [7:0] r;\n"
      "  wire x, y;\n"
      "  module M(input logic i, output wire o);\n"
      "    wire w;\n"
      "    assign w = i;\n"
      "    assign o = w;\n"
      "  endmodule\n"
      "  M m1(.i(a), .o(x));\n"
      "  M m2(.i(b), .o(y));\n"
      "  initial begin\n"
      "    a = 1;\n"
      "    b = 0;\n"
      "    #1 r = x * 10 + y;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  auto* r = f.ctx.FindVariable("r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 10u);

  auto* m1_w = f.ctx.FindVariable("m1.w");
  ASSERT_NE(m1_w, nullptr);
  EXPECT_EQ(m1_w->value.ToUint64(), 1u);

  auto* m2_w = f.ctx.FindVariable("m2.w");
  ASSERT_NE(m2_w, nullptr);
  EXPECT_EQ(m2_w->value.ToUint64(), 0u);
}

TEST(NestedModuleSimulation, NestedDeclarationOwnsAnUndeclaredImplicitNet) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  logic [7:0] r;\n"
      "  wire x, y;\n"
      "  module M(output o);\n"
      "    assign q = 1'b1;\n"
      "    assign o = q;\n"
      "  endmodule\n"
      "  M m1(.o(x));\n"
      "  M m2(.o(y));\n"
      "  initial #1 r = x * 10 + y;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  auto* r = f.ctx.FindVariable("r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 11u);

  auto* m1_q = f.ctx.FindVariable("m1.q");
  ASSERT_NE(m1_q, nullptr);
  EXPECT_EQ(m1_q->value.ToUint64(), 1u);

  auto* m2_q = f.ctx.FindVariable("m2.q");
  ASSERT_NE(m2_q, nullptr);
  EXPECT_EQ(m2_q->value.ToUint64(), 1u);
}

TEST(NestedModuleSimulation, NestedDeclarationDrivesAnOuterNetInPlace) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  wire w;\n"
      "  logic r;\n"
      "  module M;\n"
      "    assign w = 1'b1;\n"
      "  endmodule\n"
      "  M m();\n"
      "  initial #1 r = w;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  auto* r = f.ctx.FindVariable("r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("m.w"), nullptr);
}

TEST(NestedModuleSimulation,
     NestedDeclarationOwnsANetTheOuterModuleDeclaresBelowIt) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  module M;\n"
      "    assign w = 1'b1;\n"
      "  endmodule\n"
      "  M m();\n"
      "  wire w;\n"
      "  logic r;\n"
      "  initial #1 r = w;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  ExpectNestedOwnsNetAndOuterReadsZ(f, "m.w");
}

TEST(NestedModuleSimulation,
     OuterNetDeclaredBetweenNestedDeclarationAndInstanceIsNotTheNestedOnes) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  module M;\n"
      "    assign w = 1'b1;\n"
      "  endmodule\n"
      "  wire w;\n"
      "  M m();\n"
      "  logic r;\n"
      "  initial #1 r = w;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  ExpectNestedOwnsNetAndOuterReadsZ(f, "m.w");
}

TEST(NestedModuleSimulation,
     InstanceAboveTheNestedDeclarationDrivesAnOuterNetDeclaredBetweenThem) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  M m();\n"
      "  wire w;\n"
      "  logic r;\n"
      "  initial #1 r = w;\n"
      "  module M;\n"
      "    assign w = 1'b1;\n"
      "  endmodule\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  EXPECT_EQ(f.ctx.FindVariable("m.w"), nullptr);
  auto* r = f.ctx.FindVariable("r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 1u);
}

TEST(NestedModuleSimulation,
     InstanceAboveTheNestedDeclarationReadsAnEnumConstantDeclaredBetweenThem) {
  SimFixture f;
  ExpectOuterReadsThroughNestedAssign(f,
                                      "module top;\n"
                                      "  M m();\n"
                                      "  enum {A = 5, B} e;\n"
                                      "  wire [7:0] v;\n"
                                      "  logic [7:0] r;\n"
                                      "  initial #1 r = v;\n"
                                      "  module M;\n"
                                      "    assign v = B;\n"
                                      "  endmodule\n"
                                      "endmodule\n",
                                      6u);
}

TEST(NestedModuleSimulation,
     InstanceAboveTheNestedDeclarationReadsAStructMemberEnumConstant) {
  SimFixture f;
  ExpectOuterReadsThroughNestedAssign(
      f,
      "module top;\n"
      "  M m();\n"
      "  typedef struct { enum {P = 3, Q} k; int n; } t;\n"
      "  wire [7:0] v;\n"
      "  logic [7:0] r;\n"
      "  initial #1 r = v;\n"
      "  module M;\n"
      "    assign v = Q;\n"
      "  endmodule\n"
      "endmodule\n",
      4u);
}

TEST(NestedModuleSimulation,
     InstanceAboveTheNestedDeclarationReadsRangedEnumConstants) {
  SimFixture f;
  ExpectOuterReadsThroughNestedAssign(
      f,
      "module top;\n"
      "  M m();\n"
      "  enum {C[2] = 5, D[1:2], E[3:1] = 9} e;\n"
      "  wire [7:0] v;\n"
      "  logic [7:0] r;\n"
      "  initial #1 r = v;\n"
      "  module M;\n"
      "    assign v = C1 + D2 + E1;\n"
      "  endmodule\n"
      "endmodule\n",
      25u);
}

TEST(NestedModuleSimulation,
     InstanceAboveTheNestedDeclarationReadsAStructMemberRangedEnumConstant) {
  SimFixture f;
  ExpectOuterReadsThroughNestedAssign(
      f,
      "module top;\n"
      "  M m();\n"
      "  typedef struct { enum {S[2] = 20} k; int n; } t;\n"
      "  wire [7:0] v;\n"
      "  logic [7:0] r;\n"
      "  initial #1 r = v;\n"
      "  module M;\n"
      "    assign v = S1;\n"
      "  endmodule\n"
      "endmodule\n",
      21u);
}

TEST(NestedModuleSimulation,
     InstanceAboveTheNestedDeclarationDrivesAnOuterImplicitNetDeclaredBetween) {
  SimFixture f;
  ExpectOuterReadsThroughNestedAssign(f,
                                      "module top;\n"
                                      "  M m();\n"
                                      "  assign q = 1'bz;\n"
                                      "  logic r;\n"
                                      "  initial #1 r = q;\n"
                                      "  module M;\n"
                                      "    assign q = 1'b1;\n"
                                      "  endmodule\n"
                                      "endmodule\n",
                                      1u);
  EXPECT_EQ(f.ctx.FindVariable("m.q"), nullptr);
}

TEST(NestedModuleSimulation,
     DoublyNestedDeclarationDrivesTheOutermostNetInPlace) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  wire v;\n"
      "  logic r;\n"
      "  module A;\n"
      "    module B;\n"
      "      assign v = 1'b1;\n"
      "    endmodule\n"
      "    B b();\n"
      "  endmodule\n"
      "  A a();\n"
      "  initial #1 r = v;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  auto* r = f.ctx.FindVariable("r");
  ASSERT_NE(r, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 1u);
  EXPECT_EQ(f.ctx.FindVariable("a.b.v"), nullptr);
}

TEST(NestedModuleSimulation, DoublyNestedDeclarationOwnsANetDeclaredBelowIt) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  module A;\n"
      "    module B;\n"
      "      assign v = 1'b1;\n"
      "    endmodule\n"
      "    B b();\n"
      "  endmodule\n"
      "  A a();\n"
      "  wire v;\n"
      "  logic r;\n"
      "  initial #1 r = v;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  ExpectNestedOwnsNetAndOuterReadsZ(f, "a.b.v");
}

TEST(NestedModuleSimulation, NestedDeclarationReadsItsEnclosingInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m #(parameter int P = 0);\n"
                       "  int v = P;\n"
                       "  module inner;\n"
                       "    initial #P $display(\"v=%0d\", v);\n"
                       "  endmodule\n"
                       "endmodule\n"
                       "module top;\n"
                       "  int v = 9;\n"
                       "  m #(5) u();\n"
                       "  m #(6) w();\n"
                       "endmodule\n",
                       f),
            "v=5\nv=6\n");
}

std::string RunNested(const std::string& items, SimFixture& f) {
  return RunCapture("module t;\n" + items + "endmodule\n", f);
}

TEST(NestedModuleInstancesRun, TwoExplicitInstancesMakeNoImplicitOne) {
  SimFixture f;
  EXPECT_EQ(RunNested("  module B;\n    initial $display(\"%m\");\n"
                      "  endmodule\n  B x();\n  B y();\n",
                      f),
            "t.x\nt.y\n");
}

TEST(NestedModuleInstancesRun, AnInstanceInAGenerateBlockIsExplicit) {
  SimFixture f;
  EXPECT_EQ(RunNested("  module B;\n    initial $display(\"%m\");\n"
                      "  endmodule\n  if (1) begin : g\n    B x();\n  end\n",
                      f),
            "t.g.x\n");
}

TEST(NestedModuleInstancesRun, AnInstanceInADeeperNestedModuleIsExplicit) {
  SimFixture f;
  EXPECT_EQ(RunNested("  module B;\n    initial $display(\"%m\");\n"
                      "  endmodule\n  module N;\n    B x();\n  endmodule\n"
                      "  N n();\n",
                      f),
            "t.n.x\n");
}

TEST(NestedModuleInstancesRun, AnEmptyPortListIsImplicitlyInstantiated) {
  SimFixture f;
  EXPECT_EQ(RunNested("  module C();\n    initial $display(\"%m\");\n"
                      "  endmodule\n",
                      f),
            "t.C\n");
}

TEST(NestedModuleInstancesRun, AnUninstantiatedNonAnsiPortedModuleIsIgnored) {
  SimFixture f;
  EXPECT_EQ(RunNested("  module D(p);\n    input p;\n"
                      "    initial $display(\"%m\");\n  endmodule\n"
                      "  initial $display(\"t\");\n",
                      f),
            "t\n");
}

TEST(NestedModuleInstancesRun, AnUninstantiatedPortedModulesBodyIsNotChecked) {
  SimFixture f;
  EXPECT_EQ(RunNested("  module E(input p);\n    assign nosuch = p;\n"
                      "    initial $display(\"%m\");\n  endmodule\n"
                      "  initial $display(\"t\");\n",
                      f),
            "t\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NestedModuleInstancesRun,
     APortlessModuleInsideAnImplicitOneIsImplicitToo) {
  SimFixture f;
  EXPECT_EQ(RunNested("  module N;\n    module I;\n"
                      "      initial $display(\"%m\");\n    endmodule\n"
                      "  endmodule\n",
                      f),
            "t.N.I\n");
}

TEST(NestedModuleInstancesRun, ANonAnsiPortedNestedModuleConnects) {
  SimFixture f;
  EXPECT_EQ(RunNested("  module D(p);\n    input p;\n"
                      "    initial #1 $display(\"%b\", p);\n  endmodule\n"
                      "  wire w = 1;\n  D d(w);\n",
                      f),
            "1\n");
}

TEST(NestedModuleScopeRun, AnOuterTypedefTypesANestedDeclaration) {
  SimFixture f;
  EXPECT_EQ(RunNested("  typedef logic [5:0] T;\n  module n;\n    T x;\n"
                      "    initial $display(\"%0d\", $bits(x));\n"
                      "  endmodule\n",
                      f),
            "6\n");
}

TEST(NestedModuleScopeRun, AnOuterTaskIsCalledFromTheNestedModule) {
  SimFixture f;
  EXPECT_EQ(RunNested("  task hi;\n    $display(\"hi\");\n  endtask\n"
                      "  module n;\n    initial hi;\n  endmodule\n",
                      f),
            "hi\n");
}

TEST(NestedModuleScopeRun, ALocalNetHidesTheOuterNetOfItsName) {
  SimFixture f;
  EXPECT_EQ(RunNested("  wire w = 1;\n  module n;\n    wire w = 0;\n"
                      "    initial #1 $display(\"in %b\", w);\n"
                      "  endmodule\n  initial #2 $display(\"out %b\", w);\n",
                      f),
            "in 0\nout 1\n");
}

std::string NestedPropertyRun(const std::string& outer,
                              const std::string& inner, SimFixture& f) {
  return RunNested(
      "  logic clk2 = 0, b = 1;\n"
      "  initial repeat (4) #5 clk2 = ~clk2;\n" +
          outer + "  module n;\n" + inner +
          "    x1: assert property (q(posedge clk2))\n"
          "      $display(\"pass %0t\", $time);\n"
          "    else $display(\"fail %0t\", $time);\n"
          "  endmodule\n",
      f);
}

TEST(NestedModuleScopeRun, DISABLED_AnOuterInterfaceInstanceIsConnected) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc; int a = 4; endinterface\n"
                       "module one(ifc p); initial #1 $display(\"%0d\", p.a);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  ifc s();\n"
                       "  module n;\n"
                       "    one u(s);\n"
                       "  endmodule\n"
                       "  n i();\n"
                       "endmodule\n",
                       f),
            "4\n");
}

TEST(NestedModuleScopeRun, InstancesBelowTheNestedModuleAreReachedByPath) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc; int a = 4; endinterface\n"
                       "module sub; int a = 5; endmodule\n"
                       "module t;\n"
                       "  module n;\n"
                       "    initial #1 $display(\"%0d %0d\", s.a, m.a);\n"
                       "  endmodule\n"
                       "  n i();\n"
                       "  ifc s();\n"
                       "  sub m();\n"
                       "endmodule\n",
                       f),
            "4 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NestedModuleScopeRun, DISABLED_AnOuterPropertyIsUsableInTheNestedModule) {
  SimFixture f;
  EXPECT_EQ(NestedPropertyRun("  property q(e);\n    @(e) b;\n  endproperty\n",
                              "", f),
            "pass 5\npass 15\n");
}

TEST(NestedModuleScopeRun, AnInnerPropertyIsUsableInTheNestedModule) {
  SimFixture f;
  EXPECT_EQ(NestedPropertyRun(
                "", "    property q(e);\n      @(e) b;\n    endproperty\n", f),
            "pass 5\npass 15\n");
}

std::string Naming(const std::string& name, const std::string& inside = "") {
  return "  module " + name + ";\n    initial $display(\"%m\");\n" + inside +
         "  endmodule\n";
}

TEST(NestedModuleInstancesRun, AnInstanceInABlockNotSelectedIsNone) {
  SimFixture f;
  EXPECT_EQ(RunNested(Naming("B", "    int v = 7;\n") +
                          "  if (0) begin : g\n    B x();\n  end\n"
                          "  initial #1 $display(\"%0d\", B.v);\n",
                      f),
            "t.B\n7\n");
}

TEST(NestedModuleInstancesRun, AnInstanceInAnIgnoredModuleIsNone) {
  SimFixture f;
  EXPECT_EQ(RunNested(Naming("B") + "  module D(input p);\n    B x();\n"
                                    "  endmodule\n",
                      f),
            "t.B\n");
}

TEST(NestedModuleInstancesRun, AnInstanceInAnImplicitModuleIsExplicit) {
  SimFixture f;
  EXPECT_EQ(
      RunNested(Naming("B") + "  module N;\n    B x();\n  endmodule\n", f),
      "t.N.x\n");
}

TEST(NestedModuleInstancesRun, AnInstanceInANestedModulesBlockIsExplicit) {
  SimFixture f;
  EXPECT_EQ(RunNested(Naming("B") + "  module N;\n    if (1) begin : g\n"
                                    "      B x();\n    end\n  endmodule\n"
                                    "  N n();\n",
                      f),
            "t.n.g.x\n");
}

TEST(NestedModuleInstancesRun, AModuleInABlockInstantiatesAnother) {
  SimFixture f;
  EXPECT_EQ(RunNested(Naming("B") + "  module N;\n    B x();\n  endmodule\n"
                                    "  if (1) begin : g\n    N n();\n  end\n",
                      f),
            "t.g.n.x\n");
}

TEST(NestedModuleInstancesRun, AnImplicitModuleHoldsTheInstanceOfAnother) {
  SimFixture f;
  EXPECT_EQ(RunNested(Naming("B") + "  module N;\n    B x();\n  endmodule\n"
                                    "  if (0) begin : g\n    N n();\n  end\n",
                      f),
            "t.N.x\n");
}

TEST(NestedModuleInstancesRun, ADeeperModuleOfTheSameNameIsAnother) {
  const std::vector<std::string> kExpected{"t.B", "t.n.x"};
  EXPECT_EQ(
      SortedOutput("module t;\n" + Naming("B") + "  module N;\n" + Naming("B") +
                   "    B x();\n  endmodule\n  N n();\nendmodule\n"),
      kExpected);
}

TEST(NestedModuleInstancesRun, TwoNamingEachOtherInUnselectedBlocksRun) {
  const std::vector<std::string> kExpected{"t.A", "t.B"};
  EXPECT_EQ(SortedOutput(
                "module t;\n" +
                Naming("A", "    if (0) begin : g\n      B x();\n    end\n") +
                Naming("B", "    if (0) begin : g\n      A x();\n    end\n") +
                "endmodule\n"),
            kExpected);
}

TEST(NestedModuleInstancesRun, OneNamingItselfInAnUnselectedBlockRuns) {
  SimFixture f;
  EXPECT_EQ(
      RunNested(Naming("R", "    if (0) begin : g\n      R x();\n    end\n"),
                f),
      "t.R\n");
}

TEST(NestedModuleInstancesRun, AnArrayOfOthersIsNoInstance) {
  SimFixture f;
  EXPECT_EQ(RunNested(Naming("B") + "  module N;\n  endmodule\n"
                                    "  N n[1:0]();\n"
                                    "  if (0) begin : g\n    B x();\n  end\n",
                      f),
            "t.B\n");
}

TEST(NestedModuleInstancesRun, EachOuterInstanceDecidesForItself) {
  const std::vector<std::string> kExpected{"t.a.g.x", "t.b.B"};
  EXPECT_EQ(
      SortedOutput("module m #(parameter int P = 0);\n" + Naming("B") +
                   "  if (P) begin : g\n    B x();\n  end\n"
                   "endmodule\n"
                   "module t;\n  m #(1) a();\n  m #(0) b();\nendmodule\n"),
      kExpected);
}

TEST(NestedModuleInstancesRun, ABlockTakesTheNestedModuleBeforeATopLevelOne) {
  const std::vector<std::string> kExpected{"nested 1", "top 2"};
  EXPECT_EQ(SortedOutput("module c(input logic [7:0] p);\n"
                         "  initial #1 $display(\"top %0d\", p);\n"
                         "endmodule\n"
                         "module m;\n"
                         "  module c(input logic [7:0] p);\n"
                         "    initial #1 $display(\"nested %0d\", p);\n"
                         "  endmodule\n"
                         "  if (1) begin : g\n    c u(8'd1);\n  end\n"
                         "endmodule\n"
                         "module t;\n  m a();\n  c b(8'd2);\nendmodule\n"),
            kExpected);
}

TEST(NestedModuleScopeRun, ANestedModulesBlockDrivesAnOuterNet) {
  SimFixture f;
  EXPECT_EQ(RunNested("  wire w;\n  module n;\n    if (1) begin : g\n"
                      "      assign w = 1'b1;\n    end\n  endmodule\n"
                      "  initial #1 $display(\"%b\", w);\n",
                      f),
            "1\n");
}

TEST(DriversOfALaterInstance, TwoOfANestedModuleInABlockAreResolved) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  module mid;
    wire w;
  endmodule
  if (1) begin : g
    mid m();
    initial #1 $display("%b", m.w);
  end
  assign g.m.w = 1;
  assign g.m.w = 0;
endmodule
)",
                       f),
            "x\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(OuterVariableOfANestedModule, DISABLED_OneConnectedToAPortIsAssigned) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  logic x;
  module low(input logic i);
    initial #1 $display("%b", i);
  endmodule
  module mid;
    low l(x);
    initial x = 1;
  endmodule
  mid m();
endmodule
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(OuterVariableOfANestedModule, DISABLED_OneAtATerminalIsAssigned) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  logic x, q = 1;
  wire y;
  module mid;
    not n(y, x);
    always_comb x = q;
  endmodule
  mid m();
  initial #1 $display("%b %b", x, y);
endmodule
)",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
