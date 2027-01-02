#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/lowerer.h"
#include "simulator/sim_context_types.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(InstanceScopeSimulation, ChildInitializerReadsOwnInstanceParameter) {
  SimFixture f;
  auto* q = RunAndFindVar(
      "module child #(parameter int P = 0);\n"
      "  int q = P;\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.P(7)) u1();\n"
      "endmodule\n",
      f, "u1.q");
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(q->value.ToUint64(), 7u);
}

TEST(InstanceScopeSimulation,
     TwoInstancesInitializeFromTheirOwnParameterOverride) {
  SimFixture f;
  auto* q1 = RunAndFindVar(
      "module child #(parameter int P = 0);\n"
      "  int q = P;\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.P(7)) u1();\n"
      "  child #(.P(9)) u2();\n"
      "endmodule\n",
      f, "u1.q");
  ASSERT_NE(q1, nullptr);
  auto* q2 = f.ctx.FindVariable("u2.q");
  ASSERT_NE(q2, nullptr);
  EXPECT_EQ(q1->value.ToUint64(), 7u);
  EXPECT_EQ(q2->value.ToUint64(), 9u);
}

TEST(InstanceScopeSimulation,
     ChildInitializerPrefersOwnDeclarationOverTopSameName) {
  SimFixture f;
  auto* b = RunAndFindVar(
      "module child;\n"
      "  logic [7:0] a = 8'hA5;\n"
      "  logic [7:0] b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] a = 8'h3C;\n"
      "  child u1();\n"
      "endmodule\n",
      f, "u1.b");
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(b->value.ToUint64(), 0xA5u);
}

TEST(InstanceScopeSimulation,
     ChildInitializerWithNoTopDeclarationReadsOwnVariable) {
  SimFixture f;
  auto* b = RunAndFindVar(
      "module child;\n"
      "  logic [7:0] a = 8'hA5;\n"
      "  logic [7:0] b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  child u1();\n"
      "endmodule\n",
      f, "u1.b");
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(b->value.ToUint64(), 0xA5u);
}

TEST(InstanceScopeSimulation, ChildEventInitializerAliasesOwnInstanceEvent) {
  SimFixture f;
  auto* e2 = RunAndFindVar(
      "module child;\n"
      "  event e1;\n"
      "  event e2 = e1;\n"
      "endmodule\n"
      "module top;\n"
      "  event e1;\n"
      "  child u1();\n"
      "endmodule\n",
      f, "u1.e2");
  ASSERT_NE(e2, nullptr);
  auto* e1 = f.ctx.FindVariable("u1.e1");
  ASSERT_NE(e1, nullptr);
  EXPECT_EQ(e2, e1);
}

TEST(InstanceScopeSimulation, ChildDynArrayNewCopiesFromOwnInstanceSource) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  int src[] = '{4, 5};\n"
      "  int dst[] = new[2](src);\n"
      "endmodule\n"
      "module top;\n"
      "  int src[] = '{1, 2};\n"
      "  child u1();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  auto* dst = f.ctx.FindQueue("u1.dst");
  ASSERT_NE(dst, nullptr);
  ASSERT_FALSE(dst->elements.empty());
  EXPECT_EQ(dst->elements[0].ToUint64(), 4u);
}

TEST(InstanceScopeSimulation,
     BareNameDoesNotReachTopVariableFromInsideInstance) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  int q = 7;\n"
      "endmodule\n"
      "module top;\n"
      "  int v = 3;\n"
      "  child u1();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  f.ctx.SetLoweringInstancePrefix("u1.");
  EXPECT_EQ(f.ctx.FindVariable("v"), nullptr);
}

TEST(InstanceScopeSimulation, LocalNameStillResolvesUnderInstancePrefix) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  int q = 7;\n"
      "endmodule\n"
      "module top;\n"
      "  int v = 3;\n"
      "  child u1();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  f.ctx.SetLoweringInstancePrefix("u1.");
  auto* q = f.ctx.FindVariable("q");
  ASSERT_NE(q, nullptr);
  EXPECT_EQ(q->value.ToUint64(), 7u);
}

TEST(InstanceScopeSimulation, HierarchicalNameStillClimbsPastModuleBoundary) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  int q = 7;\n"
      "endmodule\n"
      "module top;\n"
      "  int v = 3;\n"
      "  child u1();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  f.ctx.SetLoweringInstancePrefix("u1.");
  auto* v = f.ctx.FindVariable("top.v");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->value.ToUint64(), 3u);
}

TEST(InstanceScopeSimulation, BareParameterNameDoesNotReachTopParameter) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  int q = 7;\n"
      "endmodule\n"
      "module top;\n"
      "  parameter int P = 3;\n"
      "  child u1();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  f.ctx.SetLoweringInstancePrefix("u1.");
  EXPECT_EQ(f.ctx.FindVariable("P"), nullptr);
}

TEST(InstanceScopeSimulation, BlockLocalArrayShapeDoesNotOutliveItsBlock) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  logic got;\n"
      "  initial begin\n"
      "    a = 8'b1010_1010;\n"
      "    begin\n"
      "      int a [1:2];\n"
      "      a[1] = 5;\n"
      "    end\n"
      "    got = a[1];\n"
      "  end\n"
      "endmodule\n",
      f, "got");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(InstanceScopeSimulation, ArrayFormalShapeDoesNotOutliveTheCall) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] a;\n"
      "  logic got;\n"
      "  int src [1:2];\n"
      "  function int take(input int a [1:2]);\n"
      "    return a[1];\n"
      "  endfunction\n"
      "  initial begin\n"
      "    a = 8'b1010_1010;\n"
      "    src[1] = 4; src[2] = 5;\n"
      "    got = take(src);\n"
      "    got = a[1];\n"
      "  end\n"
      "endmodule\n",
      f, "got");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(InstanceScopeSimulation, FunctionBareNameDoesNotReachItsCallersLocal) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  int n = 7;\n"
                      "  int result;\n"
                      "  function automatic int read_n();\n"
                      "    return n;\n"
                      "  endfunction\n"
                      "  function automatic int caller();\n"
                      "    int n = 3;\n"
                      "    return read_n();\n"
                      "  endfunction\n"
                      "  initial result = caller();\n"
                      "endmodule\n",
                      "result"),
            7u);
}

TEST(InstanceScopeSimulation, StaticMethodBareStaticIsNotItsCallersLocal) {
  EXPECT_EQ(RunAndGet("class C;\n"
                      "  static C inst;\n"
                      "  int k = 4;\n"
                      "  static function void set(C c); inst = c; endfunction\n"
                      "  static function C get(); return inst; endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  function automatic int first();\n"
                      "    C inst;\n"
                      "    C c = new;\n"
                      "    C::set(c);\n"
                      "    return C::get() == null ? 1 : C::get().k;\n"
                      "  endfunction\n"
                      "  function automatic int second();\n"
                      "    return C::get() == null ? 1 : C::get().k;\n"
                      "  endfunction\n"
                      "  initial result = first() * 10 + second();\n"
                      "endmodule\n",
                      "result"),
            44u);
}

TEST(InstanceScopeSimulation, AnAssignmentToANameDeclaredNowhereIsSkipped) {
  SimFixture f;
  auto* done = RunAndFindVar(
      "module t;\n"
      "  int done = 0;\n"
      "  initial begin\n"
      "    nosuch = 1;\n"
      "    done = 1;\n"
      "  end\n"
      "endmodule\n",
      f, "done");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "undeclared identifier 'nosuch'", 4, "23.9"));
  ASSERT_NE(done, nullptr);
  EXPECT_EQ(done->value.ToUint64(), 1u);
}

TEST(ClassScopeStructureTypedefSim,
     AMemberNamedByTheClassTypedefTakesItsWidth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef logic [7:0] nib_t;\n"
                       "class Box;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed { nib_t x; logic y; } S;\n"
                       "  S s;\n"
                       "  function void show();\n"
                       "    s = 9'h1F5;\n"
                       "    $display(\"%0d %0d %0d\", $bits(s), s.x, s.y);\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  Box b;\n"
                       "  initial begin b = new; b.show(); end\n"
                       "endmodule\n",
                       f),
            "5 10 1\n");
}

TEST(ClassScopeStructureTypedefSim,
     AMemberNamedByTheClassTypedefAloneTakesItsWidth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Box;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed { nib_t x; logic y; } S;\n"
                       "  S s;\n"
                       "  function void show();\n"
                       "    s = 9'h1F5;\n"
                       "    $display(\"%0d %0d %0d\", $bits(s), s.x, s.y);\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  Box b;\n"
                       "  initial begin b = new; b.show(); end\n"
                       "endmodule\n",
                       f),
            "5 10 1\n");
}

TEST(ClassScopeStructureTypedefSim,
     AnInlineMemberTakesTheClassTypedefAndAPackageMemberItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [5:0] nib_t;\n"
                       "endpackage\n"
                       "typedef logic [7:0] nib_t;\n"
                       "class Box;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed {\n"
                       "    struct packed { nib_t a; } inner;\n"
                       "    p::nib_t z;\n"
                       "    logic y;\n"
                       "  } S;\n"
                       "  S s;\n"
                       "  function void show();\n"
                       "    s = {4'd10, 6'd51, 1'b1};\n"
                       "    $display(\"%0d %0d %0d %0d\", $bits(s), s.inner.a, "
                       "s.z, s.y);\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  Box b;\n"
                       "  initial begin b = new; b.show(); end\n"
                       "endmodule\n",
                       f),
            "11 10 51 1\n");
}

TEST(ClassScopeTypedefNameSim, ATypedefNamedByAnotherTypedefInScopeTakesIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  typedef logic [5:0] nib_t;\n"
                 "endpackage\n"
                 "typedef logic [7:0] nib_t;\n"
                 "class Base;\n"
                 "  typedef logic [2:0] tri_t;\n"
                 "endclass\n"
                 "class Box extends Base;\n"
                 "  typedef logic [3:0] nib_t;\n"
                 "  typedef nib_t pair_t;\n"
                 "  typedef p::nib_t pkg_t;\n"
                 "  typedef tri_t three_t;\n"
                 "endclass\n"
                 "module t;\n"
                 "  initial $display(\"%0d %0d %0d\", $bits(Box::pair_t), "
                 "$bits(Box::pkg_t), $bits(Box::three_t));\n"
                 "endmodule\n",
                 f),
      "4 6 3\n");
}

TEST(ClassScopeTypedefNameSim, ATypedefNamedByAnotherClassTypedefAloneTakesIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Box;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef nib_t pair_t;\n"
                       "endclass\n"
                       "module t;\n"
                       "  initial $display(\"%0d\", $bits(Box::pair_t));\n"
                       "endmodule\n",
                       f),
            "4\n");
}

TEST(PackageScopeStructureTypedefSim, AMemberNamedByThePackageTypedefTakesIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef class C;\n"
                       "  class C; endclass\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed { nib_t x; logic y; } S;\n"
                       "  typedef struct packed {\n"
                       "    struct packed { nib_t a; } inner;\n"
                       "    logic y;\n"
                       "  } T;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  typedef logic [7:0] nib_t;\n"
                       "  initial $display(\"%0d %0d\", $bits(p::S), "
                       "$bits(p::T));\n"
                       "endmodule\n",
                       f),
            "5 5\n");
}

TEST(PackageScopeStructureTypedefSim,
     AMemberNamedByThePackageTypedefAloneTakesIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed { nib_t x; logic y; } S;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  initial $display(\"%0d\", $bits(p::S));\n"
                       "endmodule\n",
                       f),
            "5\n");
}

TEST(ImportedStructureTypedefSim, ANamedImportKeepsThePackagesMemberType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed { nib_t x; logic y; } S;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  import p::S;\n"
                       "  typedef logic [7:0] nib_t;\n"
                       "  S s;\n"
                       "  initial $display(\"%0d\", $bits(s));\n"
                       "endmodule\n",
                       f),
            "5\n");
}

TEST(ImportedStructureTypedefSim, AWildcardImportKeepsThePackagesMemberType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed { nib_t x; logic y; } S;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  import p::*;\n"
                       "  typedef logic [7:0] nib_t;\n"
                       "  S s;\n"
                       "  initial $display(\"%0d\", $bits(s));\n"
                       "endmodule\n",
                       f),
            "5\n");
}

TEST(ImportedStructureTypedefSim, ANamedImportAloneKeepsThePackagesMemberType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed { nib_t x; logic y; } S;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  import p::S;\n"
                       "  S s;\n"
                       "  initial $display(\"%0d\", $bits(s));\n"
                       "endmodule\n",
                       f),
            "5\n");
}

TEST(ParameterizedClassStructureTypedefSim, AMemberTakesTheClassTypedef) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Box #(int W = 2);\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed { nib_t [W-1:0] x; logic y; } "
                       "S;\n"
                       "  S s;\n"
                       "  function void show();\n"
                       "    s = 9'h1A5;\n"
                       "    $display(\"%0d %0d %0d\", $bits(s), s.x, s.y);\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  Box #() b;\n"
                       "  initial begin b = new; b.show(); end\n"
                       "endmodule\n",
                       f),
            "9 210 1\n");
}

TEST(ParameterizedClassStructureTypedefSim,
     AMemberTakesTheClassTypedefOverTheUnits) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef logic [5:0] nib_t;\n"
                       "class Box #(int W = 2);\n"
                       "  typedef logic [7:0] byte_t;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "  typedef struct packed { nib_t [W-1:0] x; logic y; } "
                       "S;\n"
                       "  S s;\n"
                       "  function void show();\n"
                       "    s = 9'h1A5;\n"
                       "    $display(\"%0d %0d %0d\", $bits(s), s.x, s.y);\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  Box #() b;\n"
                       "  initial begin b = new; b.show(); end\n"
                       "endmodule\n",
                       f),
            "9 210 1\n");
}

TEST(ParameterizedClassStructureTypedefSim,
     AMemberTakesTheClassTypedefUnderEachSpecialization) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Box #(int W = 2);\n"
                       "  typedef logic [W-1:0] w_t;\n"
                       "  typedef struct packed { w_t x; logic y; } S;\n"
                       "  S s;\n"
                       "  function int width(); return $bits(s); endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  Box #(3) a;\n"
                       "  Box #(5) b;\n"
                       "  initial begin\n"
                       "    a = new; b = new;\n"
                       "    $display(\"%0d %0d\", a.width(), b.width());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4 6\n");
}

TEST(ParameterizedClassStructureTypedefSim, AMemberTakesAnInheritedTypedef) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class Base;\n"
                       "  int k;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "endclass\n"
                       "class Der #(int W = 2) extends Base;\n"
                       "  typedef struct packed { nib_t [W-1:0] x; logic y; } "
                       "S;\n"
                       "  S s;\n"
                       "  function int width(); return $bits(s); endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  Der #() d;\n"
                       "  initial begin d = new; $display(\"%0d\", d.width()); "
                       "end\n"
                       "endmodule\n",
                       f),
            "9\n");
}

TEST(ParameterizedClassStructureTypedefSim,
     AMemberNamedOutsideTheClassKeepsItsType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [2:0] t3;\n"
                       "endpackage\n"
                       "typedef logic [4:0] t5;\n"
                       "class Box #(int W = 2);\n"
                       "  typedef struct packed { p::t3 a; t5 b; logic [W-1:0] "
                       "c; } S;\n"
                       "  S s;\n"
                       "  function int width(); return $bits(s); endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  Box #() b;\n"
                       "  initial begin b = new; $display(\"%0d\", b.width()); "
                       "end\n"
                       "endmodule\n",
                       f),
            "10\n");
}

std::string TwoScopeDesign(const std::string& outside,
                           const std::string& items) {
  return outside +
         "module t;\n"
         "  logic clk = 0, te1 = 0, te2 = 0;\n"
         "  always #5 clk = ~clk;\n"
         "  initial begin\n"
         "    #12 te1 = 1;\n"
         "    #10 te1 = 0; te2 = 1;\n"
         "    #10 te2 = 0;\n"
         "    #40 $finish;\n"
         "  end\n" +
         items + "endmodule\n";
}

std::string Shown(const std::string& tag) {
  return "(te2, $display(\"" + tag + " at %0t\", $time))";
}

std::string AssertionScope(const std::string& head, const std::string& end,
                           const std::string& kind, const std::string& tag) {
  std::string decl =
      kind == "sequence"
          ? "  sequence s; @(posedge clk) te1 ##1 " + Shown(tag) +
                "; endsequence\n  c: cover property (s);\n"
          : "  property s; @(posedge clk) te1 ##1 " + Shown(tag) +
                "; endproperty\n  c: cover property (s);\n";
  return head + "\n" + decl + end + "\n";
}

void ExpectEachTagOnce(const std::string& out,
                       const std::vector<std::string>& tags) {
  for (const std::string& tag : tags) {
    std::string line = tag + " at 25\n";
    size_t count = 0;
    for (size_t at = out.find(line); at != std::string::npos;
         at = out.find(line, at + 1)) {
      ++count;
    }
    EXPECT_EQ(count, 1u) << tag << "\n" << out;
  }
}

TEST(ScopeRulesSimulation,
     DISABLED_LikeNamedSequencesAndPropertiesOfTwoDesignElementsKeepTheirOwn) {
  for (const char* kind : {"sequence", "property"}) {
    SCOPED_TRACE(kind);
    std::string ports = "(input logic clk, te1, te2);";
    std::string outside =
        AssertionScope("module a" + ports, "endmodule", kind, "a") +
        AssertionScope("module b" + ports, "endmodule", kind, "b") +
        AssertionScope("interface i" + ports, "endinterface", kind, "i") +
        AssertionScope("program p" + ports, "endprogram", kind, "p") +
        AssertionScope("checker k(logic clk, logic te1, logic te2);",
                       "endchecker", kind, "k");
    SimFixture f;
    std::string out = RunCapture(TwoScopeDesign(outside,
                                                "  a ua(clk, te1, te2);\n"
                                                "  b ub(clk, te1, te2);\n"
                                                "  i ui(clk, te1, te2);\n"
                                                "  p up(clk, te1, te2);\n"
                                                "  k uk(clk, te1, te2);\n"),
                                 f);
    ExpectEachTagOnce(out, {"a", "b", "i", "p", "k"});
  }
}

TEST(ScopeRulesSimulation,
     DISABLED_LikeNamedSequencesOfTwoGenerateBlocksAndTheirModuleKeepTheirOwn) {
  for (const char* kind : {"sequence", "property"}) {
    SCOPED_TRACE(kind);
    SimFixture f;
    std::string out = RunCapture(
        TwoScopeDesign(
            "", AssertionScope("  if (1) begin : g1", "  end", kind, "g1") +
                    AssertionScope("  if (1) begin : g2", "  end", kind, "g2") +
                    AssertionScope("", "", kind, "m")),
        f);
    ExpectEachTagOnce(out, {"g1", "g2", "m"});
  }
}

TEST(ScopeRulesSimulation, LikeNamedSequencesOfTwoModulesTriggerTheirOwn) {
  std::string ports = "(input logic clk, te1, te2);\n";
  SimFixture f;
  std::string out = RunCapture(
      TwoScopeDesign(
          "module a" + ports +
              "  sequence s; @(posedge clk) te1 ##1 te2; endsequence\n"
              "  initial begin wait (s.triggered);"
              " $display(\"a at %0t\", $time); end\n"
              "endmodule\n"
              "module b" +
              ports +
              "  sequence s; @(posedge clk) te1; endsequence\n"
              "  initial begin wait (s.triggered);"
              " $display(\"b at %0t\", $time); end\n"
              "endmodule\n",
          "  a ua(clk, te1, te2);\n  b ub(clk, te1, te2);\n"),
      f);
  EXPECT_NE(out.find("a at 25\n"), std::string::npos) << out;
  EXPECT_NE(out.find("b at 15\n"), std::string::npos) << out;
}

TEST(ScopeRulesSimulation, LikeNamedPropertiesOfTwoClassesKeepTheirOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n  class a;\n    int p = 1;\n  endclass\n"
                       "  class b;\n    int p = 2;\n  endclass\n"
                       "  a x;\n  b y;\n"
                       "  initial begin\n    x = new;\n    y = new;\n"
                       "    $display(\"%0d %0d\", x.p, y.p);\n  end\n"
                       "endmodule\n",
                       f),
            "1 2\n");
}

TEST(InstanceScopeSimulation, ABareCallInAChildRunsTheParentsFunction) {
  SimFixture f;
  auto* y = RunAndFindVar(
      "module child;\n  int y;\n  initial y = f(1);\nendmodule\n"
      "module parent;\n  function int f(int v); return v + 1; endfunction\n"
      "  child c();\nendmodule\n",
      f, "c.y");
  ASSERT_NE(y, nullptr);
  EXPECT_EQ(y->value.ToUint64(), 2u);
}

std::string ArrayShadowDesign(const std::string& decl, const std::string& init,
                              const std::string& fill,
                              const std::string& show) {
  return "module top;\n  " + decl + " = " + init +
         ";\n  initial begin\n    begin : b\n      " + decl + ";\n      " +
         fill + "\n      $display(\"in %0d\", " + show +
         ");\n    end\n    $display(\"%0d\", " + show +
         ");\n  end\n"
         "endmodule\n";
}

TEST(BlockArrayShadowing, ABlocksArrayLeavesTheModulesArrayAlone) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "module top;\n  int arr[3] = '{1, 2, 3};\n  initial begin\n"
                "    begin : b\n      int arr[3];\n"
                "      foreach (arr[i]) arr[i] = 9;\n"
                "      $display(\"in %0d %0d %0d\", arr[0], arr[1], arr[2]);\n"
                "    end\n"
                "    $display(\"%0d %0d %0d\", arr[0], arr[1], arr[2]);\n"
                "  end\nendmodule\n",
                f),
            "in 9 9 9\n1 2 3\n");
}

TEST(BlockArrayShadowing,
     TwoDimensionalAndStringArraysOfABlockLeaveTheModulesAlone) {
  {
    SimFixture f;
    EXPECT_EQ(RunCaptureAllTops(
                  ArrayShadowDesign(
                      "int arr[2][3]", "'{'{1, 2, 3}, '{4, 5, 6}}",
                      "foreach (arr[i, j]) arr[i][j] = 9;", "arr[1][2]"),
                  f),
              "in 9\n6\n");
  }
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                ArrayShadowDesign("string arr[3]", "'{\"a\", \"b\", \"c\"}",
                                  "foreach (arr[i]) arr[i] = \"z\";",
                                  "arr[1].len() + (arr[1] == \"b\")"),
                f),
            "in 1\n2\n");
}

TEST(BlockArrayShadowing, AStaticTasksBlockKeepsItsOwnArrayFromCallToCall) {
  SimFixture f;
  EXPECT_EQ(
      RunCaptureAllTops("module top;\n  int arr[3] = '{1, 2, 3};\n  task t;\n"
                        "    begin : b\n      int arr[3];\n"
                        "      arr[0] = arr[0] + 5;\n"
                        "      $display(\"%0d\", arr[0]);\n    end\n  endtask\n"
                        "  initial begin\n    t();\n    t();\n"
                        "    $display(\"%0d\", arr[0]);\n  end\nendmodule\n",
                        f),
      "5\n10\n1\n");
}

TEST(BlockArrayShadowing,
     ScopesThatDoNotEncloseOneAnotherKeepTheirArraysApart) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "module top;\n  function void f();\n    int arr[3];\n"
                "    arr[0] = 7;\n  endfunction\n  initial begin\n"
                "    begin : b1\n      int arr[3];\n      arr[0] = 1;\n"
                "      f();\n      $display(\"b1 %0d\", arr[0]);\n    end\n"
                "    begin : b2\n      int arr[3];\n"
                "      $display(\"b2 %0d\", arr[0]);\n    end\n  end\n"
                "endmodule\n",
                f),
            "b1 1\nb2 0\n");
}

TEST(BlockArrayShadowing, ABlocksArrayNothingEnclosingSharesWorks) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                "module top;\n  initial begin\n    begin : b\n"
                "      int arr[3];\n      foreach (arr[i]) arr[i] = 9;\n"
                "      $display(\"%0d %0d %0d\", arr[0], arr[1], arr[2]);\n"
                "    end\n  end\nendmodule\n",
                f),
            "9 9 9\n");
}

std::string InstanceNamedLikeADefinition(const char* kind, const char* end) {
  return std::string("module bar;\n  int x = 2;\nendmodule\n") + kind +
         " foo;\n  int x = 5;\n" + end +
         "\nmodule top;\n  bar foo();\n"
         "  initial #1 $display(\"%0d\", foo.x);\nendmodule\n";
}

TEST(PathHeadPrecedence, AnInstanceIsChosenOverALikeNamedModule) {
  SimFixture f;
  EXPECT_EQ(
      RunCaptureAllTops(InstanceNamedLikeADefinition("module", "endmodule"), f),
      "2\n");
}

TEST(PathHeadPrecedence, AnInstanceIsChosenOverALikeNamedInterface) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                InstanceNamedLikeADefinition("interface", "endinterface"), f),
            "2\n");
}

TEST(PathHeadPrecedence, DISABLED_AnInstanceIsChosenOverALikeNamedProgram) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                InstanceNamedLikeADefinition("program", "endprogram"), f),
            "2\n");
}

TEST(PathHeadPrecedence, AnInstanceIsChosenOverALikeNamedChecker) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(
                InstanceNamedLikeADefinition("checker", "endchecker"), f),
            "2\n");
}

TEST(ScopeRulesSim, AnOperatorWritesThePropertyThatHidesAModuleVariable) {
  SimFixture f;
  auto out = RunCapture(
      "module m;\n"
      "  int n = 100;\n"
      "  class C;\n"
      "    int n = 0;\n"
      "    function void run();\n"
      "      int k;\n"
      "      n++;\n"
      "      ++n;\n"
      "      k = (n += 5);\n"
      "      n += k;\n"
      "      n--;\n"
      "    endfunction\n"
      "    function int local_();\n"
      "      int n;\n"
      "      n = 40;\n"
      "      n++;\n"
      "      return (n += 1);\n"
      "    endfunction\n"
      "  endclass\n"
      "  C o = new;\n"
      "  int r;\n"
      "  initial begin\n"
      "    o.run();\n"
      "    r = o.local_();\n"
      "    n++;\n"
      "    n += 1;\n"
      "    $display(\"%0d %0d %0d\", o.n, r, n);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "13 42 102\n");
}

TEST(InstanceNamePrecedence, AnInstanceIsFoundBeforeTheModuleOfItsName) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module leaf;
  wire w;
  logic v;
endmodule
module low;
  assign l.w = 1;
  initial l.v = 1;
endmodule
module l;
  wire w;
  logic v;
  leaf l();
  low k();
  initial #1 $display("%b %b %b %b", w, v, l.w, l.v);
endmodule
module t;
  l m();
endmodule
)",
                       f),
            "z x 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
