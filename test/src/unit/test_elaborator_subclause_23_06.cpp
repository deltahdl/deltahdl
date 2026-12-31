#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"
#include "helpers_std_object_paths.h"

namespace {

TEST(HierarchicalNameElaboration, ModuleInstanceCreatesHierarchyBranch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  logic sig;\n"
      "endmodule\n"
      "module top;\n"
      "  child c1();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1u);
  EXPECT_EQ(mod->children[0].inst_name, "c1");
  EXPECT_NE(mod->children[0].resolved, nullptr);
}

TEST(HierarchicalNameElaboration, ArrayedInstanceCreatesHierarchyBranch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  logic sig;\n"
      "endmodule\n"
      "module top;\n"
      "  child c [3:0] ();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_FALSE(mod->children.empty());
}

TEST(HierarchicalNameElaboration, MultiLevelHierarchyBranches) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module leaf;\n"
      "  logic data;\n"
      "endmodule\n"
      "module mid;\n"
      "  leaf l1();\n"
      "endmodule\n"
      "module top;\n"
      "  mid m1();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1u);
  EXPECT_EQ(mod->children[0].inst_name, "m1");
  auto* mid = mod->children[0].resolved;
  ASSERT_NE(mid, nullptr);
  ASSERT_EQ(mid->children.size(), 1u);
  EXPECT_EQ(mid->children[0].inst_name, "l1");
}

TEST(HierarchicalNameElaboration, TaskCreatesHierarchyBranch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  task my_task;\n"
      "    logic local_var;\n"
      "  endtask\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(HierarchicalNameElaboration, FunctionCreatesHierarchyBranch) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function int my_func(int x);\n"
      "    return x + 1;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(HierarchicalNameElaboration, SameNameInDifferentScopesAllowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child;\n"
      "  logic data;\n"
      "endmodule\n"
      "module top;\n"
      "  logic data;\n"
      "  child c1();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(HierarchicalNameElaboration,
     AutomaticTaskVarInaccessibleByHierarchicalRef) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task automatic my_task;\n"
      "    logic local_var;\n"
      "    local_var = 1;\n"
      "  endtask\n"
      "  logic x;\n"
      "  assign x = m.my_task.local_var;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "hierarchical reference to object in automatic task is not permitted", 7,
      "13.3.1"));
}

TEST(HierarchicalNameElaboration,
     AutomaticFuncVarInaccessibleByHierarchicalRef) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  function automatic int my_func(int a);\n"
      "    int tmp;\n"
      "    tmp = a + 1;\n"
      "    return tmp;\n"
      "  endfunction\n"
      "  logic [31:0] x;\n"
      "  assign x = m.my_func.tmp;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference to object in automatic "
                            "function is not permitted",
                            8, "13.4.2"));
}

TEST(HierarchicalNameElaboration, HierarchicalReferenceIntoCheckerProhibited) {
  ElabFixture f;
  ElaborateSrc(
      "checker my_chk;\n"
      "  logic captured;\n"
      "endchecker\n"
      "module m;\n"
      "  my_chk chk_inst();\n"
      "  logic x;\n"
      "  assign x = chk_inst.captured;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference into a checker is not "
                            "permitted",
                            7, "23.6"));
}

TEST(HierarchicalNameElaboration, NamedBeginEndBlockCreatesBranch) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  initial begin : blk\n"
             "    logic [7:0] x;\n"
             "    x = 8'h11;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(HierarchicalNameElaboration, NamedForkJoinBlockCreatesBranch) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  initial fork : blk\n"
             "    logic [7:0] x;\n"
             "  join\n"
             "endmodule\n"));
}

TEST(HierarchicalNameElaboration, NestedNamedBlocksCreateNestedBranches) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  initial begin : outer\n"
             "    begin : inner\n"
             "      logic [7:0] x;\n"
             "      x = 8'h22;\n"
             "    end\n"
             "  end\n"
             "endmodule\n"));
}

TEST(HierarchicalNameElaboration, NamedAssertionActionBlockCreatesBranch) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  logic a;\n"
             "  initial begin\n"
             "    assert (a)\n"
             "      else begin : fail_blk\n"
             "        $display(\"a low\");\n"
             "      end\n"
             "  end\n"
             "endmodule\n"));
}

TEST(HierarchicalNameElaboration, NamedGenerateBlockCreatesBranch) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  for (genvar i = 0; i < 2; i = i + 1) begin : g\n"
             "    logic v;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(HierarchicalNameElaboration, UnnamedGenerateBlockCreatesBranch) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  if (1) begin\n"
             "    logic v;\n"
             "    initial v = 1'b1;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(HierarchicalNameElaboration, InstanceSelectOutOfRangeError) {
  ElabFixture f;
  ElaborateSrc(
      "module child;\n"
      "  logic sig;\n"
      "endmodule\n"
      "module top;\n"
      "  child c [3:0] ();\n"
      "  logic x;\n"
      "  assign x = c[5].sig;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "instance select [5] is out of range for instance array 'c' [3:0]", 7,
      "23.6"));
}

TEST(HierarchicalNameElaboration, InstanceArrayRefMissingSelectError) {
  ElabFixture f;
  ElaborateSrc(
      "module child;\n"
      "  logic sig;\n"
      "endmodule\n"
      "module top;\n"
      "  child c [3:0] ();\n"
      "  logic x;\n"
      "  assign x = c.sig;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference to instance array 'c' "
                            "requires an instance select",
                            7, "23.6"));
}

TEST(HierarchicalNameElaboration, InstanceSelectInRangeElaboratesOk) {
  EXPECT_TRUE(
      ElabOk("module child;\n"
             "  logic sig;\n"
             "endmodule\n"
             "module top;\n"
             "  child c [3:0] ();\n"
             "  logic x;\n"
             "  assign x = c[2].sig;\n"
             "endmodule\n"));
}

TEST(HierarchicalNameElaboration, InstanceSelectViaParameterInRangeOk) {
  EXPECT_TRUE(
      ElabOk("module child;\n"
             "  logic sig;\n"
             "endmodule\n"
             "module top;\n"
             "  parameter P = 2;\n"
             "  child c [3:0] ();\n"
             "  logic x;\n"
             "  assign x = c[P].sig;\n"
             "endmodule\n"));
}

TEST(HierarchicalNameElaboration, InstanceSelectViaParameterOutOfRangeError) {
  ElabFixture f;
  ElaborateSrc(
      "module child;\n"
      "  logic sig;\n"
      "endmodule\n"
      "module top;\n"
      "  parameter P = 5;\n"
      "  child c [3:0] ();\n"
      "  logic x;\n"
      "  assign x = c[P].sig;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "instance select [5] is out of range for instance array 'c' [3:0]", 8,
      "23.6"));
}

TEST(HierarchicalNameElaboration,
     InstanceSelectViaConstantExpressionOutOfRangeError) {
  ElabFixture f;
  ElaborateSrc(
      "module child;\n"
      "  logic sig;\n"
      "endmodule\n"
      "module top;\n"
      "  child c [3:0] ();\n"
      "  logic x;\n"
      "  assign x = c[2 + 3].sig;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "instance select [5] is out of range for instance array 'c' [3:0]", 7,
      "23.6"));
}

TEST(HierarchicalNameElaboration,
     UnresolvedMemberInARandsequenceCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module sub; endmodule\n"
      "module top;\n"
      "  int y;\n"
      "  sub u();\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { y = u.nonexistent; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference 'u.nonexistent' is "
                            "unresolved: 'nonexistent' is not declared in "
                            "module 'sub'",
                            7, "23.6"));
}

TEST(HierarchicalNameElaboration,
     UnresolvedMemberInARandsequenceWeightCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module sub; endmodule\n"
      "module top;\n"
      "  int y;\n"
      "  sub u();\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : alt := 1 { y = u.nonexistent; };\n"
      "      alt : { ; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference 'u.nonexistent' is "
                            "unresolved: 'nonexistent' is not declared in "
                            "module 'sub'",
                            7, "23.6"));
}

TEST(HierarchicalNameElaboration,
     InstanceArrayRefMissingSelectInARandsequenceCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module child;\n"
      "  logic sig;\n"
      "endmodule\n"
      "module top;\n"
      "  child c [3:0] ();\n"
      "  logic x;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { x = c.sig; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference to instance array 'c' "
                            "requires an instance select",
                            9, "23.6"));
}

TEST(HierarchicalNameElaboration,
     InstanceArrayRefMissingSelectInARandsequenceWeightCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module child;\n"
      "  logic sig;\n"
      "endmodule\n"
      "module top;\n"
      "  child c [3:0] ();\n"
      "  logic x;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : alt := 1 { x = c.sig; };\n"
      "      alt : { ; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference to instance array 'c' "
                            "requires an instance select",
                            9, "23.6"));
}

TEST(HierarchicalNameElaboration,
     CheckerRefInAnAssertionPassStatementIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "checker cap_chk;\n"
      "  logic captured;\n"
      "endchecker\n"
      "module m;\n"
      "  cap_chk cap_inst();\n"
      "  logic x;\n"
      "  logic ok;\n"
      "  initial assert (ok) x = cap_inst.captured;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference into a checker is not "
                            "permitted",
                            8, "23.6"));
}

TEST(HierarchicalNameElaboration,
     CheckerRefInAnAssertionFailStatementIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "checker flag_chk;\n"
      "  logic flagged;\n"
      "endchecker\n"
      "module m;\n"
      "  flag_chk flag_inst();\n"
      "  logic y;\n"
      "  logic armed;\n"
      "  initial assert (armed) else y = flag_inst.flagged;\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference into a checker is not "
                            "permitted",
                            8, "23.6"));
}

TEST(HierarchicalNameElaboration, CheckerRefInARandcaseItemIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "checker pick_chk;\n"
      "  logic chosen;\n"
      "endchecker\n"
      "module m;\n"
      "  pick_chk pick_inst();\n"
      "  logic z;\n"
      "  initial randcase 1: z = pick_inst.chosen; endcase\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference into a checker is not "
                            "permitted",
                            7, "23.6"));
}

TEST(HierarchicalNameElaboration,
     CheckerRefInARandsequenceCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "checker samp_chk;\n"
      "  logic sampled;\n"
      "endchecker\n"
      "module m;\n"
      "  samp_chk samp_inst();\n"
      "  logic w;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { w = samp_inst.sampled; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference into a checker is not "
                            "permitted",
                            9, "23.6"));
}

TEST(HierarchicalNameElaboration,
     ABlockLocalOfACheckerInstanceNameIsNotAHierRefIntoTheChecker) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "checker my_chk;\n"
      "  logic captured;\n"
      "endchecker\n"
      "module m;\n"
      "  my_chk chk_inst();\n"
      "  typedef struct { int a; } s_t;\n"
      "  int q;\n"
      "  initial begin\n"
      "    s_t chk_inst;\n"
      "    q = chk_inst.a;\n"
      "  end\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(HierarchicalNameElaboration,
     ACheckerRefInABlockWithNoShadowingDeclarationIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "checker my_chk;\n"
      "  logic captured;\n"
      "endchecker\n"
      "module m;\n"
      "  my_chk chk_inst();\n"
      "  int q;\n"
      "  initial begin\n"
      "    q = chk_inst.captured;\n"
      "  end\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference into a checker is not "
                            "permitted",
                            8, "23.6"));
}

TEST(HierarchicalNameElaboration, AssertionScopesTakeModuleLevelNames) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  logic clk = 0, a = 0, b = 0;\n"
      "  assert property (@(posedge clk) a |-> b) else begin : B3\n"
      "    static bit d;\n"
      "  end\n"
      "  initial begin : B3\n"
      "  end\n"
      "  A1: assert property (@(posedge clk) a);\n"
      "  logic A1;\n"
      "  A2: assert property (@(posedge clk) a) else begin : B4\n"
      "  end\n"
      "  initial begin : B4\n"
      "  end\n"
      "  cover property (@(posedge clk) a) begin : B5\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 'B3'", 3, "23.9"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "redeclaration of 'A1'", 8, "23.9"));
  for (uint32_t line : {10u, 12u, 14u}) {
    EXPECT_FALSE(
        ReportedError(f.diag.Diagnostics(), "redeclaration", line, "23.9"))
        << line;
  }
}

TEST(HierarchicalNameElaboration, InstanceSelectNotConstantIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module leaf; logic v; endmodule\n"
      "module top;\n"
      "  parameter int P = 1;\n"
      "  leaf u [0:3] ();\n"
      "  leaf s ();\n"
      "  for (genvar g = 0; g < 4; g++) begin : blk\n"
      "    logic w;\n"
      "  end\n"
      "  int i;\n"
      "  logic x;\n"
      "  initial begin\n"
      "    x = u[i].v;\n"
      "    x = blk[i].w;\n"
      "    x = u[P + 1].v;\n"
      "    x = blk[3].w;\n"
      "    x = s.v;\n"
      "  end\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "instance select of 'u' is not a constant "
                            "expression",
                            12, "23.6"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "instance select of 'blk' is not a constant "
                            "expression",
                            13, "23.6"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(HierarchicalNameElaboration, InstanceSelectRangeIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module leaf; logic v; endmodule\n"
      "module top;\n"
      "  leaf u [0:3] ();\n"
      "  for (genvar g = 0; g < 4; g++) begin : blk\n"
      "    logic w;\n"
      "  end\n"
      "  logic x;\n"
      "  initial begin\n"
      "    x = u[5:4].v;\n"
      "    x = u[0+:2].v;\n"
      "    x = blk[3-:2].w;\n"
      "    x = u[1].v;\n"
      "  end\n"
      "endmodule\n",
      f, "top");
  for (uint32_t line : {9u, 10u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "instance select of 'u' is a range; an instance "
                              "select names one instance",
                              line, "23.6"))
        << line;
  }
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "instance select of 'blk' is a range; an instance "
                            "select names one instance",
                            11, "23.6"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(HierarchicalNameElaboration, InstanceSelectNamesBlockLocalParam) {
  ElabFixture f;
  ElaborateSrc(
      "module leaf; logic v; endmodule\n"
      "module top;\n"
      "  leaf u [0:3] ();\n"
      "  for (genvar g = 0; g < 4; g++) begin : blk\n"
      "    logic w;\n"
      "  end\n"
      "  int K;\n"
      "  logic x;\n"
      "  initial begin\n"
      "    begin\n"
      "      localparam int K = 1;\n"
      "      localparam int L = 7;\n"
      "      x = u[K].v;\n"
      "      x = blk[K].w;\n"
      "      x = u[L].v;\n"
      "    end\n"
      "    x = u[K].v;\n"
      "  end\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "instance select [7] is out of range for instance array 'u' [3:0]", 15,
      "23.6"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "instance select of 'u' is not a constant "
                            "expression",
                            17, "23.6"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

bool ErrorAtLineUnder(const DiagnosticView& diags, uint32_t line,
                      std::string_view subclause) {
  return diags.Any([&](const Diagnostic& diag) {
    return diag.severity == DiagSeverity::kError && diag.loc.line == line &&
           diag.subclause == subclause;
  });
}

std::string LoopBlockRead(const std::string& name) {
  return "module t;\n"
         "  for (genvar i = 0; i < 4; i++) begin : blk\n"
         "    int w = i;\n  end\n"
         "  int r;\n  initial r = " +
         name + ";\nendmodule\n";
}

TEST(InstanceSelectRules, DISABLED_ALoopBlockNameNeedsASelectMidPath) {
  ElabFixture f;
  ElaborateSrc(LoopBlockRead("blk.w"), f);
  EXPECT_TRUE(ErrorAtLineUnder(f.diag.Diagnostics(), 6, "23.6"));
}

TEST(InstanceSelectRules, DISABLED_ALoopBlockSelectOutOfRangeIsReported) {
  ElabFixture f;
  ElaborateSrc(LoopBlockRead("blk[5].w"), f);
  EXPECT_TRUE(ErrorAtLineUnder(f.diag.Diagnostics(), 6, "23.6"));
}

TEST(InstanceSelectRules, ALoopBlockSelectInRangeIsAccepted) {
  EXPECT_TRUE(ElabOk(LoopBlockRead("blk[3].w")));
}

std::string TwoDimensionalArrayRead(const std::string& name) {
  return "module leaf;\n  int v;\nendmodule\n"
         "module t;\n  leaf u [0:3][0:3] ();\n"
         "  int r;\n  initial r = " +
         name + ";\nendmodule\n";
}

TEST(InstanceSelectRules, DISABLED_ASecondIndexOutOfRangeIsReported) {
  ElabFixture f;
  ElaborateSrc(TwoDimensionalArrayRead("u[1][5].v"), f);
  EXPECT_TRUE(ErrorAtLineUnder(f.diag.Diagnostics(), 6, "23.6"));
}

TEST(InstanceSelectRules, DISABLED_TooFewSelectsOnATwoDimensionalArray) {
  ElabFixture f;
  ElaborateSrc(TwoDimensionalArrayRead("u[1].v"), f);
  EXPECT_TRUE(ErrorAtLineUnder(f.diag.Diagnostics(), 6, "23.6"));
}

TEST(InstanceSelectRules, BothIndicesInRangeAreAccepted) {
  EXPECT_TRUE(ElabOk(TwoDimensionalArrayRead("u[1][2].v")));
}

TEST(StdObjectPaths, AGenerateBlockHoldsThem) {
  ExpectStdObjectsJudged(
      "module top;\n  if (1) begin : g\n    {objects}\n  end\n"
      "  initial begin {use} end\nendmodule\n",
      "g.");
  ExpectStdObjectsJudged(
      "module top;\n  if (1) begin : g\n    if (1) begin : h\n"
      "      {objects}\n    end\n  end\n  initial begin {use} end\n"
      "endmodule\n",
      "g.h.");
  ExpectStdObjectsJudged(
      "module top;\n  for (genvar i = 0; i < 2; i++) begin : g\n"
      "    {objects}\n  end\n  initial begin {use} end\nendmodule\n",
      "g[1].");
}

TEST(StdObjectPaths, ANamedBlockHoldsThem) {
  for (const std::string kBlock :
       {"  initial begin : b\n    {statics}\n  end\n",
        "  initial fork : b\n    {statics}\n  join\n",
        "  initial begin\n    begin : b\n      {statics}\n    end\n  end\n",
        "  initial if (c != null) begin : b\n    {statics}\n  end\n",
        "  assert property (@(posedge k) k) else begin : b\n"
        "    {statics}\n  end\n",
        "  assert property (@(posedge k) k) begin : b\n"
        "    {statics}\n  end\n"}) {
    ExpectStdObjectsJudged("module top;\n  logic k;\n" + kBlock +
                               "  initial begin {use} end\nendmodule\n",
                           "b.");
  }
  ExpectStdObjectsJudged(
      "module top;\n  initial begin : a\n    begin : b\n      {statics}\n"
      "    end\n  end\n  initial begin {use} end\nendmodule\n",
      "a.b.");
  ExpectStdObjectsJudged(
      "module top;\n  initial A1: assert (c != null) else begin : b\n"
      "    {statics}\n  end\n  initial begin {use} end\nendmodule\n",
      "A1.b.");
}

TEST(StdObjectPaths, ANamedBlockIsNamedFromWithinAndBeside) {
  ExpectStdObjectsJudged(
      "module top;\n  initial begin : b\n    {statics}\n    {use}\n  end\n"
      "endmodule\n",
      "b.");
  ExpectStdObjectsJudged(
      "module top;\n  initial begin : a\n    begin : b\n      {statics}\n"
      "    end\n    {use}\n  end\nendmodule\n",
      "b.");
  ExpectStdObjectsJudged(
      "class K;\n  task run;\n    begin : b\n      {statics}\n    end\n"
      "    {use}\n  endtask\nendclass\nmodule top;\nendmodule\n",
      "b.");
}

TEST(StdObjectPaths, ABlockOfALoopThatDeclaresItsVariableHasNoName) {
  const std::string kDesign =
      "module top;\n  initial for (int i = 0; i < 2; i++) begin : b\n"
      "    {statics}\n  end\n  int q [2];\n"
      "  initial foreach (q[i]) begin : d\n    static mailbox s;\n  end\n"
      "  initial begin {use} end\nendmodule\n";
  const std::string kUse = "b.s.put(1, 2);";
  const std::string kSource = StdObjectsHeldBy(kDesign, kUse);
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kSemaphorePutGivenTwo,
                             LineHolding(kSource, kUse), "G.3"));
}

TEST(StdObjectPaths, ATaskOrAFunctionHoldsThem) {
  for (const std::string kSubroutine :
       {"  task t;\n    {statics}\n  endtask\n",
        "  function void t;\n    {statics}\n  endfunction\n",
        "  function int t;\n    {statics}\n    return 1;\n  endfunction\n"}) {
    ExpectStdObjectsJudged("module top;\n" + kSubroutine +
                               "  initial begin {use} end\nendmodule\n",
                           "t.");
  }
  ExpectStdObjectsJudged(
      "module top;\n  task t;\n    begin : b\n      {statics}\n    end\n"
      "  endtask\n  initial begin {use} end\nendmodule\n",
      "t.b.");
  ExpectStdObjectsJudged(
      "module top;\n  task t;\n    {statics}\n    begin : b\n      {use}\n"
      "    end\n  endtask\nendmodule\n",
      "t.");
}

TEST(StdObjectPaths, ATopLevelModuleStartsThePath) {
  const std::string kDesign =
      "module top;\n  {objects}\n  initial begin {use} end\nendmodule\n";
  ExpectStdObjectsJudged(kDesign, "top.");
  ExpectStdObjectsJudged(kDesign, "$root.top.");
  ExpectStdObjectsJudged(
      "class K;\n  static task run;\n    {use}\n  endtask\nendclass\n"
      "module top;\n  {objects}\nendmodule\n",
      "top.");
}

TEST(StdObjectPaths, ABlockBelowAnInstanceHoldsThem) {
  const std::string kLeaf =
      "module leaf;\n  if (1) begin : g\n    {objects}\n  end\nendmodule\n";
  ExpectStdObjectsJudged(kLeaf +
                             "module top;\n  leaf i ();\n"
                             "  initial begin {use} end\nendmodule\n",
                         "i.g.");
  ExpectStdObjectsJudged(kLeaf +
                             "module top;\n  leaf i [2] ();\n"
                             "  initial begin {use} end\nendmodule\n",
                         "i[1].g.");
  ExpectStdObjectsJudged(kLeaf +
                             "module top;\n  leaf i ();\n"
                             "  initial begin {use} end\nendmodule\n",
                         "$root.top.i.g.");
}

TEST(StdObjectPaths, APropertyOfAnObjectSoNamedIsJudged) {
  ExpectStdObjectsJudged(
      "class K;\n  {objects}\nendclass\nmodule top;\n"
      "  if (1) begin : g\n    K k = new;\n  end\n"
      "  initial begin {use} end\nendmodule\n",
      "g.k.");
}

TEST(StdObjectPaths, AnActualSoNamedIsHeldAgainstItsFormal) {
  const std::string kDesign =
      "module top;\n  {objects}\n  if (1) begin : g\n    C k = new;\n"
      "    U u = new;\n  end\n  initial begin {use} end\nendmodule\n";
  ExpectStdReport(kDesign, "w = new(g.u);",
                  "actual for 'referent' of constructor of class "
                  "'weak_reference' is not assignment compatible with class "
                  "'C'",
                  "13.5");
  EXPECT_TRUE(ElabOk(StdObjectsHeldBy(kDesign, "w = new(g.k);")));
}

TEST(StdObjectPaths, ABlockOfAnOutOfBlockMethodIsNoBlockOfTheModule) {
  EXPECT_TRUE(ElabOk(StdObjectsHeldBy(
      "module top;\n  class K;\n    extern task run;\n  endclass\n"
      "  task K::run;\n    begin : b\n      static mailbox #(int) s;\n"
      "    end\n  endtask\n  initial begin : b\n    {statics}\n  end\n"
      "  initial begin {use} end\nendmodule\n",
      "b.s.put(1);")));
}

TEST(StdObjectPaths, AnUnresolvedInstanceHoldsNothingToJudge) {
  const std::string kMid = "module mid;\n  absent i ();\nendmodule\n";
  const std::string kUse = "  initial begin {use} end\nendmodule\n";
  const std::string kBelowMid = kMid + "module top;\n  mid m ();\n" + kUse;
  for (const std::string& source :
       {StdObjectsHeldBy("module top;\n  absent i ();\n" + kUse, "i.w = new;"),
        StdObjectsHeldBy(kBelowMid, "m.i.w = new;")}) {
    ElabFixture f;
    ElaborateSrc(source, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "unknown module 'absent'",
                              LineHolding(source, "absent i"), "23.3.2"))
        << source;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << source;
  }
}

TEST(HierarchicalNameElaboration,
     ABlockLocalNamedLikeAnInstanceIsNoPathIntoItsModule) {
  EXPECT_TRUE(
      ElabOk("module c;\n"
             "  class C; endclass\n"
             "endmodule\n"
             "module m;\n"
             "  c u();\n"
             "  typedef struct { int C; } s_t;\n"
             "  int y;\n"
             "  initial begin\n"
             "    s_t u;\n"
             "    u.C = 1;\n"
             "    y = u.C;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(HierarchicalNameElaboration, ABlockACaseGenerateSelectsIsPartOfAPath) {
  EXPECT_TRUE(
      ElabOk("module c #(parameter int P = 1);\n"
             "  case (P)\n"
             "    1: begin : g\n"
             "      int b = 5;\n"
             "    end\n"
             "    default: begin : h\n"
             "    end\n"
             "  endcase\n"
             "endmodule\n"
             "module m;\n"
             "  c u();\n"
             "  int y;\n"
             "  initial y = u.g.b;\n"
             "endmodule\n"));
}

TEST(InstanceSelectRules, AConstantFunctionSelectsAndZeroIsBelowTheRange) {
  ElabFixture f;
  ElaborateSrc(
      "module c; int a; endmodule\n"
      "module m;\n"
      "  function int pick();\n"
      "    bit [1:0] r;\n"
      "    r[0] = 1'b1;\n"
      "    return r;\n"
      "  endfunction\n"
      "  c u [3:1] ();\n"
      "  int y;\n"
      "  initial begin\n"
      "    y = u[pick()].a;\n"
      "    y = u[0].a;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "instance select [0] is out of range for instance array 'u' [3:1]", 12,
      "23.6"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
