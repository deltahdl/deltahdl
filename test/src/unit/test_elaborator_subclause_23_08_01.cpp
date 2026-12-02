#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "parser/ast_module.h"

using namespace delta;

namespace {

bool CuListHas(const RtlirDesign* design, std::string_view name) {
  for (const auto* item : design->cu_function_decls) {
    if ((item->kind == ModuleItemKind::kFunctionDecl ||
         item->kind == ModuleItemKind::kTaskDecl) &&
        item->name == name) {
      return true;
    }
  }
  return false;
}

TEST(TaskAndFunctionNameResolutionElaboration,
     CompilationUnitFunctionIsGatheredForResolution) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "function int cu_add(int a, int b);\n"
      "  return a + b;\n"
      "endfunction\n"
      "module m;\n"
      "  integer x;\n"
      "  initial x = cu_add(2, 3);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_TRUE(CuListHas(design, "cu_add"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     CompilationUnitTaskIsGatheredForResolution) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "task cu_tick;\n"
      "endtask\n"
      "module m;\n"
      "  initial cu_tick();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_TRUE(CuListHas(design, "cu_tick"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     ModuleLocalFunctionIsNotPlacedInCompilationUnitList) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function int local_f(int a);\n"
      "    return a;\n"
      "  endfunction\n"
      "  integer x;\n"
      "  initial x = local_f(1);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_FALSE(CuListHas(design, "local_f"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     TaskLookupSearchesEnclosingModulesNotInstances) {
  EXPECT_TRUE(
      ElabOk("module leaf;\n"
             "  initial t();\n"
             "endmodule\n"
             "module parent;\n"
             "  task t;\n"
             "  endtask\n"
             "  leaf l1();\n"
             "endmodule\n"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     FunctionLookupSearchesEnclosingModulesNotInstances) {
  EXPECT_TRUE(
      ElabOk("module leaf;\n"
             "  integer x;\n"
             "  initial x = f(1);\n"
             "endmodule\n"
             "module parent;\n"
             "  function int f(int y);\n"
             "    return y + 1;\n"
             "  endfunction\n"
             "  leaf l1();\n"
             "endmodule\n"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     TaskBodyCallsCompilationUnitFunction) {
  EXPECT_TRUE(
      ElabOk("function int f(int y);\n"
             "  return y + 1;\n"
             "endfunction\n"
             "module m;\n"
             "  task t;\n"
             "    int x;\n"
             "    x = f(1);\n"
             "  endtask\n"
             "  initial t();\n"
             "endmodule\n"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     CuScopeFunctionCalledFromGrandchildModule) {
  EXPECT_TRUE(
      ElabOk("function int cu_id(int a);\n"
             "  return a;\n"
             "endfunction\n"
             "module leaf;\n"
             "  integer x;\n"
             "  initial x = cu_id(7);\n"
             "endmodule\n"
             "module mid;\n"
             "  leaf l1();\n"
             "endmodule\n"
             "module top;\n"
             "  mid m1();\n"
             "endmodule\n"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     CompilationUnitFunctionCalledFromNamedBlock) {
  EXPECT_TRUE(
      ElabOk("function int cu_f(int a);\n"
             "  return a;\n"
             "endfunction\n"
             "module m;\n"
             "  integer x;\n"
             "  initial begin : blk\n"
             "    x = cu_f(9);\n"
             "  end\n"
             "endmodule\n"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     ForwardDefinedCompilationUnitFunctionIsGathered) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  integer x;\n"
      "  initial x = later_add(2, 3);\n"
      "endmodule\n"
      "function int later_add(int a, int b);\n"
      "  return a + b;\n"
      "endfunction\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_TRUE(CuListHas(design, "later_add"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     CompilationUnitListHoldsUnitFunctionDespiteModuleRedeclaration) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "function int f(int a);\n"
      "  return a + 100;\n"
      "endfunction\n"
      "module m;\n"
      "  function int f(int a);\n"
      "    return a;\n"
      "  endfunction\n"
      "  integer x;\n"
      "  initial x = f(1);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_TRUE(CuListHas(design, "f"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     ABareEnableFindsAnEnclosingModulesTask) {
  ElabFixture f;
  ElaborateSrc(
      "module leaf; initial t; endmodule\n"
      "module a; leaf l (); endmodule\n"
      "module b; leaf l (); endmodule\n"
      "module top; task t; endtask a ia (); b ib (); endmodule\n",
      f, "top");
  EXPECT_FALSE(f.has_errors);
}

TEST(TaskAndFunctionNameResolutionElaboration,
     ACallNamingNothingAnywhereIsUndeclared) {
  ElabFixture f;
  ElaborateSrc(
      "module leaf; initial nosuch(); endmodule\n"
      "module top; task t; endtask leaf l (); endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "undeclared identifier 'nosuch'", 1, "23.9"));
}

TEST(TaskAndFunctionNameResolutionElaboration,
     ACallFindsASubroutineInAParentGenerateBlockAroundTheInstance) {
  const std::string kLeaf =
      "module leaf;\n"
      "  initial begin\n    t;\n    t();\n    g();\n  end\n"
      "  task u;\n    t();\n    g();\n  endtask\n"
      "  function void f();\n    g();\n    fork t(); join_none\n"
      "  endfunction\n"
      "endmodule\n";
  const std::string kDecls =
      "    task t; endtask\n    function void g(); endfunction\n";
  const std::vector<std::string> kParents = {
      "module top;\n  if (1) begin : b\n" + kDecls +
          "    leaf l ();\n  end\nendmodule\n",
      "module top;\n  if (0) begin : a\n  end else begin : b\n" + kDecls +
          "    leaf l ();\n  end\nendmodule\n",
      "module top;\n  case (1)\n    0: begin : a\n    end\n"
      "    1: begin : b\n" +
          kDecls + "    leaf l ();\n    end\n  endcase\nendmodule\n",
      "module top;\n  for (genvar i = 0; i < 1; i++) begin : b\n" + kDecls +
          "    leaf l ();\n  end\nendmodule\n",
      "module top;\n  if (1) begin : b\n" + kDecls +
          "    if (1) begin : n\n      leaf l ();\n    end\n  end\n"
          "endmodule\n"};
  for (const std::string& parent : kParents) {
    ElabFixture f;
    ElaborateSrc(kLeaf + parent, f, "top");
    EXPECT_FALSE(f.diag.HasErrors()) << kLeaf + parent;
  }
}

TEST(TaskAndFunctionNameResolutionElaboration,
     ACallMissesASubroutineInAParentGenerateBlockBesideTheInstance) {
  ElabFixture f;
  ElaborateSrc(
      "module leaf;\n"
      "  initial t();\n"
      "  function void f();\n"
      "    g();\n"
      "  endfunction\n"
      "endmodule\n"
      "module top;\n"
      "  if (1) begin : a\n"
      "    task t; endtask\n"
      "    function void g(); endfunction\n"
      "  end\n"
      "  if (1) begin : b\n"
      "    leaf l ();\n"
      "  end\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undeclared identifier 't'",
                            2, "23.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undeclared identifier 'g'",
                            4, "23.9"));
}

}  // namespace
