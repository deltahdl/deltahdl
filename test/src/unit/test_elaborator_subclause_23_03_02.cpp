#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ModuleInstantiationElaboration, UnknownModuleNotResolved) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  logic x;\n"
      "  nonexistent u0(.a(x));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_EQ(mod->children.size(), 1);
  EXPECT_EQ(mod->children[0].resolved, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unknown module 'nonexistent'", 3, "23.3.2"));
}

TEST(ModuleInstantiationElaboration, ModuleWithChildInstanceElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child; endmodule\n"
      "module top;\n"
      "  child c1();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
  EXPECT_FALSE(design->top_modules[0]->children.empty());
}

TEST(ModuleInstantiationElaboration, NestedHierarchyTwoLevelsDeep) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module leaf; endmodule\n"
      "module mid;\n"
      "  leaf l1();\n"
      "endmodule\n"
      "module top;\n"
      "  mid m1();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(design->top_modules[0]->name, "top");
}

TEST(ModuleInstantiationElaboration, MultipleSameChildInstancesElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child; endmodule\n"
      "module top;\n"
      "  child c1();\n"
      "  child c2();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_GE(design->top_modules[0]->children.size(), 2u);
}

TEST(ModuleInstantiationElaboration, DiamondInstantiationElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module leaf; endmodule\n"
      "module mid1;\n"
      "  leaf l1();\n"
      "endmodule\n"
      "module mid2;\n"
      "  leaf l2();\n"
      "endmodule\n"
      "module top;\n"
      "  mid1 m1();\n"
      "  mid2 m2();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->children.size(), 2u);
}

TEST(ModuleInstantiation, TwoLevelHierarchyElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module sub(input logic a, output logic b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic x, y;\n"
      "  sub u0(.a(x), .b(y));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_FALSE(design->top_modules.empty());
  EXPECT_FALSE(design->top_modules[0]->children.empty());
}

TEST(ModuleInstantiationElaboration, ForwardDeclaredModuleResolves) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  child c0();\n"
      "endmodule\n"
      "module child; endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules.size(), 1u);
  ASSERT_EQ(design->top_modules[0]->children.size(), 1u);
  EXPECT_NE(design->top_modules[0]->children[0].resolved, nullptr);
  EXPECT_EQ(design->top_modules[0]->children[0].resolved->name, "child");
}

TEST(ModuleInstantiationElaboration, InstanceArrayElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child; endmodule\n"
      "module top;\n"
      "  child c0 [3:0] ();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_FALSE(design->top_modules[0]->children.empty());
}

TEST(ModuleInstantiationElaboration, PortConnectionsToPortlessModuleFail) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child; endmodule\n"
      "module top;\n"
      "  logic x;\n"
      "  child u0(.a(x));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules[0]->children.size(), 1u);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "port 'a' not found", 4, "23.3.2.2"));
}

TEST(ModuleInstantiationElaboration, EmptyParensOnPortlessModuleElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child; endmodule\n"
      "module top;\n"
      "  child u0();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules[0]->children.size(), 1u);
  EXPECT_NE(design->top_modules[0]->children[0].resolved, nullptr);
}

TEST(ModuleInstantiationElaboration, PortlessInstanceWithoutParensIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module child; endmodule\n"
      "module top;\n"
      "  child u0;\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "instantiation of module 'child' has no port "
                            "connection list",
                            3, "23.3.2"));
}

TEST(ModuleInstantiationElaboration, ModulePortTakesNoSequenceOrEventActual) {
  ElabFixture f;
  ElaborateSrc(
      "module m(input logic x);\n"
      "endmodule\n"
      "module top;\n"
      "  logic clk = 0, a = 1;\n"
      "  m u(posedge clk);\n"
      "  m u2(a ##1 a);\n"
      "  m u3(.x(a |-> a));\n"
      "  m u4(a);\n"
      "endmodule\n",
      f, "top");
  const char* const kMessage =
      "is an event expression, a sequence or a property, which only a "
      "checker's port takes";
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 5, "23.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 6, "23.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 7, "23.3.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kMessage, 8, "23.3.2"));
}

bool ErrorAtLineUnder(const ElabFixture& f, uint32_t line,
                      const char* subclause) {
  for (const auto& d : f.diag.Diagnostics()) {
    if (d.severity == DiagSeverity::kError && d.loc.line == line &&
        d.subclause == subclause) {
      return true;
    }
  }
  return false;
}

TEST(PortlessInstanceConnections,
     DISABLED_AConnectionToAPortlessModuleIsAnError) {
  for (const char* conn : {"x", ".*"}) {
    ElabFixture f;
    ElaborateSrc(std::string("module child;\nendmodule\nmodule t;\n  wire x;\n"
                             "  child u0(") +
                     conn + ");\nendmodule\n",
                 f, "t");
    EXPECT_TRUE(ErrorAtLineUnder(f, 5, "23.3.2")) << conn;
  }
}

TEST(PortlessInstanceConnections,
     EmptyParenthesesOnAPortlessModuleAreAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module child;\nendmodule\nmodule t;\n  child u0();\nendmodule\n", f,
      "t");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PortlessInstanceConnections, AnInstanceWithoutParenthesesIsAnError) {
  for (const char* child :
       {"module child(input a);\nendmodule\n", "module child;\nendmodule\n"}) {
    ElabFixture f;
    ElaborateSrcAllowingParseErrors(
        std::string(child) + "module t;\n  child u0;\nendmodule\n", f, "t");
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "instantiation of module 'child' has no port connection list", 4,
        "23.3.2"))
        << child;
  }
}

TEST(MixedConnectionStyles, OrderedAndImplicitNamedInOneInstanceIsAnError) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "module sub(input a, b);\nendmodule\nmodule t;\n  wire a, b;\n"
      "  sub u1(a, .b);\nendmodule\n",
      f, "t");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "ordered and named port connections cannot be mixed", 5, "23.3.2"));
}

TEST(UnknownInstance, AModuleNamedInAPackageIsReportedWithItsPackage) {
  ElabFixture f;
  ElaborateSrc(
      "package p; int x; endpackage\n"
      "module top;\n"
      "  p::nosuch u();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "unknown module 'p::nosuch'",
                            3, "23.3.2"));
}

TEST(UnknownInstance, AModuleNamedInASelectedGenerateBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module known; endmodule\n"
      "module top;\n"
      "  if (1) begin : g\n"
      "    nosuch u();\n"
      "    known k();\n"
      "  end\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "unknown module 'nosuch'", 4,
                            "23.3.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "unknown module 'known'", 5,
                             "23.3.2"));
}

TEST(InstanceOfAnUnknownModuleInABlock, ItAloneIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  initial #1 $display("ran");
  if (1) begin : g nothere u(); end initial g.u.o = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "unknown module 'nothere'", 3,
                            "23.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
