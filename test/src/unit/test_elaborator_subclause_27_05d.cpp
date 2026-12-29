#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>

#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_config_unit.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "parser/ast_module.h"

using namespace delta;

namespace {

constexpr const char* kPlainMessage = "'a' instantiates itself without end";
constexpr const char* kBoundMessage =
    "'a' instantiates itself and does not end within 16 levels of hierarchy";

struct Circle {
  const char* source;
  uint32_t line;
  const char* name;
};

constexpr Circle kPlainCircles[] = {
    {"module a;\n  a u();\nendmodule\nmodule top;\n  a u();\nendmodule\n", 2,
     "'a'"},
    {"module a;\n  b u();\nendmodule\nmodule b;\n  a u();\nendmodule\n"
     "module top;\n  a u();\nendmodule\n",
     5, "'a'"},
    {"module top;\n  module a;\n    a u();\n  endmodule\n  a u();\n"
     "endmodule\n",
     3, "'a'"},
    {"module a;\n  module n;\n    a u();\n  endmodule\nendmodule\n"
     "module top;\n  a u();\nendmodule\n",
     3, "'a'"},
    {"interface a;\n  a u();\nendinterface\nmodule top;\n  a u();\n"
     "endmodule\n",
     2, "'a'"},
    {"checker a;\n  a u();\nendchecker\nmodule top;\n  a u();\nendmodule\n", 2,
     "'a'"},
    {"module a;\n  a u();\nendmodule\nmodule top;\nendmodule\n"
     "bind top a u();\n",
     2, "'a'"},
    {"module a;\n  a u [1:0] ();\nendmodule\nmodule top;\n  a u();\n"
     "endmodule\n",
     2, "'a'"},
    {"module a;\n  if (1) begin : g\n    b u();\n  end\nendmodule\n"
     "module b;\n  b u();\nendmodule\nmodule top;\n  a u();\nendmodule\n",
     7, "'b'"},
};

TEST(EndlessInstantiation, ACircleWithNoGenerateBlockInItIsReported) {
  for (const Circle& circle : kPlainCircles) {
    ElabFixture f;
    ElaborateWithPreprocessor(circle.source, f, "", true);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::format("{} instantiates itself without end", circle.name),
        circle.line, "27.5"))
        << circle.source;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << circle.source;
  }
}

TEST(EndlessInstantiation, TheTopModuleOfTheCommandLineIsReported) {
  ElabFixture f;
  ElaborateSrc("module a;\n  a u();\nendmodule\n", f, "a");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kPlainMessage, 2, "27.5"));
}

TEST(EndlessInstantiation, EachInstanceOfTheCircleIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(
      "module a;\n"
      "  a u();\n"
      "  a v();\n"
      "endmodule\n"
      "module top;\n"
      "  a u();\n"
      "  a v();\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kPlainMessage, 2, "27.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kPlainMessage, 3, "27.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

constexpr Circle kConditionalCircles[] = {
    {"module a;\n  if (1) begin : g\n    a u();\n  end\nendmodule\n"
     "module top;\n  a u();\nendmodule\n",
     3, "'a'"},
    {"module a #(parameter int N = 1);\n  if (N != 0) begin : g\n"
     "    a #(N + 2) u();\n  end\nendmodule\nmodule top;\n  a u();\n"
     "endmodule\n",
     3, "'a'"},
    {"module a;\n  if (1) begin : g\n    a u();\n  end\nendmodule\n"
     "module top;\n  a u();\n  a v();\nendmodule\n",
     3, "'a'"},
};

TEST(EndlessInstantiation, AConditionThatNeverFailsIsReported) {
  for (const Circle& circle : kConditionalCircles) {
    ElabFixture f;
    f.configure = [](Elaborator& elab) { elab.SetMaxInstanceDepth(16); };
    ElaborateSrc(circle.source, f, "top");
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), kBoundMessage, circle.line, "27.5"))
        << circle.source;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << circle.source;
  }
}

int DepthOfTheOnlyChain(const RtlirDesign* design) {
  int depth = 0;
  const RtlirModule* mod = design->top_modules.front();
  while (mod->children.size() == 1u && mod->children[0].resolved != nullptr) {
    mod = mod->children[0].resolved;
    ++depth;
  }
  return depth;
}

std::string RecursionOf(int levels) {
  return "module a #(parameter int N = 0);\n"
         "  if (N > 0) begin : g\n"
         "    a #(N - 1) u();\n"
         "  end\n"
         "endmodule\n"
         "module top;\n"
         "  a #(" +
         std::to_string(levels) +
         ") u();\n"
         "endmodule\n";
}

TEST(EndlessInstantiation, ARecursionThatEndsWithinTheBoundIsBuilt) {
  ElabFixture f;
  f.configure = [](Elaborator& elab) { elab.SetMaxInstanceDepth(16); };
  auto* design = ElaborateSrc(RecursionOf(14), f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(DepthOfTheOnlyChain(design), 15);
}

TEST(EndlessInstantiation, ARecursionHundredsOfInstancesDeepIsBuilt) {
  ElabFixture f;
  auto* design = ElaborateSrc(RecursionOf(300), f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(DepthOfTheOnlyChain(design), 301);
}

TEST(EndlessInstantiation, ACircleThatStandsInNoInstanceIsAccepted) {
  ElabFixture f;
  auto* design = ElaborateWithPreprocessor(
      "module a;\n"
      "  b u();\n"
      "endmodule\n"
      "module b;\n"
      "  a u();\n"
      "endmodule\n"
      "module top;\n"
      "endmodule\n",
      f, "", true);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(design->top_modules.size(), 1u);
  EXPECT_EQ(design->top_modules[0]->name, "top");
}

RtlirDesign* ElaborateConfigured(ConfigUnit& u, const std::string& source) {
  if (!u.Parse(source)) return nullptr;
  for (ModuleDecl* decl : u.cu->modules) decl->library = "work";
  u.PlaceConfigInLibrary("work");
  Elaborator elab(u.arena, u.diag, u.cu);
  elab.SetMaxInstanceDepth(16);
  return elab.Elaborate(u.cu->configs[0]);
}

TEST(EndlessInstantiation, TheTopModuleOfAConfigurationIsReported) {
  ConfigUnit u;
  ElaborateConfigured(u,
                      "module a;\n"
                      "  a u();\n"
                      "endmodule\n"
                      "config c;\n"
                      "  design a;\n"
                      "endconfig\n");
  EXPECT_TRUE(ReportedError(u.diag.Diagnostics(), kBoundMessage, 2, "27.5"));
}

TEST(EndlessInstantiation, TwoInstancesUnderAConfigurationAreReportedOnce) {
  ConfigUnit u;
  ElaborateConfigured(u,
                      "module a;\n"
                      "  a u();\n"
                      "  a v();\n"
                      "endmodule\n"
                      "module top;\n"
                      "  a u();\n"
                      "endmodule\n"
                      "config c;\n"
                      "  design top;\n"
                      "endconfig\n");
  EXPECT_TRUE(ReportedError(u.diag.Diagnostics(), kBoundMessage, 2, "27.5"));
  EXPECT_TRUE(ReportedError(u.diag.Diagnostics(), kBoundMessage, 3, "27.5"));
  EXPECT_EQ(u.diag.ErrorCount(), 2u);
}

TEST(EndlessInstantiation, AConfigurationThatBindsADeeperInstanceEndsACircle) {
  ConfigUnit u;
  auto* design = ElaborateConfigured(u,
                                     "module a;\n"
                                     "  a u();\n"
                                     "endmodule\n"
                                     "module leaf;\n"
                                     "endmodule\n"
                                     "module top;\n"
                                     "  a u();\n"
                                     "endmodule\n"
                                     "config c;\n"
                                     "  design top;\n"
                                     "  instance top.u.u.u use leaf;\n"
                                     "endconfig\n");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(u.diag.HasErrors());
  EXPECT_EQ(DepthOfTheOnlyChain(design), 3);
}

}  // namespace
