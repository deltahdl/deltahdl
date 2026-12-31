#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "elaborator/elaborator.h"
#include "fixture_diagnosed.h"
#include "helpers_reported_error.h"
#include "helpers_viewport_envelopes.h"
#include "lexer/lexer.h"
#include "parser/parser.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

namespace {

struct CompiledDesign {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Arena arena;

  explicit CompiledDesign(const std::string& source) {
    PreprocConfig config;
    config.protect_key = std::string(kViewportEnvelopeKey);
    Preprocessor pp(mgr, diag, config);
    std::string text = pp.Preprocess(mgr.AddFile("<test>", source));
    uint32_t fid = mgr.AddPreprocessedFile("<test>", text, pp.LineOrigins());
    Lexer lexer(mgr.FileContent(fid), fid, diag,
                TextOrigin::kPreprocessorOutput);
    Parser parser(lexer, arena, diag);
    Elaborator elab(arena, diag, parser.Parse());
    elab.Elaborate("t");
  }
};

TEST(ViewportContainment, AnItemOfASealedElementIsContained) {
  CompiledDesign design(Sealed(ModuleEnvelopeNaming("secret.inner")));
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment, APortOfASealedElementIsContained) {
  CompiledDesign design(Sealed(ModuleEnvelopeNaming("secret.y")));
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment, AnItemReachedThroughASealedInstanceIsContained) {
  CompiledDesign design(Sealed(ModuleEnvelopeNaming("secret.u.q")));
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment, ANameTheSealedElementDoesNotDeclareIsReported) {
  CompiledDesign design(Sealed(ModuleEnvelopeNaming("secret.missing")));
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 1,
                            "34.5.32.2"));
}

TEST(ViewportContainment, APathToACleartextObjectIsReported) {
  CompiledDesign design(Sealed(ModuleEnvelopeNaming("t.o.q")));
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 1,
                            "34.5.32.2"));
}

TEST(ViewportContainment, AnItemOfACleartextElementIsReported) {
  CompiledDesign design(Sealed(ModuleEnvelopeNaming("other.q")));
  EXPECT_TRUE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment, ABareNameOfAnItemTheEnvelopeDeclaresIsContained) {
  CompiledDesign design(Sealed(EnvelopeInsideModuleNaming("inner")));
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment, ABareNameOfAnItemOutsideTheEnvelopeIsReported) {
  CompiledDesign design(Sealed(EnvelopeInsideModuleNaming("outer")));
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 1,
                            "34.5.32.2"));
}

TEST(ViewportContainment,
     AnItemOfAnElementACleartextEnvelopeDeclaresIsContained) {
  CompiledDesign design(ModuleEnvelopeNaming("secret.inner"));
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment, ANameACleartextEnvelopeDoesNotDeclareIsReported) {
  CompiledDesign design(ModuleEnvelopeNaming("secret.missing"));
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 2,
                            "34.5.32.2"));
}

TEST(ViewportContainment, AnElementAfterACleartextEnvelopeIsNotContained) {
  CompiledDesign design(ModuleEnvelopeNaming("other.q"));
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 2,
                            "34.5.32.2"));
}

TEST(ViewportContainment,
     ABareNameOfAnItemACleartextEnvelopeDeclaresIsContained) {
  CompiledDesign design(EnvelopeInsideModuleNaming("inner"));
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment, ABareNameOfAnItemBeforeACleartextEnvelopeIsReported) {
  CompiledDesign design(EnvelopeInsideModuleNaming("outer"));
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 4,
                            "34.5.32.2"));
}

std::string NamingEach(std::initializer_list<std::string_view> objects) {
  std::string lines;
  for (std::string_view object : objects) lines += ViewportLine(object);
  return lines;
}

TEST(ViewportContainment, InstancesAndGenerateBlocksLeadToContainedObjects) {
  CompiledDesign design(
      "`pragma protect begin\n" +
      NamingEach({"secret.u", "secret.first", "secret.other.q",
                  "secret.loop[1].q", "secret.pick.q"}) +
      "module leaf;\n"
      "  logic q;\n"
      "endmodule\n"
      "module secret #(parameter int P = 1);\n"
      "  leaf u();\n"
      "  if (P == 0) begin : first\n"
      "    logic q;\n"
      "  end else begin : other\n"
      "    logic q;\n"
      "  end\n"
      "  for (genvar i = 0; i < 2; i++) begin : loop\n"
      "    logic q;\n"
      "  end\n"
      "  case (P)\n"
      "    0: begin : skip\n"
      "      logic q;\n"
      "    end\n"
      "    1: begin : pick\n"
      "      logic q;\n"
      "    end\n"
      "  endcase\n"
      "endmodule\n"
      "`pragma protect end\n"
      "module t;\n"
      "  secret #(.P(0)) s0();\n"
      "  secret #(.P(1)) s1();\n"
      "endmodule\n");
  EXPECT_EQ(design.diag.ErrorCount(), 0U);
}

TEST(ViewportContainment, ObjectsWrittenAboveTheEnvelopeAreReported) {
  CompiledDesign design(
      "module leaf;\n"
      "  logic q;\n"
      "endmodule\n"
      "module secret(input a);\n"
      "  leaf u();\n"
      "  if (1) begin : g\n"
      "    logic q;\n"
      "  end\n"
      "  case (1)\n"
      "    1: begin : pick\n"
      "      logic q;\n"
      "    end\n"
      "  endcase\n"
      "`pragma protect begin\n" +
      NamingEach({"a", "u", "g", "pick", "pick.q"}) +
      "  wire inner;\n"
      "`pragma protect end\n"
      "endmodule\n"
      "module t;\n"
      "  wire a;\n"
      "  secret s(.a(a));\n"
      "endmodule\n");
  for (uint32_t line : {15U, 16U, 17U, 18U, 19U}) {
    EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, line,
                              "34.5.32.2"));
  }
  EXPECT_EQ(design.diag.ErrorCount(), 5U);
}

TEST(ViewportContainment, PathsThatEndInNothingOfTheEnvelopeAreReported) {
  CompiledDesign design(
      "`pragma protect begin\n" +
      NamingEach({"secret.u.missing", "secret.o.q", "secret.p.q",
                  "secret.g.missing", "secret.pick.missing"}) +
      "module leaf;\n"
      "  logic q;\n"
      "endmodule\n"
      "module secret(input a, b, output y);\n"
      "  leaf u();\n"
      "  other o();\n"
      "  prim p(y, a, b);\n"
      "  if (1) begin : g\n"
      "    logic q;\n"
      "  end\n"
      "  case (1)\n"
      "    1: begin : pick\n"
      "      logic q;\n"
      "    end\n"
      "  endcase\n"
      "endmodule\n"
      "`pragma protect end\n"
      "module other;\n"
      "  logic q;\n"
      "endmodule\n"
      "primitive prim(y, a, b);\n"
      "  output y;\n"
      "  input a, b;\n"
      "  table\n"
      "    0 ? : 0;\n"
      "    ? 0 : 0;\n"
      "    1 1 : 1;\n"
      "  endtable\n"
      "endprimitive\n"
      "module t;\n"
      "  wire a, b, y;\n"
      "  secret s(a, b, y);\n"
      "endmodule\n");
  for (uint32_t line : {2U, 3U, 4U, 5U, 6U}) {
    EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, line,
                              "34.5.32.2"));
  }
  EXPECT_EQ(design.diag.ErrorCount(), 5U);
}

TEST(ViewportContainment, AnEnvelopeMayHoldAPartOfAnInterfaceAndAModule) {
  CompiledDesign design(
      "interface ifc;\n"
      "  wire outer;\n"
      "`pragma protect begin\n" +
      NamingEach({"inner", "outer"}) +
      "  wire inner;\n"
      "endinterface\n"
      "module after_it;\n"
      "  wire w;\n"
      "endmodule\n"
      "`pragma protect end\n"
      "module t;\n"
      "  ifc i();\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 5,
                            "34.5.32.2"));
  EXPECT_EQ(design.diag.ErrorCount(), 1U);
}

TEST(ViewportContainment, AnObjectOfAnotherSealedEnvelopeIsReported) {
  CompiledDesign design(Sealed("`pragma protect begin\n" +
                               ViewportLine("second.q") +
                               "module first;\n"
                               "  logic p;\n"
                               "endmodule\n"
                               "`pragma protect end\n") +
                        Sealed("`pragma protect begin\n"
                               "module second;\n"
                               "  logic q;\n"
                               "endmodule\n"
                               "`pragma protect end\n") +
                        "module t;\n"
                        "  first f();\n"
                        "  second s();\n"
                        "endmodule\n");
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 1,
                            "34.5.32.2"));
  EXPECT_EQ(design.diag.ErrorCount(), 1U);
}

}  // namespace
