#include <gtest/gtest.h>

#include <cstdint>
#include <string>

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

}  // namespace
