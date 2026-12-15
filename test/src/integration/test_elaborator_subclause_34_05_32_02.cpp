#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "elaborator/separate_compilation_bind.h"
#include "fixture_diagnosed.h"
#include "fixture_scratch_dir.h"
#include "helpers_bound_from_library.h"
#include "helpers_reported_error.h"
#include "helpers_viewport_envelopes.h"

using namespace delta;

namespace {

struct BoundDesign {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Arena arena;

  explicit BoundDesign(const std::vector<std::string>& sources) {
    ScratchDir tmp;
    SeparateCompilationBinder binder(mgr, arena, diag);
    BoundFromALibrary(tmp, sources, kViewportEnvelopeKey, binder);
  }
};

TEST(ViewportContainment,
     AnItemACleartextEnvelopeDeclaresIsContainedWhenBound) {
  BoundDesign design({ModuleEnvelopeNaming("secret.inner")});
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment,
     ANameACleartextEnvelopeDoesNotDeclareIsReportedWhenBound) {
  BoundDesign design({ModuleEnvelopeNaming("secret.missing")});
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 2,
                            "34.5.32.2"));
}

TEST(ViewportContainment, AnItemOfASealedElementIsContainedWhenBound) {
  BoundDesign design({Sealed(ModuleEnvelopeNaming("secret.u.q"))});
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

constexpr std::string_view kSecretRewritten =
    "module secret(input a, output y);\n"
    "  assign y = a;\n"
    "endmodule\n";

TEST(ViewportContainment, AViewportOfAReplacedElementIsNotReportedWhenBound) {
  BoundDesign design(
      {ModuleEnvelopeNaming("secret.inner"), std::string(kSecretRewritten)});
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment,
     AViewportInsideAReplacedElementIsNotReportedWhenBound) {
  BoundDesign design(
      {EnvelopeInsideModuleNaming("inner"), "module secret;\nendmodule\n"});
  EXPECT_FALSE(ContainsNothingReported(design.diag));
}

TEST(ViewportContainment,
     AViewportNamingNothingIsReportedWhenAnotherElementIsReplaced) {
  BoundDesign design({ModuleEnvelopeNaming("secret.missing"),
                      "module other;\n  logic q;\nendmodule\n"});
  EXPECT_TRUE(ReportedError(design.diag.Diagnostics(), kContainsNothing, 2,
                            "34.5.32.2"));
}

}  // namespace
