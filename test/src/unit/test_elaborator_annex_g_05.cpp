#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(RandomizeStdPackageElaborator, TheFormsOfTheSummaryAreAccepted) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  int a;\n"
             "  int b;\n"
             "  int ok;\n"
             "  initial begin\n"
             "    ok = std::randomize();\n"
             "    ok = std::randomize(a);\n"
             "    ok = std::randomize(a, b);\n"
             "    ok = std::randomize(a, b) with { a < b; };\n"
             "  end\n"
             "endmodule\n"));
}

TEST(RandomizeStdPackageElaborator, AScopeArgumentShallBeAVariableIdentifier) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int a;\n"
      "  int arr [4];\n"
      "  int ok;\n"
      "  initial begin\n"
      "    ok = randomize(a, m.a);\n"
      "    ok = randomize(arr[0]);\n"
      "    ok = randomize(a);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "argument to a scope randomize call shall be a variable identifier", 6,
      "A.8.2"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "argument to a scope randomize call shall be a variable identifier", 7,
      "A.8.2"));
  for (const auto& d : f.diag.Diagnostics()) {
    EXPECT_NE(d.loc.line, 8u);
  }
}

TEST(RandomizeStdPackageElaborator, AVoidCastDiscardsTheResultSilently) {
  ElabFixture f;
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  int a;\n"
             "  initial void'(std::randomize(a));\n"
             "endmodule\n",
             f));
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

}  // namespace
