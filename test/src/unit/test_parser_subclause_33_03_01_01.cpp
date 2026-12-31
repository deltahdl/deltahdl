#include <gtest/gtest.h>

#include "common/source_mgr.h"
#include "fixture_library_maps_in_memory.h"
#include "fixture_mapped_unit.h"
#include "helpers_reported_error.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/library_map.h"

using namespace delta;

namespace {

TEST(ClaimOfOneSourceFile, TwoLibrariesClaimingAFileAlikeIsReportedAtTheFirst) {
  MappedUnit run(
      "// Both declarations end with a wildcarded file name.\n"
      "library aLib rtl/*.v;\n"
      "library bLib rtl/*.v;\n");
  EXPECT_FALSE(run.Tag("module m; endmodule\n", {{1, "a.v"}}));
  EXPECT_TRUE(ReportedError(run.diag.Diagnostics(),
                            "source description claimed by more than one "
                            "library (aLib, bLib): a.v",
                            2, "33.3.1.1"));
  EXPECT_EQ(run.unit->modules[0]->library, "");
}

TEST(ClaimOfOneSourceFile, AFileNamedOutrightGoesToThatLibraryOverAWildcard) {
  MappedUnit run(
      "library bLib rtl/*.v;\n"
      "library aLib rtl/a.v;\n");
  EXPECT_TRUE(run.Tag("module m; endmodule\n", {{1, "a.v"}}));
  EXPECT_TRUE(run.diag.Diagnostics().empty());
  EXPECT_EQ(run.unit->modules[0]->library, "aLib");
}

TEST(ClaimOfOneSourceFile, ThePathEndingDecidesInWhateverOrderTheyAreDeclared) {
  const MappedUnit kRun(
      "library exactLib rtl/a.v;\n"
      "library wildLib rtl/*.v;\n"
      "library dirLib rtl/;\n"
      "library wildAfterLib gates/b*;\n"
      "library exactAfterLib gates/b.v;\n");
  EXPECT_EQ(kRun.map.LibraryForFile("rtl/a.v"), "exactLib");
  EXPECT_EQ(kRun.map.LibraryForFile("rtl/b.v"), "wildLib");
  EXPECT_EQ(kRun.map.LibraryForFile("rtl/b.vg"), "dirLib");
  EXPECT_EQ(kRun.map.LibraryForFile("gates/b.v"), "exactAfterLib");
}

TEST(ClaimOfOneSourceFile, APathEndingInTheDirectoryWildcardEndsInADirectory) {
  const MappedUnit kRun(
      "library hierLib rtl/...;\n"
      "library wildLib rtl/*.v;\n"
      "library fileLib *.v;\n");
  EXPECT_EQ(kRun.map.LibraryForFile("rtl/a.v"), "wildLib");
  EXPECT_EQ(kRun.map.LibraryForFile("rtl/sub/a.v"), "hierLib");
  EXPECT_EQ(kRun.map.LibraryForFile("a.v"), "fileLib");
}

TEST(ClaimOfOneSourceFile, APathEndingInAParentStepEndsInADirectory) {
  const MappedUnit kRun(
      "library upLib rtl/.../..;\n"
      "library wildLib rtl/*.v;\n");
  EXPECT_EQ(kRun.map.LibraryForFile("rtl/a.v"), "wildLib");
  EXPECT_EQ(kRun.map.LibraryForFile("rtl/sub/a.v"), "upLib");
}

TEST(ClaimOfOneSourceFile, ThreeDotsInsideAFileNameLeaveItExplicit) {
  const MappedUnit kRun(
      "library wildLib *...v;\n"
      "library exactLib x...v;\n");
  EXPECT_EQ(kRun.map.LibraryForFile("x...v"), "exactLib");
  EXPECT_EQ(kRun.map.LibraryForFile("y...v"), "wildLib");
}

TEST(ClaimOfOneSourceFile, TwoPathsOfOneLibraryClaimAFileOnce) {
  const MappedUnit kRun("library onlyLib rtl/*.v, rtl/a*;\n");
  EXPECT_EQ(kRun.map.LibrariesForFile("rtl/a.v").size(), 1u);
  EXPECT_EQ(kRun.map.LibraryForFile("rtl/a.v"), "onlyLib");
}

TEST(ClaimOfOneSourceFile, TheFirstClaimMayStandInAnIncludedMap) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] =
      "include sub/lib.map;\n"
      "library bLib sub/*.v;\n";
  maps.texts["/proj/sub/lib.map"] = "\n\nlibrary aLib *.v;\n";
  SourceManager mgr;
  LibraryMap m;
  m.ResolvePositionsAgainst(mgr);
  ASSERT_TRUE(maps.Load(m, "/proj/lib.map"));
  EXPECT_EQ(m.LibraryForFile("/proj/sub/x.v"), "");
  EXPECT_EQ(m.FirstDeclarationClaiming("/proj/sub/x.v").line, 3u);
  EXPECT_FALSE(m.FirstDeclarationClaiming("/proj/x.v").IsValid());
}

}  // namespace
