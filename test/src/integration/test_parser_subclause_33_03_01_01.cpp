#include <gtest/gtest.h>

#include <cstdint>
#include <fstream>
#include <initializer_list>
#include <ios>
#include <string>
#include <vector>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "driver/precompile_run.h"
#include "fixture_diagnosed.h"
#include "fixture_library_command_line.h"
#include "fixture_scratch_dir.h"
#include "helpers_reported_error.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/library_map.h"
#include "parser/precompiled_library.h"
#include "preprocessor/protect_license.h"

using namespace delta;
namespace {

TEST(LibraryMapPathResolution, ExplicitFilenameSpecBeatsWildcard) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library wild *.v;\n"
                       "library exact top.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "top.v").string()), "exact");
}

TEST(LibraryMapPathResolution,
     ExplicitFilenameSpecBeatsWildcardRegardlessOfDeclarationOrder) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library exact top.v;\n"
                       "library wild *.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "top.v").string()), "exact");
}

TEST(LibraryMapPathResolution, WildcardFilenameSpecBeatsDirectorySpec) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library dir sub/;\n"
                       "library wild sub/*.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "sub" / "x.v").string()), "wild");
}

TEST(LibraryMapPathResolution, ExplicitFilenameSpecBeatsDirectorySpec) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library dir sub/;\n"
                       "library exact sub/x.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "sub" / "x.v").string()), "exact");
}

TEST(LibraryMapPathResolution, AllThreeTiersPresentExplicitWins) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library dirLib sub/;\n"
                       "library wildLib sub/*.v;\n"
                       "library exactLib sub/x.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "sub" / "x.v").string()), "exactLib");
}

TEST(LibraryMapPathResolution, DirectorySpecStillResolvesWhenSoleMatch) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map", "library dirLib sub/;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "sub" / "x.v").string()), "dirLib");
}

TEST(LibraryMapPathResolution,
     MultipleSpecsInOneLibraryResolveByPriorityWithoutError) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map", "library only *.v, top.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "top.v").string()), "only");
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "other.v").string()), "only");
}

TEST(LibraryMapPathResolution,
     TwoSpecsOfOneTierInOneLibraryNameThatLibraryOnce) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map", "library only *.v, t*.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibrariesForFile((tmp.dir / "top.v").string()).size(), 1u);
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "top.v").string()), "only");
}

TEST(LibraryMapPathResolution,
     HierarchicalWildcardSpecIsDirectoryTierBelowWildcardFilename) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library hier sub/...;\n"
                       "library wild sub/*.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "sub" / "x.v").string()), "wild");
}

TEST(LibraryMapPathResolution, AmbiguousMatchAcrossLibrariesIsErrorAtExplicit) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library a top.v;\n"
                       "library b top.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "top.v").string()), "");
}

TEST(LibraryMapPathResolution, AmbiguousMatchAcrossLibrariesIsErrorAtWildcard) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library dir sub/;\n"
                       "library wildA sub/*.v;\n"
                       "library wildB sub/*.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "sub" / "x.v").string()), "");
}

TEST(LibraryMapPathResolution,
     AmbiguousMatchAcrossLibrariesIsErrorAtDirectory) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library dirA sub/;\n"
                       "library dirB sub/;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "sub" / "x.v").string()), "");
}

TEST(LibraryMapPathResolution,
     HigherPriorityTierBreaksWhatWouldBeALowerTierTie) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map",
                       "library dirA sub/;\n"
                       "library dirB sub/;\n"
                       "library wildA sub/*.v;\n");
  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "sub" / "x.v").string()), "wildA");
}

void ExpectClaimByTwoLibrariesReported(ScratchDir& tmp,
                                       std::initializer_list<const char*> maps,
                                       uint32_t line) {
  auto src = tmp.Write("sub/cell.v",
                       "module one_cell;\n"
                       "endmodule\n");
  LibraryCommandLine h;
  for (const char* map : maps) {
    ASSERT_TRUE(h.LoadMap(tmp.dir / map));
  }
  EXPECT_FALSE(h.Compile({src}));
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "claimed by more than one library", line,
                            "33.3.1.1"));
}

TEST(LibraryMapAmbiguityReport, ClaimByTwoLibrariesStandsAtFirstDeclaration) {
  ScratchDir tmp;
  tmp.Write("lib.map",
            "// Two declarations claim sub/cell.v as specifically as each\n"
            "// other, so no library holds it and the compile stops.\n"
            "//\n"
            "library alphaLib sub/cell.v;\n"
            "library betaLib sub/cell.v;\n");
  ExpectClaimByTwoLibrariesReported(tmp, {"lib.map"}, 4);
}

TEST(LibraryMapAmbiguityReport, TieOfWildcardedFileNamesIsReported) {
  ScratchDir tmp;
  tmp.Write("lib.map",
            "library otherLib lib/*.v;\n"
            "library wildA sub/*.v;\n"
            "library wildB sub/*.v;\n");
  ExpectClaimByTwoLibrariesReported(tmp, {"lib.map"}, 2);
}

TEST(LibraryMapAmbiguityReport, TieOfDirectoriesIsReported) {
  ScratchDir tmp;
  tmp.Write("lib.map",
            "library otherLib lib/;\n"
            "library dirA sub/;\n"
            "library dirB sub/;\n");
  ExpectClaimByTwoLibrariesReported(tmp, {"lib.map"}, 2);
}

TEST(LibraryMapAmbiguityReport, TieAcrossTwoMapFilesOfOneRunIsReported) {
  ScratchDir tmp;
  tmp.Write("one.map", "library alphaLib sub/*.v;\n");
  tmp.Write("two.map",
            "\n"
            "\n"
            "library betaLib sub/*.v;\n");
  ExpectClaimByTwoLibrariesReported(tmp, {"one.map", "two.map"}, 1);
}

TEST(LibraryMapAmbiguityReport, TieWithAnIncludedMapFileIsReported) {
  ScratchDir tmp;
  tmp.Write("inner.map",
            "\n"
            "\n"
            "library alphaLib sub/*.v;\n");
  tmp.Write("outer.map",
            "include inner.map;\n"
            "library betaLib sub/*.v;\n");
  ExpectClaimByTwoLibrariesReported(tmp, {"outer.map"}, 3);
}

TEST(LibraryMapAmbiguityReport, FileNoDeclarationClaimsHasNoDeclarationToName) {
  ScratchDir tmp;
  auto top = tmp.Write("lib.map", "library alphaLib src/*.v;\n");
  SourceManager mgr;
  LibraryMap m;
  m.ResolvePositionsAgainst(mgr);
  ASSERT_TRUE(m.LoadMapFile(top));
  ASSERT_TRUE(m.FirstDeclarationClaiming((tmp.dir / "src" / "cell.v").string())
                  .IsValid());
  EXPECT_FALSE(
      m.FirstDeclarationClaiming((tmp.dir / "other" / "cell.sv").string())
          .IsValid());
}

int PrecompileInItsOwnInvocation(const CliOptions& opts) {
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  int status = RunPrecompile(opts, mgr, diag);
  if (!diag.Diagnostics().empty()) return -1;
  return status;
}

TEST(PrecompileAcrossInvocations,
     AModuleCompiledAgainInALaterInvocationReplacesItWithoutAWarning) {
  ScratchDir tmp;
  auto src = tmp.Write("adder.sv",
                       "module adder;\n"
                       "  wire q1;\n"
                       "endmodule\n");
  CliOptions opts;
  opts.source_files = {src.string()};
  opts.precompile_library = "rtlLib";
  opts.precompile_output = (tmp.dir / "rtlLib.dpl").string();
  ASSERT_EQ(PrecompileInItsOwnInvocation(opts), 0);
  tmp.Write("adder.sv",
            "module adder #(parameter W = 1);\n"
            "  wire q1, q2;\n"
            "endmodule\n");

  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  ASSERT_EQ(RunPrecompile(opts, mgr, diag), 0);
  EXPECT_TRUE(diag.Diagnostics().empty());
  Arena arena;
  CompilationUnit held;
  std::vector<ProtectRuntimeLicense> licenses;
  std::ifstream is(opts.precompile_output, std::ios::binary);
  ASSERT_TRUE(PrecompiledLibrary::Load(is, opts.precompile_output,
                                       {held, mgr, arena, diag, licenses}));
  ASSERT_EQ(held.modules.size(), 1u);
  EXPECT_EQ(held.modules[0]->library, "rtlLib");
  EXPECT_EQ(held.modules[0]->params.size(), 1u);
}

}  // namespace
