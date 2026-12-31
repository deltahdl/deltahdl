#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_library_maps_in_memory.h"
#include "fixture_mapped_unit.h"
#include "helpers_reported_error.h"
#include "lexer/lexer.h"
#include "parser/library_map.h"
#include "parser/parser.h"

using namespace delta;
namespace {

struct ParsedMap {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Arena arena;
  CompilationUnit* cu = nullptr;

  explicit ParsedMap(const std::string& text) {
    uint32_t fid = mgr.AddFile("lib.map", text);
    Lexer lexer(mgr.FileContent(fid), fid, diag);
    Parser parser(lexer, arena, diag);
    cu = parser.ParseLibraryText();
  }
};

bool SpecMatches(std::string_view spec, std::string_view base_dir,
                 std::string_view path) {
  return LibraryMap::PathMatches(LibraryMap::ResolveSpec(spec, base_dir), path);
}

TEST(LibraryMapPathMatches, SpecWildcardedFromTheRootMatches) {
  EXPECT_TRUE(SpecMatches("/*.v", "/proj", "/a.v"));
  EXPECT_FALSE(SpecMatches("/*.v", "/proj", "/a.sv"));
}

TEST(LibraryMapPathMatches, RelativeSpecWithNoBaseMatchesARelativePath) {
  EXPECT_TRUE(SpecMatches("rtl/*.v", "", "rtl/a.v"));
  EXPECT_FALSE(SpecMatches("rtl/*.v", "", "gates/a.v"));
}

TEST(LibraryMapPathMatches, AbsoluteSpecMatchesAbsolutePath) {
  EXPECT_TRUE(SpecMatches("/x/y.v", "/proj", "/x/y.v"));
  EXPECT_FALSE(SpecMatches("/x/y.v", "/proj", "/x/z.v"));
}

TEST(LibraryMapPathMatches, AbsoluteSpecMatchesNoRelativePath) {
  EXPECT_FALSE(SpecMatches("/a.v", "", "a.v"));
}

TEST(LibraryMapPathMatches, RelativeSpecIsReadFromTheDirectoryOfItsMap) {
  EXPECT_TRUE(SpecMatches("*.v", "/proj", "/proj/a.v"));
  EXPECT_FALSE(SpecMatches("*.v", "/proj", "/a.v"));
  EXPECT_TRUE(SpecMatches("*.v", "/", "/a.v"));
}

TEST(LibraryMapPathMatches, DotIsTheDirectoryOfTheMap) {
  EXPECT_TRUE(SpecMatches("./*.v", "/proj", "/proj/a.v"));
  EXPECT_FALSE(SpecMatches("./*.v", "/proj", "/proj/rtl/a.v"));
}

TEST(LibraryMapPathMatches, EachParentStepClimbsOneDirectory) {
  EXPECT_TRUE(SpecMatches("../a.v", "/x/y", "/x/a.v"));
  EXPECT_FALSE(SpecMatches("../a.v", "/x/y", "/x/y/a.v"));
  EXPECT_TRUE(SpecMatches("../../a.v", "/x/y", "/a.v"));
  EXPECT_TRUE(SpecMatches("../../a.v", "", "../../a.v"));
  EXPECT_FALSE(SpecMatches("../../a.v", "", "../a.v"));
}

TEST(LibraryMapPathMatches, AParentStepBehindAnyDirectoriesMayLeaveThemAll) {
  constexpr std::string_view kSpec = ".../../a.v";
  for (std::string_view path : {"/top/a.v", "/top/proj/a.v",
                                "/top/proj/rtl/a.v", "/top/proj/rtl/x/a.v"}) {
    EXPECT_TRUE(SpecMatches(kSpec, "/top/proj", path)) << path;
  }
  for (std::string_view path : {"/a.v", "/top/other/a.v", "/top/proj/b.v"}) {
    EXPECT_FALSE(SpecMatches(kSpec, "/top/proj", path)) << path;
  }
}

TEST(LibraryMapPathMatches, AParentStepBehindTheDirectoriesOfANamedOne) {
  constexpr std::string_view kSpec = "lib1/.../../*.v";
  for (std::string_view path :
       {"/proj/a.v", "/proj/lib1/a.v", "/proj/lib1/rtl/a.v"}) {
    EXPECT_TRUE(SpecMatches(kSpec, "/proj", path)) << path;
  }
  for (std::string_view path :
       {"/a.v", "/proj/lib2/a.v", "/proj/a.sv", "/proj/lib1/a.sv"}) {
    EXPECT_FALSE(SpecMatches(kSpec, "/proj", path)) << path;
  }
}

TEST(LibraryMapPathMatches, EveryParentStepBehindAnyDirectoriesMayLeaveOne) {
  constexpr std::string_view kSpec = ".../../../a.v";
  for (std::string_view path :
       {"/x/a.v", "/x/y/a.v", "/x/y/z/a.v", "/x/y/z/w/a.v"}) {
    EXPECT_TRUE(SpecMatches(kSpec, "/x/y/z", path)) << path;
  }
  for (std::string_view path : {"/a.v", "/x/w/a.v", "/x/y/w/a.v"}) {
    EXPECT_FALSE(SpecMatches(kSpec, "/x/y/z", path)) << path;
  }
}

TEST(LibraryMapPathMatches, QuestionMarkStandsForOneCharacter) {
  EXPECT_TRUE(SpecMatches("?.v", "/proj", "/proj/a.v"));
  EXPECT_FALSE(SpecMatches("?.v", "/proj", "/proj/ab.v"));
  EXPECT_FALSE(SpecMatches("?.v", "/proj", "/proj/.v"));
}

TEST(LibraryMapPathMatches, AsteriskStandsForAnyNumberOfCharacters) {
  EXPECT_TRUE(SpecMatches("a*.v*", "/proj", "/proj/a.v"));
  EXPECT_TRUE(SpecMatches("a*.v*", "/proj", "/proj/abc.vhd"));
  EXPECT_FALSE(SpecMatches("a*.v*", "/proj", "/proj/ba.v"));
  EXPECT_FALSE(SpecMatches("a*.v*", "/proj", "/proj/a/b.v"));
}

TEST(LibraryMapPathMatches, PathEndingInASlashIsEveryFileOfTheDirectory) {
  EXPECT_TRUE(SpecMatches("rtl/", "/proj", "/proj/rtl/a.v"));
  EXPECT_TRUE(SpecMatches("rtl/", "/proj", "/proj/rtl/notes"));
  EXPECT_FALSE(SpecMatches("rtl/", "/proj", "/proj/rtl/sub/a.v"));
  EXPECT_FALSE(SpecMatches("rtl/", "/proj", "/proj/rtl"));
}

TEST(LibraryMapPathMatches, RepeatedSlashCountsAsOne) {
  EXPECT_TRUE(SpecMatches(".../rtl//a.v", "/proj", "/proj/lib1/rtl/a.v"));
  EXPECT_TRUE(SpecMatches("lib*//a.v", "/proj", "/proj/lib1/a.v"));
  EXPECT_FALSE(SpecMatches("lib*//a.v", "/proj", "/proj/lib1/rtl/a.v"));
}

TEST(LibraryMapPathMatches, QuotesAroundAPathAreNoPartOfIt) {
  EXPECT_TRUE(SpecMatches("\"rtl/a.v\"", "/proj", "/proj/rtl/a.v"));
  EXPECT_TRUE(SpecMatches("\"a.v", "/proj", "/proj/\"a.v"));
  EXPECT_FALSE(SpecMatches("\"a.v", "/proj", "/proj/a.v"));
  EXPECT_TRUE(SpecMatches("a", "/proj", "/proj/a"));
}

TEST(LibraryMapPathMatches, EmptyQuotedPathNamesNoFileOfTheDirectory) {
  EXPECT_FALSE(SpecMatches("\"\"", "/proj", "/proj/a.v"));
  EXPECT_TRUE(SpecMatches("\"./\"", "/proj", "/proj/a.v"));
}

TEST(LibraryMapWorkDefault, UnmatchedFileFallsBackToWork) {
  LibraryMap m;
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/top.v"), "work");
}

std::string FixedPart(std::string_view pattern) {
  return std::string(pattern.substr(0, LibraryMap::FixedDirectories(pattern)));
}

TEST(LibraryMapFixedDirectories, EndBeforeTheFileAndTheFirstWildcard) {
  EXPECT_EQ(FixedPart("/a/b/c.v"), "/a/b");
  EXPECT_EQ(FixedPart("/a/b/*.v"), "/a/b");
  EXPECT_EQ(FixedPart("/a/b?/c/d.v"), "/a");
  EXPECT_EQ(FixedPart("/a/b/.../c*.v"), "/a/b");
}

TEST(LibraryMapFixedDirectories, TakeInANameThatHoldsThreeDots) {
  EXPECT_EQ(FixedPart("/a/b...c/d.v"), "/a/b...c");
  EXPECT_EQ(FixedPart("/a/b/..."), "/a/b");
}

TEST(LibraryMapFixedDirectories, AreNoneAtTheRootOrInARelativePattern) {
  EXPECT_EQ(FixedPart("/*/a.v"), "");
  EXPECT_EQ(FixedPart("a/b/c.v"), "");
}

TEST(LibraryMapDescriptions, AreGivenInTheOrderTheyAreWritten) {
  const ParsedMap kMap(
      "library l1 *.v; include a.map;\n"
      "include b.map;\n"
      "library l2 *.sv;\n");
  ASSERT_FALSE(kMap.diag.HasErrors());
  std::vector<std::string> order;
  for (const LibraryDescription& next : LibraryDescriptionsInOrder(*kMap.cu)) {
    order.emplace_back(next.include == nullptr ? next.library->name
                                               : next.include->file_path);
  }
  EXPECT_EQ(order, (std::vector<std::string>{"l1", "a.map", "b.map", "l2"}));
}

TEST(LibraryMapLoad, MapsAreReadInTheOrderGiven) {
  LibraryMapsInMemory maps;
  maps.texts["/b/lib.map"] = "library beta *.v;\n";
  maps.texts["/a/lib.map"] = "library alpha *.v;\n";
  LibraryMap m;
  ASSERT_TRUE(maps.Load(m, "/b/lib.map"));
  ASSERT_TRUE(maps.Load(m, "/a/lib.map"));
  EXPECT_EQ(m.LibraryDeclarationOrder(),
            (std::vector<std::string_view>{"beta", "alpha"}));
  EXPECT_EQ(m.LibraryForFile("/a/x.v"), "alpha");
  EXPECT_EQ(m.LibraryForFile("/b/x.v"), "beta");
  EXPECT_EQ(m.LibraryForFile("/c/x.v"), "work");
}

TEST(LibraryMapLoad, PathClimbingPastTheRootNamesFilesOfTheRoot) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] =
      "library rtlLib ../../a.v;\n"
      "library gateLib ../../../*.vg;\n";
  LibraryMap m;
  ASSERT_TRUE(maps.Load(m, "/proj/lib.map"));
  EXPECT_EQ(m.LibraryForFile("/a.v"), "rtlLib");
  EXPECT_EQ(m.LibraryForFile("/b.vg"), "gateLib");
  EXPECT_EQ(m.LibraryForFile("/proj/a.v"), "work");
}

TEST(LibraryMapLoad, DirectoriesAreReadWhereTheyLead) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] =
      "library dotLib b...c/a.v;\n"
      "library rootLib top/a.v;\n";
  maps.links["/proj/b...c"] = "/store/v2";
  maps.links["/proj/top"] = "/";
  LibraryMap m;
  ASSERT_TRUE(maps.Load(m, "/proj/lib.map"));
  EXPECT_EQ(m.LibraryForFile("/store/v2/a.v"), "dotLib");
  EXPECT_EQ(m.LibraryForFile("/a.v"), "rootLib");
}

TEST(LibraryMapLoad, MapWhosePathCannotBeResolvedIsReported) {
  LibraryMapsInMemory maps;
  maps.unresolved = "lib.map";
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(maps.Load(m, "lib.map", &errors));
  EXPECT_EQ(errors, std::vector<std::string>{
                        "cannot resolve library map file lib.map: Too many "
                        "levels of symbolic links"});
  EXPECT_FALSE(maps.Load(m, "lib.map"));
}

TEST(LibraryMapLoad, MapThatCannotBeOpenedIsReported) {
  const LibraryMapsInMemory kMaps;
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(kMaps.Load(m, "/proj/lib.map", &errors));
  EXPECT_EQ(errors, std::vector<std::string>{
                        "cannot open library map file /proj/lib.map: No such "
                        "file or directory"});
}

TEST(LibraryMapLoad, MapThatDoesNotParseIsReported) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] = "library rtlLib;\n";
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(maps.Load(m, "/proj/lib.map", &errors));
  EXPECT_EQ(errors, std::vector<std::string>{
                        "parse errors in library map file /proj/lib.map"});
}

TEST(LibraryMapLoad, DirectoriesThatCannotBeResolvedAreReported) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] = "library rtlLib rtl/*.v, *.v;\n";
  maps.unresolved = "/proj/rtl";
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(maps.Load(m, "/proj/lib.map", &errors));
  EXPECT_EQ(errors, std::vector<std::string>{
                        "cannot resolve the directories of rtl/*.v in library "
                        "map file /proj/lib.map: Too many levels of symbolic "
                        "links"});
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/a.v"), "work");
  EXPECT_EQ(m.LibraryForFile("/proj/a.v"), "rtlLib");
}

TEST(LibraryMapLoad, ConfigOfAMapNoLibraryClaimsIsInWork) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] =
      "library rtlLib *.v;\n"
      "config cfg; design rtlLib.top; endconfig\n";
  LibraryMap m;
  ASSERT_TRUE(maps.Load(m, "/proj/lib.map"));
  const std::vector<ConfigDecl*> kConfigs = m.DeclaredConfigs();
  ASSERT_EQ(kConfigs.size(), 1u);
  EXPECT_EQ(kConfigs[0]->name, "cfg");
  EXPECT_EQ(kConfigs[0]->library, "work");
}

TEST(LibraryMapSourcePath, SourceWhosePathLookupFailsIsReported) {
  MappedUnit run("library rtlLib rtl/*.v;\n");
  run.lookup_failure =
      std::make_error_code(std::errc::too_many_symbolic_link_levels);
  EXPECT_FALSE(run.Tag("\nmodule top;\nendmodule\n", {{1, "top.v"}}));
  EXPECT_TRUE(ReportedError(run.diag.Diagnostics(),
                            "cannot resolve the path of source file 'top.v': "
                            "Too many levels of symbolic links",
                            2, ""));
}

TEST(LibraryMapDeclSyntax, IncdirClauseCapturesIncludeDirs) {
  ParsedMap p("library rtlLib *.v -incdir ./inc, ../shared;\n");
  ASSERT_FALSE(p.diag.HasErrors());
  ASSERT_EQ(p.cu->libraries.size(), 1u);
  const LibraryDecl* d = p.cu->libraries[0];
  EXPECT_EQ(d->name, "rtlLib");
  ASSERT_EQ(d->file_paths.size(), 1u);
  EXPECT_EQ(d->file_paths[0], "*.v");
  ASSERT_EQ(d->incdir_paths.size(), 2u);
  EXPECT_EQ(d->incdir_paths[0], "./inc");
  EXPECT_EQ(d->incdir_paths[1], "../shared");
}

TEST(LibraryMapConfigDescription, ConfigDeclarationParsedInLibraryText) {
  ParsedMap p(
      "config cfg1;\n"
      "  design rtlLib.top;\n"
      "endconfig\n");
  ASSERT_FALSE(p.diag.HasErrors());
  ASSERT_EQ(p.cu->configs.size(), 1u);
  EXPECT_EQ(p.cu->configs[0]->name, "cfg1");
  EXPECT_TRUE(p.cu->libraries.empty());
}

TEST(LibraryMapDeclSyntax, AnOptionOtherThanIncdirIsReported) {
  ParsedMap p("library rtlLib *.v -foo;\n");
  EXPECT_TRUE(ReportedError(p.diag.Diagnostics(), "expected ';'", 1, "33.3.1"));
}

}  // namespace
