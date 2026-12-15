#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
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

}  // namespace
