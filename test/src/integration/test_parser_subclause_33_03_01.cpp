#include <gtest/gtest.h>
#include <unistd.h>

#include <atomic>
#include <cstdint>
#include <filesystem>
#include <initializer_list>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_scratch_dir.h"
#include "helpers_reported_error.h"
#include "helpers_temp_file.h"
#include "lexer/lexer.h"
#include "parser/ast_design.h"
#include "parser/ast_specify.h"
#include "parser/library_map.h"
#include "parser/parser.h"

using namespace delta;
namespace fs = std::filesystem;

namespace {

LibraryDecl MakeDecl(std::string_view name,
                     std::initializer_list<std::string_view> paths) {
  LibraryDecl d;
  d.name = name;
  for (auto p : paths) d.file_paths.push_back(p);
  return d;
}

struct ScratchMapDir {
  fs::path dir;

  ScratchMapDir() {
    static std::atomic<uint64_t> counter{0};
    dir = fs::temp_directory_path() /
          ("delta_lm3301_" + std::to_string(::getpid()) + "_" +
           std::to_string(counter.fetch_add(1)));
    fs::create_directories(dir);
    dir = fs::weakly_canonical(dir);
  }

  ~ScratchMapDir() {
    std::error_code ec;
    fs::remove_all(dir, ec);
  }

  fs::path Write(const std::string& rel, const std::string& content) {
    auto full = dir / rel;
    fs::create_directories(full.parent_path());
    SeedFile(full.string(), content);
    return full;
  }
};

TEST(LibraryMapWorkDefault, UnmatchedAfterDeclarationsStillWork) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"*.v"});
  m.AddDeclaration(rtl, "/proj/rtl");
  EXPECT_EQ(m.LibraryForFile("/proj/gates/top.vg"), "work");
}

TEST(LibraryMapWildcards, StarMatchesSuffixInDirectory) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"*.v"});
  m.AddDeclaration(rtl, "/proj/rtl");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/top.v"), "rtlLib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/adder.v"), "rtlLib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/top.sv"), "work");
}

TEST(LibraryMapWildcards, StarDoesNotCrossDirectoryBoundary) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"*.v"});
  m.AddDeclaration(rtl, "/proj/rtl");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/sub/top.v"), "work");
}

TEST(LibraryMapWildcards, QuestionMatchesExactlyOneCharacter) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"a?.v"});
  m.AddDeclaration(rtl, "/proj/rtl");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/ab.v"), "rtlLib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/abc.v"), "work");
}

TEST(LibraryMapWildcards, HierarchicalDotsMatchAnyDirectoryDepth) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"/proj/.../*.v"});
  m.AddDeclaration(rtl, "/proj");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/top.v"), "rtlLib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/sub/top.v"), "rtlLib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/sub/deep/top.v"), "rtlLib");
}

TEST(LibraryMapWildcards, HierarchicalDotsMatchZeroDirectories) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"/proj/.../top.v"});
  m.AddDeclaration(rtl, "/proj");
  EXPECT_EQ(m.LibraryForFile("/proj/top.v"), "rtlLib");
}

TEST(LibraryMapWildcards, QuestionDoesNotMatchMissingCharacter) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"a?.v"});
  m.AddDeclaration(rtl, "/proj/rtl");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/a.v"), "work");
}

TEST(LibraryMapWildcards, StarMatchesEmptySequence) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"top*.v"});
  m.AddDeclaration(rtl, "/proj/rtl");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/top.v"), "rtlLib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/topmost.v"), "rtlLib");
}

TEST(LibraryMapWildcards, StarInADirectoryComponentStaysInThatComponent) {
  LibraryMap m;
  auto d = MakeDecl("dlib", {"rtl*/leaf.v"});
  m.AddDeclaration(d, "/proj");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl1/leaf.v"), "dlib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/leaf.v"), "dlib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl1/deep/leaf.v"), "work");
  EXPECT_EQ(m.LibraryForFile("/proj/gates/leaf.v"), "work");
}

TEST(LibraryMapWildcards, QuestionInADirectoryComponentMatchesOneCharacter) {
  LibraryMap m;
  auto q = MakeDecl("qlib", {"rtl?/*.v"});
  m.AddDeclaration(q, "/proj");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl1/leaf.v"), "qlib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl12/leaf.v"), "work");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/leaf.v"), "work");
}

TEST(LibraryMapWildcards, HierarchicalDotsInARelativeSpecStartAtTheMapDir) {
  LibraryMap m;
  auto h = MakeDecl("hlib", {"lib/.../*.v"});
  m.AddDeclaration(h, "/proj/maps");
  EXPECT_EQ(m.LibraryForFile("/proj/maps/lib/x.v"), "hlib");
  EXPECT_EQ(m.LibraryForFile("/proj/maps/lib/a/b/x.v"), "hlib");
  EXPECT_EQ(m.LibraryForFile("/proj/lib/x.v"), "work");
  EXPECT_EQ(m.LibraryForFile("/proj/maps/other/x.v"), "work");
}

TEST(LibraryMapTrailingSlash, IncludesAllFilesInDirectory) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"/proj/rtl/"});
  m.AddDeclaration(rtl, "/proj");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/top.v"), "rtlLib");
  EXPECT_EQ(m.LibraryForFile("/proj/rtl/adder.vg"), "rtlLib");
}

TEST(LibraryMapTrailingSlash, EquivalentToStarSuffix) {
  LibraryMap m_slash;
  m_slash.AddDeclaration(MakeDecl("L", {"/dir/"}), "/proj");
  LibraryMap m_star;
  m_star.AddDeclaration(MakeDecl("L", {"/dir/*"}), "/proj");
  EXPECT_EQ(m_slash.LibraryForFile("/dir/file.v"), "L");
  EXPECT_EQ(m_star.LibraryForFile("/dir/file.v"), "L");
  EXPECT_EQ(m_slash.LibraryForFile("/dir/sub/file.v"), "work");
  EXPECT_EQ(m_star.LibraryForFile("/dir/sub/file.v"), "work");
}

TEST(LibraryMapRelativePath, ResolvesRelativeToBaseDir) {
  LibraryMap m;
  auto rtl = MakeDecl("rtlLib", {"*.v"});
  m.AddDeclaration(rtl, "/proj/lib");
  EXPECT_EQ(m.LibraryForFile("/proj/lib/top.v"), "rtlLib");
  EXPECT_EQ(m.LibraryForFile("/elsewhere/top.v"), "work");
}

TEST(LibraryMapRelativePath, DotSlashEquivalentToBareSpec) {
  LibraryMap m_dot;
  m_dot.AddDeclaration(MakeDecl("L", {"./*.v"}), "/proj/lib");
  LibraryMap m_bare;
  m_bare.AddDeclaration(MakeDecl("L", {"*.v"}), "/proj/lib");
  EXPECT_EQ(m_dot.LibraryForFile("/proj/lib/x.v"), "L");
  EXPECT_EQ(m_bare.LibraryForFile("/proj/lib/x.v"), "L");
}

TEST(LibraryMapRelativePath, DotDotResolvesToParent) {
  LibraryMap m;
  auto up = MakeDecl("upLib", {"../shared/*.v"});
  m.AddDeclaration(up, "/proj/lib");
  EXPECT_EQ(m.LibraryForFile("/proj/shared/util.v"), "upLib");
  EXPECT_EQ(m.LibraryForFile("/proj/lib/local.v"), "work");
}

TEST(LibraryMapRelativePath, SpecWildcardedFromTheRootIgnoresTheMapDir) {
  LibraryMap m;
  auto decl = MakeDecl("rootLib", {"/*.v", "/proj/lib/*.sv"});
  m.AddDeclaration(decl, "/proj/lib");
  EXPECT_EQ(m.LibraryForFile("/a.v"), "rootLib");
  EXPECT_EQ(m.LibraryForFile("/proj/lib/a.v"), "work");
}

TEST(LibraryMapFileReading, ReadsMappingFromPredefinedFile) {
  ScratchMapDir tmp;
  auto map_file = tmp.Write("lib.map", "library rtlLib *.v;\n");

  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(map_file));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "top.v").string()), "rtlLib");
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "top.sv").string()), "work");
}

TEST(LibraryMapFileReading, MultipleMapFilesReadInSpecifiedOrder) {
  ScratchMapDir tmp;
  auto first = tmp.Write("dirA/lib.map", "library alpha *.v;\n");
  auto second = tmp.Write("dirB/lib.map", "library beta *.v;\n");

  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(first));
  ASSERT_TRUE(m.LoadMapFile(second));

  EXPECT_EQ(m.LibraryForFile((tmp.dir / "dirA/x.v").string()), "alpha");
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "dirB/y.v").string()), "beta");

  std::vector<std::string_view> order = m.LibraryDeclarationOrder();
  ASSERT_EQ(order.size(), 2u);
  EXPECT_EQ(order[0], "alpha");
  EXPECT_EQ(order[1], "beta");
}

TEST(LibraryMapFileReading, DeclarationOrderFollowsLoadOrder) {
  ScratchMapDir tmp;
  auto first = tmp.Write("dirA/lib.map", "library alpha *.v;\n");
  auto second = tmp.Write("dirB/lib.map", "library beta *.v;\n");

  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(second));
  ASSERT_TRUE(m.LoadMapFile(first));

  std::vector<std::string_view> order = m.LibraryDeclarationOrder();
  ASSERT_EQ(order.size(), 2u);
  EXPECT_EQ(order[0], "beta");
  EXPECT_EQ(order[1], "alpha");
}

TEST(LibraryMapFileReading, NonexistentMapFileReportsFailure) {
  ScratchMapDir tmp;
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(m.LoadMapFile(tmp.dir / "absent.map", &errors));
  EXPECT_FALSE(errors.empty());
}

TEST(LibraryMapFileReading, MalformedMapFileReportsFailure) {
  ScratchMapDir tmp;
  auto bad = tmp.Write("lib.map", "library;\n");
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(m.LoadMapFile(bad, &errors));
  EXPECT_FALSE(errors.empty());
}

TEST(LibraryMapDeclSyntax, CommaSeparatedPathsAllMapToLibrary) {
  ScratchMapDir tmp;
  auto map_file = tmp.Write("lib.map", "library multiLib a.v, b.v, c.v;\n");

  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(map_file));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "a.v").string()), "multiLib");
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "b.v").string()), "multiLib");
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "c.v").string()), "multiLib");
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "d.v").string()), "work");
}

TEST(LibraryMapIncludeStatement, IncludePullsInAnotherMapFile) {
  ScratchMapDir tmp;
  tmp.Write("sub.map", "library incLib *.v;\n");
  auto top = tmp.Write("lib.map", "include sub.map;\n");

  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(top));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "top.v").string()), "incLib");
}

TEST(LibraryMapEmptyDescription, StraySemicolonsAreSkipped) {
  ScratchMapDir tmp;
  auto map_file = tmp.Write("lib.map", ";\nlibrary rtlLib *.v;\n;\n");

  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(map_file));
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "top.v").string()), "rtlLib");
}

TEST(LibraryMapDeclSyntax, LibraryDeclWithoutPathIsRejected) {
  ScratchMapDir tmp;
  auto map_file = tmp.Write("lib.map", "library rtlLib;\n");

  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(m.LoadMapFile(map_file, &errors));
  EXPECT_FALSE(errors.empty());
}

TEST(LibraryMapIncludeStatement, IncludeWithoutPathIsRejected) {
  ScratchMapDir tmp;
  auto map_file = tmp.Write("lib.map", "include ;\n");

  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(m.LoadMapFile(map_file, &errors));
  EXPECT_FALSE(errors.empty());
}

TEST(LibraryMapFileReading, MapFileThatCannotBeReadIsReportedAndNotLoaded) {
  ScratchMapDir tmp;
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(m.LoadMapFile(tmp.dir, &errors));
  EXPECT_EQ(errors,
            std::vector<std::string>{"cannot read library map file " +
                                     fs::weakly_canonical(tmp.dir).string() +
                                     ": Is a directory"});
}

TEST(LibraryMapFileReading, SourceNamedThroughASymbolicLinkMatches) {
  ScratchMapDir tmp;
  tmp.Write("real/lib.map", "library rtlLib *.v;\n");
  fs::path real = tmp.dir / "real";
  fs::path link = tmp.dir / "link";
  std::error_code ec;
  fs::create_directory_symlink(real, link, ec);
  ASSERT_FALSE(ec) << ec.message();

  LibraryMap through_link;
  ASSERT_TRUE(through_link.LoadMapFile(link / "lib.map"));
  EXPECT_EQ(through_link.LibraryForFile((real / "top.v").string()), "rtlLib");

  LibraryMap direct;
  ASSERT_TRUE(direct.LoadMapFile(real / "lib.map"));
  EXPECT_EQ(
      direct.LibraryForFile(CanonicalSourcePath((link / "top.v").string(), ec)),
      "rtlLib");
  EXPECT_FALSE(ec) << ec.message();
}

TEST(LibraryMapFileReading, SpecNamingItsDirectoryThroughASymbolicLinkMatches) {
  ScratchMapDir tmp;
  fs::create_directories(tmp.dir / "real");
  fs::path link = tmp.dir / "link";
  std::error_code ec;
  fs::create_directory_symlink(tmp.dir / "real", link, ec);
  ASSERT_FALSE(ec) << ec.message();
  tmp.Write("lib.map", "library L " + (link / "*.v").string() + ";\n");

  LibraryMap m;
  ASSERT_TRUE(m.LoadMapFile(tmp.dir / "lib.map"));
  EXPECT_EQ(m.LibraryForFile(CanonicalSourcePath((link / "a.v").string(), ec)),
            "L");
  EXPECT_FALSE(ec) << ec.message();
}

constexpr std::string_view kLoop = "Too many levels of symbolic links";

fs::path LinkToItself(const fs::path& link) {
  fs::create_symlink(link.filename(), link);
  return link;
}

TEST(LibraryMapFileReading, MapFileWhosePathCannotBeResolvedIsReported) {
  ScratchMapDir tmp;
  const fs::path kMap = LinkToItself(tmp.dir / "lib.map");
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(m.LoadMapFile(kMap, &errors));
  EXPECT_EQ(errors, std::vector<std::string>{
                        "cannot resolve library map file " + kMap.string() +
                        ": " + std::string(kLoop)});
  EXPECT_FALSE(m.LoadMapFile(kMap));
}

TEST(LibraryMapFileReading, SpecWhoseDirectoriesCannotBeResolvedIsReported) {
  ScratchMapDir tmp;
  const fs::path kLink = LinkToItself(tmp.dir / "rtl");
  const std::string kSpec = (kLink / "*.v").string();
  const fs::path kMap = tmp.Write("lib.map", "library L " + kSpec + ";\n");
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(m.LoadMapFile(kMap, &errors));
  EXPECT_EQ(errors, std::vector<std::string>{
                        "cannot resolve the directories of " + kSpec +
                        " in library map file " + kMap.string() + ": " +
                        std::string(kLoop)});
  EXPECT_EQ(m.LibraryForFile((kLink / "a.v").string()), "work");
  EXPECT_FALSE(m.LoadMapFile(kMap));
}

TEST(LibraryMapFileReading, SpecWhoseDirectoryIsNotThereLoads) {
  ScratchMapDir tmp;
  const fs::path kMap = tmp.Write(
      "lib.map", "library L " + (tmp.dir / "absent/*.v").string() + ";\n");
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_TRUE(m.LoadMapFile(kMap, &errors));
  EXPECT_TRUE(errors.empty());
  EXPECT_EQ(m.LibraryForFile((tmp.dir / "absent/a.v").string()), "L");
}

TEST(LibraryMapSourcePath, SourceWhosePathCannotBeResolvedIsReported) {
  ScratchMapDir tmp;
  const std::string kSource = LinkToItself(tmp.dir / "top.v").string();
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  Arena arena;
  const uint32_t kText = mgr.AddFile("top.v", "\nmodule top;\nendmodule\n");
  Lexer lexer(mgr.FileContent(kText), kText, diag);
  Parser parser(lexer, arena, diag);
  CompilationUnit* unit = parser.Parse();
  ASSERT_NE(unit, nullptr);
  EXPECT_FALSE(LibraryMap().TagCompilationUnit(
      *unit, [&](SourceLoc) -> std::string_view { return kSource; },
      CanonicalSourcePath, diag));
  EXPECT_TRUE(ReportedError(diag.Diagnostics(),
                            "cannot resolve the path of source file '" +
                                kSource + "': " + std::string(kLoop),
                            2, ""));
}

TEST(LibraryMapSourcePath, RelativeSourceNeedsAWorkingDirectory) {
  const ScratchWorkingDir kTmp;
  std::error_code ec;
  EXPECT_EQ(CanonicalSourcePath("top.v", ec), (kTmp.dir / "top.v").string());
  EXPECT_FALSE(ec) << ec.message();
  fs::remove(kTmp.dir);
  EXPECT_EQ(CanonicalSourcePath("top.v", ec), "");
  EXPECT_EQ(ec, std::errc::no_such_file_or_directory);
}

}  // namespace
