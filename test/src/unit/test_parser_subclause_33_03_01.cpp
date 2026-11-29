#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "lexer/lexer.h"
#include "parser/library_map.h"
#include "parser/parser.h"

using namespace delta;
namespace {

struct ParsedMap {
  SourceManager mgr;
  DiagEngine diag{mgr};
  Arena arena;
  CompilationUnit* cu = nullptr;

  explicit ParsedMap(const std::string& text) {
    uint32_t fid = mgr.AddFile("lib.map", text);
    Lexer lexer(mgr.FileContent(fid), fid, diag);
    Parser parser(lexer, arena, diag);
    cu = parser.ParseLibraryText();
  }
};

TEST(LibraryMapPathMatches, SpecWildcardedFromTheRootMatches) {
  EXPECT_TRUE(LibraryMap::PathMatches("/*.v", "/proj", "/a.v"));
  EXPECT_FALSE(LibraryMap::PathMatches("/*.v", "/proj", "/a.sv"));
}

TEST(LibraryMapPathMatches, RelativeSpecWithNoBaseMatchesARelativePath) {
  EXPECT_TRUE(LibraryMap::PathMatches("rtl/*.v", "", "rtl/a.v"));
  EXPECT_FALSE(LibraryMap::PathMatches("rtl/*.v", "", "gates/a.v"));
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
