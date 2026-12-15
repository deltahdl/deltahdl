#include <gtest/gtest.h>
#include <unistd.h>

#include <filesystem>
#include <string>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_preprocessor.h"
#include "helpers_lex_all.h"
#include "helpers_preprocessed_token_kinds.h"
#include "helpers_temp_file.h"
#include "lexer/lexer.h"
#include "lexer/token.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

namespace {

namespace fs = std::filesystem;

struct KeywordIncludeDir {
  fs::path dir;

  KeywordIncludeDir() {
    dir = fs::temp_directory_path() /
          ("delta_kw_22_14_" + std::to_string(getpid()));
    fs::create_directories(dir);
  }

  ~KeywordIncludeDir() { fs::remove_all(dir); }

  fs::path Write(const std::string& name, const std::string& content) {
    auto full = dir / name;
    SeedFile(full.string(), content);
    return full;
  }
};

TEST(KeywordVersionPreprocessing, EffectCrossesIncludeBoundary) {
  KeywordIncludeDir tmp;
  tmp.Write("inc.svh", "logic\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`begin_keywords \"1364-2001\"\n"
                           "`include \"inc.svh\"\n"
                           "`end_keywords\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = pp.Preprocess(fid);
  EXPECT_FALSE(f.diag.HasErrors());

  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  auto out_fid = mgr.AddFile("<test>", out);
  Lexer lexer(mgr.FileContent(out_fid), out_fid, diag,
              TextOrigin::kPreprocessorOutput);
  auto tokens = LexAll(lexer);

  bool found_logic = false;
  for (const auto& tok : tokens) {
    if (tok.text == "logic") {
      EXPECT_EQ(tok.kind, TokenKind::kIdentifier);
      found_logic = true;
    }
  }
  EXPECT_TRUE(found_logic);
}

TEST(KeywordVersionPreprocessing, EndKeywordsInIncludedFileClosesRegion) {
  KeywordIncludeDir tmp;
  tmp.Write("close.svh", "`end_keywords\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`begin_keywords \"1364-2001\"\n"
                           "logic\n"
                           "`include \"close.svh\"\n"
                           "logic\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = pp.Preprocess(fid);
  pp.ReportUnterminatedKeywordRegions();
  EXPECT_FALSE(f.diag.HasErrors());

  auto kinds = KindsOf(out, "logic");
  ASSERT_EQ(kinds.size(), 2u);
  EXPECT_EQ(kinds[0], TokenKind::kIdentifier);
  EXPECT_EQ(kinds[1], TokenKind::kKwLogic);
}

}  // namespace
