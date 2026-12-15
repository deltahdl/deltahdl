#include <gtest/gtest.h>

#include <filesystem>
#include <string>

#include "fixture_preprocessor.h"
#include "helpers_reported_error.h"
#include "helpers_temp_file.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

class OneIncludeFile {
 public:
  OneIncludeFile(const char* dir, const char* name, const char* text)
      : dir_(std::filesystem::temp_directory_path() / dir) {
    std::filesystem::create_directories(dir_);
    SeedFile((dir_ / name).string(), text);
  }
  ~OneIncludeFile() { std::filesystem::remove_all(dir_); }
  OneIncludeFile(const OneIncludeFile&) = delete;
  OneIncludeFile& operator=(const OneIncludeFile&) = delete;
  PreprocConfig Config() const {
    PreprocConfig cfg;
    cfg.include_dirs.push_back(dir_.string());
    return cfg;
  }

 private:
  std::filesystem::path dir_;
};

TEST(Preprocessor, AUsageInAFileTheMacroIncludesIsRecursive) {
  OneIncludeFile inc("dhl_22_05_01b_self_inc", "self.svh", "`INC\n");
  PreprocFixture f;
  Preprocess(
      "`define INC `include \"self.svh\"\n"
      "`INC\n",
      f, inc.Config());
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "recursive expansion of macro 'INC'", 1, "22.5.1"));
}

TEST(Preprocessor, TheRestOfTheLineCompletesADirectiveTheMacroOpened) {
  OneIncludeFile inc("dhl_22_05_01b_rest", "body.svh", "included_text\n");
  PreprocFixture f;
  auto result = Preprocess(
      "`define INC `include\n"
      "`INC \"body.svh\"\n",
      f, inc.Config());
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("included_text"), std::string::npos);
}

TEST(Preprocessor, AnUndefinedUsageAfterAnIncludeTheMacroOpenedIsReported) {
  OneIncludeFile inc("dhl_22_05_01b_undef", "body.svh", "included_text\n");
  PreprocFixture f;
  auto result = Preprocess(
      "`define INC `include \"body.svh\"\n"
      "`INC `NOPE\n",
      f, inc.Config());
  EXPECT_NE(result.find("included_text"), std::string::npos);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undefined macro 'NOPE'", 2,
                            "22.5.1"));
}
