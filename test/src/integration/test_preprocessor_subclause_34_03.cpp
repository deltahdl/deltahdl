#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "helpers_include_test_dir.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_processing.h"

using namespace delta;

namespace {

constexpr std::string_view kAuthorKey = "acme-exchange-key";
constexpr std::string_view kStrangerKey = "not-the-authors-key";

bool Holds(std::string_view text, std::string_view needle) {
  return text.find(needle) != std::string_view::npos;
}

std::string Encrypted(const std::string& src) {
  return EncryptEnvelopes(src, kAuthorKey);
}

constexpr std::string_view kBlockAnnouncement = "`pragma protect data_block\n";

uint32_t LineOfTheBlock(std::string_view written) {
  return LineHolding(written, kBlockAnnouncement) + 1;
}

struct ReadThroughAnInclude {
  IncludeTestDir tmp;
  SourceManager mgr;
  DiagEngine diag{mgr};
  std::string text;

  ReadThroughAnInclude(const std::string& included, std::string_view key) {
    tmp.WriteFile("sealed_part.svh", included);
    PreprocConfig config;
    config.protect_key = key;
    config.include_dirs.push_back(tmp.dir.string());
    Preprocessor pp(mgr, diag, config);
    text = pp.Preprocess(mgr.AddFile(
        "<test>", "module m;\n`include \"sealed_part.svh\"\nendmodule\n"));
  }
};

TEST(ProtectedEnvelopeProcessing, AnIncludedEnvelopeIsDecryptedWithTheKey) {
  ReadThroughAnInclude run(Encrypted("`pragma protect begin\n"
                                     "  initial result = 42;\n"
                                     "`pragma protect end\n"),
                           kAuthorKey);
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_TRUE(Holds(run.text, "initial result = 42;"));
}

TEST(ProtectedEnvelopeProcessing, AnIncludedEnvelopeUnderAnotherKeyIsReported) {
  std::string sealed = Encrypted(
      "`pragma protect begin\n"
      "  initial result = 42;\n"
      "`pragma protect end\n");
  ReadThroughAnInclude run(sealed, kStrangerKey);
  EXPECT_TRUE(ReportedError(
      run.diag.Diagnostics(),
      "protect pragma data block cannot be decrypted with the key supplied",
      LineOfTheBlock(sealed), "34.3.2"));
  EXPECT_FALSE(Holds(run.text, "initial result = 42;"));
}

}  // namespace
