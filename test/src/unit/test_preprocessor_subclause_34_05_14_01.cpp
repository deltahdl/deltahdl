#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_keyword_probe.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

struct ProtectDataDecryptKeySyntaxTest : ::testing::Test {
 protected:
  std::string Preprocess(const std::string& src) {
    auto fid = mgr_.AddFile("<test>", src);
    Preprocessor pp(mgr_, diag_, config_);
    return pp.Preprocess(fid);
  }

  SourceManager mgr_;
  GuardedDiagEngine diag_{mgr_};
  PreprocConfig config_;
};

namespace {

TEST_F(ProtectDataDecryptKeySyntaxTest, PragmaProtectDataDecryptKeyConsumed) {
  auto result = Preprocess("`pragma protect data_decrypt_key\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
}

TEST_F(ProtectDataDecryptKeySyntaxTest,
       DataDecryptKeyDirectiveStrippedSurroundingTextKept) {
  auto result =
      Preprocess("module m;\n`pragma protect data_decrypt_key\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

void ExpectTheHeldKeyStillChosen(const std::string& src) {
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  probe.Read(src);
  EXPECT_FALSE(probe.diag.HasErrors()) << src;
  EXPECT_TRUE(probe.ProbeOpens()) << src;
}

TEST(ProtectDataDecryptKeySyntax, TheKeywordAloneCarriesNoKey) {
  ExpectTheHeldKeyStillChosen("`pragma protect data_decrypt_key\n");
}

TEST(ProtectDataDecryptKeySyntax, TheKeywordAloneEndsAtTheComma) {
  ExpectTheBlockReadUnderMethod(
      "`pragma protect data_decrypt_key, data_method=\"aes192-cbc\"\n",
      "aes192-cbc");
}

TEST(ProtectDataDecryptKeySyntax, ALongerNameOpeningWithItIsADifferentName) {
  ExpectTheHeldKeyStillChosen(
      "`pragma protect data_keyname=\"k\"\n"
      "`pragma protect data_decrypt_key_theirs=\"k\"\n");
}

TEST(ProtectDataDecryptKeySyntax, TheKeywordCarryingAValueSpeaksForNoLine) {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Preprocessor pp(mgr, diag, PreprocConfig{});
  std::string read = pp.Preprocess(
      mgr.AddFile("<test>",
                  "`pragma protect begin_protected\n"
                  "`pragma protect data_decrypt_key=\"stated-here\"\n"
                  "wire beneath_w;\n"
                  "`pragma protect end_protected\n"));
  EXPECT_NE(read.find("wire beneath_w;"), std::string::npos) << read;
}

}  // namespace
