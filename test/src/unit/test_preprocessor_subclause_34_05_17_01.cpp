#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_keyword_probe.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

struct ProtectDigestKeyMethodSyntaxTest : ::testing::Test {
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

TEST_F(ProtectDigestKeyMethodSyntaxTest, PragmaProtectDigestKeyMethodConsumed) {
  auto result = Preprocess("`pragma protect digest_key_method = \"sha256\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("sha256"), std::string::npos);
}

TEST_F(ProtectDigestKeyMethodSyntaxTest,
       DigestKeyMethodDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect digest_key_method = \"sha256\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

TEST_F(ProtectDigestKeyMethodSyntaxTest,
       DigestKeyMethodStringArgumentWithSpacesConsumed) {
  auto result =
      Preprocess("`pragma protect digest_key_method = \"rsa pss sha512\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("rsa pss sha512"), std::string::npos);
}

std::string StatesKeyMethod(std::string_view value) {
  std::string directive = "`pragma protect digest_key_method=";
  directive.append(value).append("\n");
  return directive;
}

std::string UnderDesCbcStatingNoKeyMethod() {
  return LeavingOutEvery(
      AlteredDigestEnvelope(StatesKeyMethod("\"des-cbc\""), "des-cbc"),
      "`pragma protect digest_key_method=");
}

void ExpectTheDigestReadUnderDesCbc(const std::string& src,
                                    const std::string& envelope) {
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  probe.Read(src);
  EXPECT_TRUE(probe.Opens(envelope)) << src;
  EXPECT_TRUE(ReportsTheDigestAltered(probe.diag, envelope)) << src;
}

TEST(ProtectDigestKeyMethodSyntax,
     TheStringAgainstTheKeywordStatesTheAlgorithm) {
  ExpectTheDigestReadUnderDesCbc(StatesKeyMethod("\"des-cbc\""),
                                 UnderDesCbcStatingNoKeyMethod());
}

TEST(ProtectDigestKeyMethodSyntax, ABareIdentifierIsOneWrittenThingToo) {
  KeywordProbe probe(StatesKeyMethod("rsa"));
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_EQ(probe.text.find("rsa"), std::string::npos) << probe.text;
}

TEST(ProtectDigestKeyMethodSyntax, AListLeavesTheAlgorithmAlreadyStated) {
  std::string src = StatesKeyMethod("\"des-cbc\"");
  src += StatesKeyMethod("(padding=\"pss\")");
  ExpectTheDigestReadUnderDesCbc(src, UnderDesCbcStatingNoKeyMethod());
}

TEST(ProtectDigestKeyMethodSyntax, AListOnItsOwnStatesNoAlgorithm) {
  ExpectTheDigestReadUnderDesCbc(
      StatesKeyMethod("(padding=\"pss\")"),
      AlteredDigestEnvelope("`pragma protect data_method=\"des-cbc\"\n",
                            "des-cbc"));
}

}  // namespace
