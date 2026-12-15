#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_preprocessor.h"
#include "helpers_keyword_probe.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

struct ProtectDataPublicKeySyntaxTest : ::testing::Test {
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

TEST_F(ProtectDataPublicKeySyntaxTest, PragmaProtectDataPublicKeyConsumed) {
  auto result = Preprocess("`pragma protect data_public_key\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
}

TEST_F(ProtectDataPublicKeySyntaxTest,
       DataPublicKeyDirectiveStrippedSurroundingTextKept) {
  auto result =
      Preprocess("module m;\n`pragma protect data_public_key\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

constexpr std::string_view kOwnerLine =
    "`pragma protect data_keyowner=\"probe-owner\"\n";

void ExpectTheNameAfterTheOwnerRead(const std::string& directive) {
  KeywordProbe probe(HoldingTheProbeKeyAs(kProbeOwner, "acme-2026"));
  probe.Read(std::string(kOwnerLine) + directive);
  EXPECT_TRUE(ReportedError(
      probe.diag.Diagnostics(),
      "protect pragma data_keyname names no key held by the data_keyowner in "
      "effect",
      2, "34.5.12"))
      << directive;
}

TEST(ProtectDataPublicKeySyntax, TheKeywordStandsAloneAndDesignatesNothing) {
  PreprocFixture f;
  std::string read = Preprocess("`pragma protect data_public_key\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(read.find("data_public_key"), std::string::npos);
}

TEST(ProtectDataPublicKeySyntax, TheKeywordStandsAloneAmongOtherExpressions) {
  ExpectTheNameAfterTheOwnerRead(
      "`pragma protect data_public_key, data_keyname=\"unheld\"\n");
}

TEST(ProtectDataPublicKeySyntax, TheKeywordStandsAloneLastInAList) {
  ExpectTheNameAfterTheOwnerRead(
      "`pragma protect data_keyname=\"unheld\", data_public_key\n");
}

TEST(ProtectDataPublicKeySyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect data_public_key =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

TEST(ProtectDataPublicKeySyntax, ANameMerelyOpeningWithTheKeywordIsNotIt) {
  KeywordProbe probe(HoldingTheProbeKeyAs(kProbeOwner, "k"));
  probe.Read(std::string(kOwnerLine) +
             "`pragma protect data_public_key_of_theirs=\"k\"\n");
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_TRUE(probe.ProbeStaysSealed());
}

TEST(ProtectDataPublicKeySyntax, TheKeywordCarryingAValueSpeaksForNoLine) {
  PreprocFixture f;
  std::string read = Preprocess(
      "`pragma protect begin_protected\n"
      "`pragma protect data_public_key=\"stated-here\"\n"
      "wire beneath_w;\n"
      "`pragma protect end_protected\n",
      f);
  EXPECT_NE(read.find("wire beneath_w;"), std::string::npos) << read;
}

}  // namespace
