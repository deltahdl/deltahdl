#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_keyword_probe.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

struct ProtectResetSyntaxTest : ::testing::Test {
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

TEST_F(ProtectResetSyntaxTest, PragmaProtectResetConsumed) {
  auto result = Preprocess("`pragma protect reset\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("reset"), std::string::npos);
}

TEST_F(ProtectResetSyntaxTest, ResetDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess("module m;\n`pragma protect reset\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

std::string Directive(std::string_view expressions) {
  std::string text = "`pragma protect ";
  text.append(expressions).append("\n");
  return text;
}

bool ProbeOpensAfterItsNamesAnd(const std::string& written) {
  KeywordProbe probe;
  probe.Read(ProbeNames() + written);
  EXPECT_FALSE(probe.diag.HasErrors()) << written;
  return probe.ProbeOpens();
}

void ExpectTheProbeSealedAfterItsNamesAnd(const std::string& written) {
  KeywordProbe probe;
  probe.Read(ProbeNames() + written);
  EXPECT_FALSE(probe.diag.HasErrors()) << written;
  EXPECT_TRUE(probe.ProbeStaysSealed()) << written;
}

TEST(ProtectResetSyntax, TheKeywordStandingAloneIsTheSpellingThatRestores) {
  EXPECT_TRUE(ProbeOpensAfterItsNamesAnd(""));
  ExpectTheProbeSealedAfterItsNamesAnd(Directive(kResetKeyword));
}

TEST(ProtectResetSyntax, AValueWrittenAgainstTheKeywordRestoresNothing) {
  EXPECT_TRUE(ProbeOpensAfterItsNamesAnd(Directive("reset=\"now\"")));
}

TEST(ProtectResetSyntax, AListWrittenAgainstTheKeywordRestoresNothing) {
  EXPECT_TRUE(ProbeOpensAfterItsNamesAnd(Directive("reset=(all=\"yes\")")));
}

TEST(ProtectResetSyntax, ANameMerelyOpeningWithTheKeywordIsNotIt) {
  EXPECT_TRUE(ProbeOpensAfterItsNamesAnd(Directive("resets")));
}

TEST(ProtectResetSyntax, AnEscapedSpellingOfTheKeywordIsNotIt) {
  EXPECT_TRUE(ProbeOpensAfterItsNamesAnd(Directive("\\reset")));
}

TEST(ProtectResetSyntax, TheKeywordIsStillItselfBesideAnotherExpression) {
  std::string beside = "reset, data_keyowner=\"";
  beside.append(kProbeOwner).append("\"");
  std::string name_after = "data_keyname=\"";
  name_after.append(kProbeKeyName).append("\"");
  ExpectTheProbeSealedAfterItsNamesAnd(Directive(beside));
  EXPECT_TRUE(
      ProbeOpensAfterItsNamesAnd(Directive(beside) + Directive(name_after)));
}

}  // namespace
