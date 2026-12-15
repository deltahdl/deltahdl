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

struct ProtectDataKeynameSyntaxTest : ::testing::Test {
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

TEST_F(ProtectDataKeynameSyntaxTest, PragmaProtectDataKeynameConsumed) {
  auto result = Preprocess("`pragma protect data_keyname = \"primary-key\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("primary-key"), std::string::npos);
}

TEST_F(ProtectDataKeynameSyntaxTest,
       DataKeynameDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect data_keyname = \"primary-key\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

TEST_F(ProtectDataKeynameSyntaxTest,
       DataKeynameStringArgumentWithSpacesConsumed) {
  auto result = Preprocess("`pragma protect data_keyname = \"my key name\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("my key name"), std::string::npos);
}

std::string NamesKey(std::string_view value) {
  std::string directive = "`pragma protect data_keyowner=\"probe-owner\"\n";
  directive.append("`pragma protect data_keyname=").append(value).append("\n");
  return directive;
}

void ExpectTheNameToChooseTheKey(std::string_view name,
                                 const std::string& src) {
  KeywordProbe probe(HoldingTheProbeKeyAs(kProbeOwner, name));
  probe.Read(src);
  EXPECT_FALSE(probe.diag.HasErrors()) << src;
  EXPECT_TRUE(probe.ProbeOpens()) << src;
}

TEST(ProtectDataKeynameSyntax, TheStringAgainstTheKeywordNamesTheKey) {
  ExpectTheNameToChooseTheKey("acme-2026", NamesKey("\"acme-2026\""));
}

TEST(ProtectDataKeynameSyntax, AKeyNameHoldingSpacesIsOneValue) {
  ExpectTheNameToChooseTheKey("the 2026 signing key",
                              NamesKey("\"the 2026 signing key\""));
}

TEST(ProtectDataKeynameSyntax, ABareIdentifierIsOneWrittenThingToo) {
  ExpectTheNameToChooseTheKey("acme_2026", NamesKey("acme_2026"));
}

TEST(ProtectDataKeynameSyntax, AListLeavesTheKeyAlreadyNamedStanding) {
  std::string src =
      "`pragma protect data_keyname=\"acme-2026\"\n"
      "`pragma protect data_keyname=(held_by=\"acme\")\n"
      "`pragma protect data_keyowner=\"probe-owner\"\n";
  ExpectTheNameToChooseTheKey("acme-2026", src);
}

TEST(ProtectDataKeynameSyntax, AListOnItsOwnNamesNoKey) {
  KeywordProbe probe(HoldingTheProbeKeyAs(kProbeOwner, "(held_by=\"acme\")"));
  probe.Read(
      "`pragma protect data_keyname=(held_by=\"acme\")\n"
      "`pragma protect data_keyowner=\"probe-owner\"\n");
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_TRUE(probe.ProbeStaysSealed());
}

TEST(ProtectDataKeynameSyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect data_keyname =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

}  // namespace
