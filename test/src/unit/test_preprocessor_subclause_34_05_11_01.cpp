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

struct ProtectDataMethodSyntaxTest : ::testing::Test {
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

TEST_F(ProtectDataMethodSyntaxTest, PragmaProtectDataMethodConsumed) {
  auto result = Preprocess("`pragma protect data_method = \"aes128-cbc\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("aes128-cbc"), std::string::npos);
}

TEST_F(ProtectDataMethodSyntaxTest,
       DataMethodDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect data_method = \"aes128-cbc\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

TEST_F(ProtectDataMethodSyntaxTest,
       DataMethodStringArgumentWithSpacesConsumed) {
  auto result =
      Preprocess("`pragma protect data_method = \"my custom cipher\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("my custom cipher"), std::string::npos);
}

std::string StatesMethod(std::string_view value) {
  std::string directive = "`pragma protect data_method=";
  directive.append(value).append("\n");
  return directive;
}

TEST(ProtectDataMethodSyntax, TheStringAgainstTheKeywordStatesTheAlgorithm) {
  ExpectTheBlockReadUnderMethod(StatesMethod("\"aes128-cbc\""), "aes128-cbc");
}

TEST(ProtectDataMethodSyntax, AnAlgorithmNameHoldingSpacesIsOneValue) {
  ExpectTheBlockReadUnderMethod(StatesMethod("\"my custom cipher\""),
                                "my custom cipher");
}

TEST(ProtectDataMethodSyntax, ABareIdentifierIsOneWrittenThingToo) {
  ExpectTheBlockReadUnderMethod(StatesMethod("aes128_cbc"), "aes128_cbc");
}

TEST(ProtectDataMethodSyntax, AListLeavesTheAlgorithmAlreadyStatedStanding) {
  std::string src = StatesMethod("\"aes128-cbc\"");
  src += StatesMethod("(enctype=\"base64\")");
  ExpectTheBlockReadUnderMethod(src, "aes128-cbc");
}

TEST(ProtectDataMethodSyntax, AListOnItsOwnStatesNoAlgorithm) {
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  probe.Read(StatesMethod("(enctype=\"base64\")"));
  EXPECT_TRUE(probe.Opens(ProbeWithoutItsMethod()));
  EXPECT_FALSE(probe.diag.HasErrors());
}

TEST(ProtectDataMethodSyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect data_method =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

}  // namespace
