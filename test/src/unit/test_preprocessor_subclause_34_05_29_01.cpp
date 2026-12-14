#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_preprocessor.h"
#include "helpers_keyword_probe.h"
#include "helpers_reported_error.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"
#include "preprocessor/protect_license.h"

using namespace delta;

struct ProtectRuntimeLicenseSyntaxTest : ::testing::Test {
 protected:
  std::string Preprocess(const std::string& src) {
    auto fid = mgr_.AddFile("<test>", src);
    Preprocessor pp(mgr_, diag_, config_);
    return pp.Preprocess(fid);
  }

  SourceManager mgr_;
  DiagEngine diag_{mgr_};
  PreprocConfig config_;
};

namespace {

TEST_F(ProtectRuntimeLicenseSyntaxTest, PragmaProtectRuntimeLicenseConsumed) {
  auto result = Preprocess(
      "`pragma protect runtime_license = ( library = \"liblic.so\" , entry = "
      "\"check\" , feature = \"core\" , exit = \"release\" , match = 1 )\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("runtime_license"), std::string::npos);
  EXPECT_EQ(result.find("liblic.so"), std::string::npos);
}

TEST_F(ProtectRuntimeLicenseSyntaxTest,
       RuntimeLicenseDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n"
      "`pragma protect runtime_license = ( library = \"liblic.so\" , entry = "
      "\"check\" , feature = \"core\" )\n"
      "endmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("liblic.so"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

TEST_F(ProtectRuntimeLicenseSyntaxTest,
       RuntimeLicenseMatchWithoutExitConsumed) {
  auto result = Preprocess(
      "`pragma protect runtime_license = ( library = \"liblic.so\" , entry = "
      "\"check\" , feature = \"core\" , match = 0 )\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("match"), std::string::npos);
}

TEST_F(ProtectRuntimeLicenseSyntaxTest,
       RuntimeLicenseExitWithoutMatchConsumed) {
  auto result = Preprocess(
      "`pragma protect runtime_license = ( library = \"liblic.so\" , entry = "
      "\"check\" , feature = \"core\" , exit = \"release\" )\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("release"), std::string::npos);
}

std::string LicenseList(std::string_view after) {
  std::string list = "(library=\"liblic.so\", entry=\"checkout\", ";
  list.append("feature=\"simulate\"").append(after).append(")");
  return list;
}

std::string StatesLicense(std::string_view list) {
  std::string directive = "`pragma protect runtime_license=";
  directive.append(list).append("\n");
  return directive;
}

std::vector<ProtectLicense> LicensesAfter(const std::string& described) {
  KeywordProbe probe(HoldingTheProbeKeyAlone());
  EXPECT_TRUE(probe.Opens(ProbeEnvelope(described))) << described;
  EXPECT_FALSE(probe.diag.HasErrors()) << described;
  std::vector<ProtectLicense> recorded;
  for (const ProtectRuntimeLicense& found : probe.pp.RuntimeLicenses()) {
    recorded.push_back(found.license);
  }
  return recorded;
}

void ExpectTheLicense(const std::vector<ProtectLicense>& found,
                      std::string_view exit, uint64_t match) {
  ASSERT_EQ(found.size(), 1U);
  EXPECT_EQ(found[0].library, "liblic.so");
  EXPECT_EQ(found[0].entry, "checkout");
  EXPECT_EQ(found[0].feature, "simulate");
  EXPECT_EQ(found[0].has_exit, !exit.empty());
  EXPECT_EQ(found[0].exit, exit);
  EXPECT_EQ(found[0].has_match, match != 0);
  EXPECT_EQ(found[0].match, match);
}

TEST(ProtectRuntimeLicenseSyntax, TheValueIsTheListTheSubclauseSpells) {
  ExpectTheLicense(LicensesAfter(StatesLicense(LicenseList(""))), "", 0);
}

TEST(ProtectRuntimeLicenseSyntax, EitherOptionalNameMayStandAlone) {
  ExpectTheLicense(
      LicensesAfter(StatesLicense(LicenseList(", exit=\"release\""))),
      "release", 0);
  ExpectTheLicense(LicensesAfter(StatesLicense(LicenseList(", match=1"))), "",
                   1);
  ExpectTheLicense(
      LicensesAfter(StatesLicense(LicenseList(", exit=\"release\", match=1"))),
      "release", 1);
}

TEST(ProtectRuntimeLicenseSyntax, TheCommasInsideTheListAreTheValuesOwn) {
  std::string src = "`pragma protect runtime_license=";
  src.append(LicenseList(", match=1")).append(", author=\"acme\"\n");
  ExpectTheLicense(LicensesAfter(src), "", 1);
}

TEST(ProtectRuntimeLicenseSyntax, TheListReadsTheSameWrittenLast) {
  std::string src = "`pragma protect author=\"acme\", runtime_license=";
  src.append(LicenseList("")).append("\n");
  ExpectTheLicense(LicensesAfter(src), "", 0);
}

TEST(ProtectRuntimeLicenseSyntax, AStringAgainstTheKeywordIsNotTheList) {
  PreprocFixture f;
  Preprocess("`pragma protect runtime_license=\"liblic.so\"\n", f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "protect pragma runtime_license expression is written "
                    "as a library, an entry and a feature, each "
                    "against a string",
                    1, "34.5.29.1"));
}

TEST(ProtectRuntimeLicenseSyntax, AnEmptyListIsNoValue) {
  PreprocFixture f;
  Preprocess("`pragma protect runtime_license=()\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

TEST(ProtectRuntimeLicenseSyntax, AnEqualsWithNoValueAfterItIsNoExpression) {
  PreprocFixture f;
  Preprocess("`pragma protect runtime_license =\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

TEST(ProtectRuntimeLicenseSyntax, AListLeftUnclosedIsNoValue) {
  PreprocFixture f;
  Preprocess("`pragma protect runtime_license=(library=\"liblic.so\"\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "malformed pragma_expression after pragma_name", 1,
                            "22.11"));
}

TEST(ProtectRuntimeLicenseSyntax, ANameMerelyOpeningWithTheKeywordIsNotIt) {
  EXPECT_TRUE(
      LicensesAfter("`pragma protect runtime_licenses=(library=\"l\")\n")
          .empty());
}

TEST(ProtectRuntimeLicenseSyntax, EveryNameOfTheListSurvivesTheKeywordArray) {
  ExpectTheLicense(
      LicensesAfter(StatesLicense(LicenseList(", exit=\"revoke\", match=7"))),
      "revoke", 7);
}

TEST(ProtectRuntimeLicenseSyntax, TheFiveNamesAreReadOutOfTheList) {
  ProtectLicense license =
      ParseProtectLicense(LicenseList(", exit=\"revoke\", match=7"));
  ASSERT_TRUE(license.stated);
  EXPECT_EQ(license.library, "liblic.so");
  EXPECT_EQ(license.entry, "checkout");
  EXPECT_EQ(license.feature, "simulate");
  EXPECT_TRUE(license.has_exit);
  EXPECT_EQ(license.exit, "revoke");
  EXPECT_TRUE(license.has_match);
  EXPECT_EQ(license.match, 7U);
}

TEST(ProtectRuntimeLicenseSyntax,
     TheNamesAreReadForThemselvesWhateverTheOrder) {
  ProtectLicense license = ParseProtectLicense(
      "(match=7, exit=\"revoke\", feature=\"simulate\", "
      "entry=\"checkout\", library=\"liblic.so\")");
  ASSERT_TRUE(license.stated);
  EXPECT_EQ(license.library, "liblic.so");
  EXPECT_EQ(license.entry, "checkout");
  EXPECT_EQ(license.feature, "simulate");
}

TEST(ProtectRuntimeLicenseSyntax,
     TheOptionalNamesAreAbsentWhereTheTextOmitsThem) {
  ProtectLicense license = ParseProtectLicense(LicenseList(""));
  ASSERT_TRUE(license.stated);
  EXPECT_FALSE(license.has_exit);
  EXPECT_FALSE(license.has_match);
}

TEST(ProtectRuntimeLicenseSyntax, AListShortOfARequiredNameStatesNoLicence) {
  EXPECT_FALSE(
      ParseProtectLicense("(entry=\"checkout\", feature=\"simulate\")").stated);
  EXPECT_FALSE(
      ParseProtectLicense("(library=\"liblic.so\", feature=\"simulate\")")
          .stated);
  EXPECT_FALSE(
      ParseProtectLicense("(library=\"liblic.so\", entry=\"checkout\")")
          .stated);
}

TEST(ProtectRuntimeLicenseSyntax, ALibraryWrittenAsABareWordNamesNoLibrary) {
  EXPECT_FALSE(ParseProtectLicense("(library=liblic.so, entry=\"checkout\", "
                                   "feature=\"simulate\")")
                   .stated);
}

TEST(ProtectRuntimeLicenseSyntax, AMatchWrittenAsAStringStatesNoNumber) {
  ProtectLicense license = ParseProtectLicense(LicenseList(", match=\"7\""));
  ASSERT_TRUE(license.stated);
  EXPECT_FALSE(license.has_match);
}

TEST(ProtectRuntimeLicenseSyntax, AListShortOfARequiredNameIsReported) {
  PreprocFixture f;
  Preprocess(
      "`pragma protect runtime_license=(library=\"liblic.so\", "
      "entry=\"checkout\")\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "protect pragma runtime_license expression is written "
                    "as a library, an entry and a feature, each "
                    "against a string",
                    1, "34.5.29.1"));
}

}  // namespace
