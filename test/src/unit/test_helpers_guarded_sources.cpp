#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include <string>
#include <utility>

#include "fixture_evaluator.h"
#include "fixture_mapped_unit.h"
#include "helpers_altered_digest.h"
#include "helpers_begin_keywords_token_kind.h"
#include "helpers_encrypting_run.h"
#include "helpers_envelope_probe.h"
#include "helpers_fsm_pragma_lexing.h"
#include "helpers_keyword_probe.h"
#include "helpers_keyword_version.h"
#include "helpers_preprocessed_token_kinds.h"
#include "helpers_preprocessor_directive_run.h"
#include "helpers_read_under_keys.h"
#include "lexer/token.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

namespace {

constexpr const char* kIllegalDigit = "4'b2";
constexpr const char* kLexicalReport = "illegal digit for specified base";

constexpr const char* kUnknownVersion =
    "`begin_keywords \"none\"\n"
    "`end_keywords\n";
constexpr const char* kVersionReport = "line 1: unrecognized version specifier";

void ParseAnExpressionNobodyReads() {
  EvalFixture f;
  ParseExprFrom(kIllegalDigit, f);
}

TEST(GuardedSources, AParameterValuesErrorFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(ParseAnExpressionNobodyReads(), kLexicalReport);
}

TEST(GuardedSources, ALexedSourcesErrorFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(KindsOf(kIllegalDigit, kIllegalDigit),
                          kLexicalReport);
  EXPECT_NONFATAL_FAILURE(KindInRegion("1364-2005", kIllegalDigit),
                          kLexicalReport);
  EXPECT_NONFATAL_FAILURE(
      ExpectBeginKeywordsTokenKind("1364-2005", kIllegalDigit,
                                   TokenKind::kIntLiteral),
      kLexicalReport);
}

TEST(GuardedSources, AKnownSpecifierTakenForAnUnknownOneFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(KindAfterUnknownSpecifier("1364-2005", "logic"),
                          "unrecognized version specifier: \"1364-2005\"");
}

TEST(GuardedSources, AnFsmPragmaSourcesErrorFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(CollectFsmPragmas(kIllegalDigit), kLexicalReport);
  EXPECT_NONFATAL_FAILURE(CollectIdentifiers(kIllegalDigit), kLexicalReport);
  EXPECT_NONFATAL_FAILURE(NamesFollowingEnumPragma(kIllegalDigit),
                          kLexicalReport);
  EXPECT_NONFATAL_FAILURE(KindBeforeEnumPragma(kIllegalDigit), kLexicalReport);
}

void TagAUnitNobodyReads() {
  MappedUnit run("library rtlLib *.v;\n");
  run.Tag("module m;\n  logic x\nendmodule\n", {});
}

TEST(GuardedSources, AMapOrUnitsErrorFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(MappedUnit("module\n"),
                          "expected library declaration");
  EXPECT_NONFATAL_FAILURE(TagAUnitNobodyReads(),
                          "line 3: expected ';', got 'endmodule'");
}

TEST(GuardedSources, APreprocessedSourcesErrorFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(DirectiveRun{kUnknownVersion}, kVersionReport);
  EXPECT_NONFATAL_FAILURE(KeywordProbe{std::string(kUnknownVersion)},
                          kVersionReport);
  EXPECT_NONFATAL_FAILURE((ReadUnderTheKey{kUnknownVersion, "key"}),
                          kVersionReport);
  EXPECT_NONFATAL_FAILURE((ReadUnderKeys{kUnknownVersion, ProtectKeyList()}),
                          kVersionReport);
}

TEST(GuardedSources, AProbedSourcesErrorFailsTheCaseNobodyElseReadsItIn) {
  EXPECT_NONFATAL_FAILURE(OpenEnvelopesAfter(kUnknownVersion), kVersionReport);
  EXPECT_EQ(OpenEnvelopesAfter(kUnknownVersion, {}, "<test>",
                               SourceErrors::kReadByTheCaller)
                .encryption,
            0U);
}

constexpr const char* kRegion =
    "`pragma protect begin\n"
    "module m; endmodule\n"
    "`pragma protect end\n";

TEST(GuardedSources, AnExpectedSealingReportNotDrawnFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(
      EncryptingRunThatReports(kRegion, "", ProtectKeyList(),
                               {RegionLeftUnencrypted(2)}),
      "no error containing \"protect pragma encryption envelope has no key");
}

TEST(GuardedSources, ASealingReportTheCaseDoesNotExpectFailsIt) {
  EXPECT_NONFATAL_FAILURE(
      EncryptingRunThatReports(kRegion, "", ProtectKeyList(), {}),
      "diag.ErrorCount()");
}

void ReadAnEnvelopeUnderItsOwnKey() {
  PreprocConfig config;
  config.protect_key = "key";
  EXPECT_FALSE(StaysSealedUnder(EncryptingRun(kRegion, "key"),
                                std::move(config), "module m"));
}

TEST(GuardedSources, AnEnvelopeExpectedSealedThatOpensFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(ReadAnEnvelopeUnderItsOwnKey(),
                          "data block cannot be decrypted");
}

TEST(GuardedSources, AnEnvelopeThatOpensIsNotSealed) {
  KeywordProbe probe(ProbeNames());
  EXPECT_FALSE(probe.ProbeStaysSealed());
  EXPECT_FALSE(KeyBlockStaysSealedAfter(
      ProbeKeyNames(), HoldingTheProbeKeyAs(kProbeOwner, kProbeKeyName)));
}

TEST(GuardedSources, AnEncryptedSourcesErrorFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(EncryptingRun("`pragma protect data_method=\"none\"\n"
                                        "`pragma protect begin\n"
                                        "module m; endmodule\n"
                                        "`pragma protect end\n",
                                        "key"),
                          "line 1: protect pragma");
}

}  // namespace
