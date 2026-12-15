#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_encrypting_run.h"
#include "helpers_envelope_probe.h"
#include "helpers_keyword_probe.h"
#include "helpers_preprocessor_directive_run.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"
#include "preprocessor/protect_viewport.h"

using namespace delta;
namespace {

constexpr std::string_view kTabulatedNames[] = {"begin",
                                                "end",
                                                "begin_protected",
                                                "end_protected",
                                                "author",
                                                "author_info",
                                                "encrypt_agent",
                                                "encrypt_agent_info",
                                                "encoding",
                                                "data_keyowner",
                                                "data_method",
                                                "data_keyname",
                                                "data_public_key",
                                                "data_decrypt_key",
                                                "data_block",
                                                "digest_keyowner",
                                                "digest_key_method",
                                                "digest_keyname",
                                                "digest_public_key",
                                                "digest_decrypt_key",
                                                "digest_method",
                                                "digest_block",
                                                "key_keyowner",
                                                "key_method",
                                                "key_keyname",
                                                "key_public_key",
                                                "key_block",
                                                "decrypt_license",
                                                "runtime_license",
                                                "comment",
                                                "reset",
                                                "viewport"};

constexpr std::string_view kAuthorKey = "acme-exchange-key";

PreprocConfig KeyConfig(std::string_view key) {
  PreprocConfig config;
  config.protect_key = key;
  return config;
}

std::string Encrypted(const std::string& src) {
  return EncryptingRun(src, kAuthorKey);
}

size_t Occurrences(std::string_view text, std::string_view needle) {
  size_t count = 0;
  size_t pos = text.find(needle);
  while (pos != std::string_view::npos) {
    ++count;
    pos = text.find(needle, pos + needle.size());
  }
  return count;
}

struct ReadBackWithKey {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  Preprocessor pp;
  std::string text;

  ReadBackWithKey(const std::string& src, std::string_view key)
      : pp(mgr, diag, KeyConfig(key)) {
    text = pp.Preprocess(mgr.AddFile("<test>", src));
  }
};

TEST(ProtectPragmaDirectives, EveryNameTheTableListsIsAKeyword) {
  for (std::string_view name : kTabulatedNames) {
    EXPECT_TRUE(IsProtectPragmaKeyword(name)) << name;
  }
}

std::string SourceWriting(std::string_view keyword) {
  if (IsProtectStringValuedKeyword(keyword)) {
    return "`pragma protect " + std::string(keyword) + "=\"acme\"\n";
  }
  if (keyword == "encoding") {
    return "`pragma protect encoding=(enctype=\"raw\")\n";
  }
  if (keyword == "decrypt_license" || keyword == "runtime_license") {
    return "`pragma protect " + std::string(keyword) +
           " = ( library = \"liblic.so\" , entry = \"check\" , feature = "
           "\"core\" )\n";
  }
  if (keyword != kViewportKeyword) {
    return "`pragma protect " + std::string(keyword) + "\n";
  }
  return "`pragma protect begin_protected\n"
         "`pragma protect viewport = ( object = \"top.dut.mem\" , "
         "access = \"read-only\" )\n"
         "`pragma protect end_protected\n";
}

TEST(ProtectPragmaDirectives, EveryTabulatedNameIsReadFromASourceUnreported) {
  for (std::string_view name : kTabulatedNames) {
    DirectiveRun run(SourceWriting(name));
    EXPECT_FALSE(run.diag.HasErrors()) << name;
  }
}

void ExpectTheNamesToChooseTheKey(const std::string& src) {
  KeywordProbe probe(src);
  EXPECT_FALSE(probe.diag.HasErrors()) << src;
  EXPECT_TRUE(probe.ProbeOpens()) << src;
}

void ExpectTheNamesToChooseNoKey(const std::string& src) {
  KeywordProbe probe(src);
  EXPECT_FALSE(probe.diag.HasErrors()) << src;
  EXPECT_TRUE(probe.ProbeStaysSealed()) << src;
}

TEST(ProtectPragmaDirectives, ATabulatedKeywordIsPutInEffect) {
  ExpectTheNamesToChooseTheKey(ProbeNames());
}

TEST(ProtectPragmaDirectives, AKeywordWithAnIdentifierValueIsPutInEffect) {
  ExpectTheNamesToChooseTheKey(ProbeNamesWriting(kProbeKeyName));
}

TEST(ProtectPragmaDirectives, AKeywordWithANumberValueIsPutInEffect) {
  ExpectTheNamesToChooseTheKey(ProbeNamesWriting(kProbeNumberName));
}

TEST(ProtectPragmaDirectives, AKeywordWithAnEscapedIdentifierValueIsInEffect) {
  std::string escaped(kProbeEscapedName);
  ExpectTheNamesToChooseTheKey(ProbeNamesWriting(escaped + " "));
}

TEST(ProtectPragmaDirectives,
     ABareEscapedSpellingOfATabulatedNameIsUnreported) {
  DirectiveRun run("`pragma protect \\data_method\n");
  EXPECT_FALSE(run.diag.HasErrors());
}

TEST(ProtectPragmaDirectives, AMisspeltKeywordIsNotTheNameItResembles) {
  ExpectTheNamesToChooseNoKey(
      "`pragma protect data_keyowner=\"probe-owner\", "
      "data_keynam=\"probe_name\"\n");
}

TEST(ProtectPragmaDirectives, ATabulatedNameUnderAnotherPragmaIsNotApplied) {
  ExpectTheNamesToChooseNoKey(
      "`pragma protect data_keyowner=\"probe-owner\"\n"
      "`pragma acme_tool data_keyname=\"probe_name\"\n");
}

TEST(ProtectPragmaDirectives, ATabulatedNameInsideAValueIsNotTheDirectives) {
  ExpectTheNamesToChooseNoKey(
      "`pragma protect data_keyowner=\"probe-owner\", "
      "encoding=(enctype=\"raw\", data_keyname=\"probe_name\")\n");
}

TEST(ProtectPragmaDirectives, AnUntabulatedNameWrittenBareIsAppliedByNothing) {
  ExpectTheNamesToChooseTheKey(ProbeNames() +
                               "`pragma protect acme_keyowner\n");
}

TEST(ProtectPragmaDirectives, TheNamesInsideAValueAreNotTabulated) {
  EXPECT_FALSE(IsProtectPragmaKeyword("enctype"));
  EXPECT_FALSE(IsProtectPragmaKeyword("line_length"));
  EXPECT_FALSE(IsProtectPragmaKeyword("bytes"));
  EXPECT_FALSE(IsProtectPragmaKeyword("object"));
  EXPECT_FALSE(IsProtectPragmaKeyword("access"));
  EXPECT_FALSE(IsProtectPragmaKeyword("library"));
  EXPECT_FALSE(IsProtectPragmaKeyword("entry"));
  EXPECT_FALSE(IsProtectPragmaKeyword("feature"));
  EXPECT_FALSE(IsProtectPragmaKeyword("exit"));
  EXPECT_FALSE(IsProtectPragmaKeyword("match"));
}

TEST(ProtectPragmaDirectives, AValuesOwnNameIsNotAppliedAsAKeyword) {
  ExpectTheNamesToChooseTheKey(ProbeNames() +
                               "`pragma protect enctype=\"raw\"\n");
}

TEST(ProtectPragmaDirectives, ThePragmaNameIsNotOneOfTheKeywords) {
  EXPECT_FALSE(IsProtectPragmaKeyword("protect"));
  EXPECT_FALSE(IsProtectPragmaKeyword("pragma"));
}

TEST(ProtectPragmaDirectives, OneNameWithTwoExpressionsDoesTwoThings) {
  EXPECT_EQ(OpenEnvelopesAfter("`pragma protect begin\n").encryption, 1U);
  EXPECT_EQ(OpenEnvelopesAfter(ProbeNames()).encryption, 0U);
  EXPECT_EQ(OpenEnvelopesAfter(ProbeNames()).decryption, 0U);
  ExpectTheNamesToChooseTheKey(ProbeNames());
}

TEST(ProtectPragmaDirectives, TheLaterExpressionOfAKeywordIsTheOneInEffect) {
  std::string decoy = ProbeNamesWriting("\"decoy_name\"");
  ExpectTheNamesToChooseTheKey(decoy + ProbeNames());
  ExpectTheNamesToChooseNoKey(ProbeNames() + decoy);
}

void ExpectTheKeywordToOutliveItsScope(const std::string& opening,
                                       const std::string& closing) {
  ExpectTheNamesToChooseTheKey(opening + ProbeNames() + closing);
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideAModuleOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope(
      "module m;\n"
      "  wire w;\n",
      "endmodule\n"
      "module n;\n"
      "  wire x;\n"
      "endmodule\n");
}

TEST(ProtectPragmaDirectives, AnEnvelopeSpansTheDeclarationsBetweenItsEnds) {
  const std::string kOpened =
      "module m;\n"
      "`pragma protect begin\n"
      "  wire w;\n"
      "endmodule\n"
      "module n;\n"
      "  wire x;\n";
  DirectiveRun run(kOpened + "`pragma protect end\nendmodule\n");
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_EQ(OpenEnvelopesAfter(kOpened).encryption, 1U);
  EXPECT_EQ(run.Open().encryption, 0U);
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideAPackageOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope(
      "package p;\n"
      "  parameter int W = 8;\n",
      "endpackage\n"
      "module m;\n"
      "endmodule\n");
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideAClassOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope(
      "class c;\n"
      "  int x;\n",
      "endclass\n"
      "module m;\n"
      "endmodule\n");
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideANamedBlockOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope(
      "module m;\n"
      "  initial begin : blk\n",
      "  end\n"
      "endmodule\n");
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideAnInterfaceOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope(
      "interface bus;\n"
      "  logic req;\n",
      "endinterface\n"
      "module m;\n"
      "endmodule\n");
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideAProgramOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope(
      "program pr;\n"
      "  int count;\n",
      "endprogram\n"
      "module m;\n"
      "endmodule\n");
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideAFunctionOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope(
      "module m;\n"
      "  function int five();\n",
      "    return 5;\n"
      "  endfunction\n"
      "endmodule\n");
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideATaskOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope(
      "module m;\n"
      "  task idle();\n",
      "  endtask\n"
      "endmodule\n");
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideACheckerOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope("checker watch(logic a);\n",
                                    "endchecker\n"
                                    "module m;\n"
                                    "endmodule\n");
}

TEST(ProtectPragmaDirectives, AKeywordWrittenInsideAGenerateBlockOutlivesIt) {
  ExpectTheKeywordToOutliveItsScope(
      "module m;\n"
      "  if (1) begin : g\n",
      "    wire w;\n"
      "  end\n"
      "endmodule\n");
}

TEST(ProtectPragmaDirectives, AnEnvelopeSpansAPackageAndAModule) {
  const std::string kOpened =
      "package p;\n"
      "`pragma protect begin\n"
      "  parameter int W = 8;\n"
      "endpackage\n"
      "module m;\n";
  DirectiveRun run(kOpened + "`pragma protect end\nendmodule\n");
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_EQ(OpenEnvelopesAfter(kOpened).encryption, 1U);
  EXPECT_EQ(run.Open().encryption, 0U);
}

TEST(ProtectPragmaDirectives, AKeywordFromOneInputFileIsInEffectInTheNext) {
  KeywordProbe probe;
  probe.Read(ProbeNames(), "first.sv");
  probe.Read("module m;\nendmodule\n", "second.sv");
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_TRUE(probe.ProbeOpens());
}

TEST(ProtectPragmaDirectives, AKeywordDoesNotReachASecondCompilationInput) {
  KeywordProbe first(ProbeNames());
  KeywordProbe second("module m;\nendmodule\n");
  EXPECT_TRUE(first.ProbeOpens());
  EXPECT_TRUE(second.ProbeStaysSealed());
}

TEST(ProtectPragmaDirectives, AnEnvelopeMissingAKeywordTakesItsDefault) {
  ExpectTheNamesToChooseNoKey(
      "`pragma protect begin_protected\n"
      "`pragma protect data_keyowner=\"probe-owner\"\n"
      "`pragma protect end_protected\n");
}

TEST(ProtectPragmaDirectives, AKeywordNeverWrittenHasItsDefault) {
  ExpectTheNamesToChooseNoKey(
      "`pragma protect begin_protected\n"
      "  wire w;\n"
      "`pragma protect end_protected\n");
}

TEST(ProtectPragmaDirectives, AKeywordWrittenAheadOfAnEnvelopeDescribesIt) {
  constexpr std::string_view kOpening = "`pragma protect begin_protected\n";
  std::string envelope = ProbeEnvelope();
  size_t opens = envelope.find(kOpening);
  ASSERT_NE(opens, std::string::npos);
  envelope.replace(opens, kOpening.size(),
                   "`pragma protect data_keyowner=\"probe-owner\", "
                   "data_keyname=\"probe_name\", begin_protected\n");
  KeywordProbe probe;
  EXPECT_TRUE(probe.Opens(envelope));
  EXPECT_FALSE(probe.diag.HasErrors());
}

TEST(ProtectPragmaDirectives, AKeywordOfOneEnvelopeIsInEffectForTheNext) {
  std::string src = "`pragma protect begin_protected\n" + ProbeNames() +
                    "`pragma protect end_protected\n";
  EXPECT_EQ(OpenEnvelopesAfter(src).decryption, 0U);
  ExpectTheNamesToChooseTheKey(src);
}

TEST(ProtectPragmaDirectives, AKeywordWrittenBetweenEnvelopesIsInEffect) {
  std::string src =
      "`pragma protect begin_protected\n"
      "`pragma protect end_protected\n" +
      ProbeNames() +
      "`pragma protect begin_protected\n"
      "  wire w;\n"
      "`pragma protect end_protected\n";
  EXPECT_EQ(OpenEnvelopesAfter(src).decryption, 0U);
  ExpectTheNamesToChooseTheKey(src);
}

TEST(ProtectPragmaDirectives, ADefaultedKeywordAndAnUnlistedNameDiffer) {
  ExpectTheNamesToChooseNoKey(
      "`pragma protect data_keyowner=\"probe-owner\", "
      "acme_keyname=\"probe_name\"\n");
  EXPECT_TRUE(IsProtectPragmaKeyword("data_keyname"));
  EXPECT_FALSE(IsProtectPragmaKeyword("acme_keyname"));
}

TEST(ProtectPragmaDirectives, ABareKeywordStatesNoValueForItsName) {
  ExpectTheNamesToChooseNoKey(
      "`pragma protect data_keyowner=\"probe-owner\"\n"
      "`pragma protect data_keyname\n");
}

TEST(ProtectPragmaDirectives, AnEmptyStringAgainstAKeywordIsReadUnreported) {
  DirectiveRun run("`pragma protect data_keyowner=\"\"\n");
  EXPECT_FALSE(run.diag.HasErrors());
}

TEST(ProtectPragmaDirectives, BareEnvelopeDelimitersOpenAndCloseUnreported) {
  DirectiveRun run(
      "`pragma protect begin_protected\n"
      "  wire w;\n"
      "`pragma protect end_protected\n");
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_EQ(run.Open().decryption, 0U);
}

TEST(ProtectPragmaDirectives, AWrittenEnvelopeCarriesItsOwnDescription) {
  constexpr std::string_view kBlockAnnouncement =
      "`pragma protect data_block\n";
  std::string written = Encrypted(
      "`pragma protect begin\n"
      "  initial result = 42;\n"
      "`pragma protect end\n");
  size_t opening = written.find("`pragma protect begin_protected");
  size_t agent = written.find("`pragma protect encrypt_agent=");
  size_t method = written.find("`pragma protect data_method=");
  size_t encoding = written.find("`pragma protect encoding=");
  size_t block = written.find(kBlockAnnouncement);
  EXPECT_NE(opening, std::string::npos);
  EXPECT_NE(agent, std::string::npos);
  EXPECT_NE(method, std::string::npos);
  EXPECT_NE(encoding, std::string::npos);
  EXPECT_NE(block, std::string::npos);
  EXPECT_LT(opening, agent);
  EXPECT_LT(agent, block);
  EXPECT_LT(method, block);
  EXPECT_LT(encoding, block);
}

TEST(ProtectPragmaDirectives, AResetFollowsAWrittenEnvelope) {
  std::string written = Encrypted(
      "`pragma protect begin\n"
      "  initial result = 42;\n"
      "`pragma protect end\n");
  size_t closing = written.find("`pragma protect end_protected");
  size_t reset = written.find("`pragma protect reset");
  EXPECT_NE(closing, std::string::npos);
  EXPECT_NE(reset, std::string::npos);
  EXPECT_LT(closing, reset);
}

TEST(ProtectPragmaDirectives, EveryWrittenEnvelopeCarriesItsOwn) {
  std::string written = Encrypted(
      "`pragma protect begin\n"
      "  initial first = 1;\n"
      "`pragma protect end\n"
      "`pragma protect begin\n"
      "  initial second = 2;\n"
      "`pragma protect end\n");
  EXPECT_EQ(Occurrences(written, "`pragma protect encrypt_agent="), 2U);
  EXPECT_EQ(Occurrences(written, "`pragma protect data_method="), 2U);
  EXPECT_EQ(Occurrences(written, "`pragma protect reset"), 2U);
}

TEST(ProtectPragmaDirectives, AWrittenEnvelopeOutweighsWhatPrecedesIt) {
  std::string written = Encrypted(
      "`pragma protect begin\n"
      "  initial result = 42;\n"
      "`pragma protect end\n");
  std::string src = "`pragma protect data_method=\"acme-cipher\"\n" + written;

  ReadBackWithKey run(src, kAuthorKey);
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_NE(run.text.find("initial result = 42;"), std::string::npos);
}

}  // namespace
