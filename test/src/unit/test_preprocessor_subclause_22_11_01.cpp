#include <gtest/gtest.h>

#include <string>

#include "fixture_preprocessor.h"
#include "helpers_keyword_probe.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/standard_pragmas.h"

using namespace delta;

namespace {

TEST(Preprocessor, Pragma_Reset_NoError) {
  PreprocFixture f;
  Preprocess("`pragma reset my_pragma\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Pragma_Resetall_NoError) {
  PreprocFixture f;
  Preprocess("`pragma resetall\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Pragma_Reset_NoOutput) {
  PreprocFixture f;
  auto out = Preprocess("`pragma reset my_pragma\n", f);
  auto trimmed = out;
  trimmed.erase(0, trimmed.find_first_not_of(" \t\n\r"));
  trimmed.erase(trimmed.find_last_not_of(" \t\n\r") + 1);
  EXPECT_TRUE(trimmed.empty());
}

TEST(Preprocessor, Pragma_Resetall_NoOutput) {
  PreprocFixture f;
  auto out = Preprocess("`pragma resetall\n", f);
  auto trimmed = out;
  trimmed.erase(0, trimmed.find_first_not_of(" \t\n\r"));
  trimmed.erase(trimmed.find_last_not_of(" \t\n\r") + 1);
  EXPECT_TRUE(trimmed.empty());
}

TEST(Preprocessor, Pragma_Reset_SurroundingCodePreserved) {
  PreprocFixture f;
  auto out = Preprocess(
      "wire a;\n"
      "`pragma reset my_pragma\n"
      "wire b;\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("wire a;"), std::string::npos);
  EXPECT_NE(out.find("wire b;"), std::string::npos);
}

TEST(Preprocessor, Pragma_Resetall_SurroundingCodePreserved) {
  PreprocFixture f;
  auto out = Preprocess(
      "wire a;\n"
      "`pragma resetall\n"
      "wire b;\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("wire a;"), std::string::npos);
  EXPECT_NE(out.find("wire b;"), std::string::npos);
}

TEST(StandardPragmas, KeywordValueStandsWhenNothingResetsIt) {
  KeywordProbe probe(ProbeNames());
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_TRUE(probe.ProbeOpens());
}

TEST(StandardPragmas, ResetRestoresTheNamedPragmasKeywordDefaults) {
  KeywordProbe probe(ProbeNames() + "`pragma reset protect\n");
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_FALSE(probe.ProbeOpens());
}

TEST(StandardPragmas, ResetallRestoresEveryRecognizedPragma) {
  KeywordProbe probe(ProbeNames() + "`pragma resetall\n");
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_FALSE(probe.ProbeOpens());
}

TEST(StandardPragmas, ResetNamingAnUnrecognizedPragmaRestoresNothing) {
  KeywordProbe probe(ProbeNames() + "`pragma reset my_pragma\n");
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_TRUE(probe.ProbeOpens());
}

TEST(StandardPragmas, ResetNamingNoPragmaRestoresNothing) {
  KeywordProbe probe(ProbeNames() + "`pragma reset\n");
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_TRUE(probe.ProbeOpens());
}

TEST(StandardPragmas, KeywordWrittenAfterAResetTakesEffectAgain) {
  KeywordProbe probe(
      "`pragma protect data_keyowner=\"nobody\", data_keyname=\"none\"\n"
      "`pragma resetall\n" +
      ProbeNames());
  EXPECT_TRUE(probe.ProbeOpens());
}

TEST(StandardPragmas, RecognizedPragmaNamesAreWhatResetallReaches) {
  EXPECT_TRUE(IsRecognizedPragmaName("protect"));
  EXPECT_FALSE(IsRecognizedPragmaName("my_pragma"));
  EXPECT_FALSE(IsRecognizedPragmaName(kResetPragmaName));
  EXPECT_FALSE(IsRecognizedPragmaName(kResetallPragmaName));
}

TEST(StandardPragmas, ResetOfSeveralNamesIncludingProtectRestoresIt) {
  KeywordProbe probe(ProbeNames() + "`pragma reset my_pragma, protect\n");
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_FALSE(probe.ProbeOpens());
}

TEST(StandardPragmas, AResetCompiledAwayRestoresNothing) {
  for (const char* reset : {"`pragma reset protect\n", "`pragma resetall\n"}) {
    KeywordProbe probe(ProbeNames() + "`ifdef NEVER_DEFINED\n" + reset +
                       "`endif\n");
    EXPECT_FALSE(probe.diag.HasErrors()) << reset;
    EXPECT_TRUE(probe.ProbeOpens()) << reset;
  }
}

}  // namespace
