#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "fixture_preprocessor.h"
#include "helpers_protect_keyword_value.h"
#include "helpers_protect_region.h"
#include "helpers_text_lines.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

struct ProtectCommentSyntaxTest : ::testing::Test {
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

TEST_F(ProtectCommentSyntaxTest, PragmaProtectCommentConsumed) {
  auto result = Preprocess("`pragma protect comment = \"acme notice\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("acme notice"), std::string::npos);
}

TEST_F(ProtectCommentSyntaxTest, CommentDirectiveStrippedSurroundingTextKept) {
  auto result = Preprocess(
      "module m;\n`pragma protect comment = \"acme notice\"\nendmodule\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);
}

constexpr std::string_view kFirstNotice = "Copyright 2026 Meridian Aerospace";

constexpr std::string_view kNoticeOpeningWithAParenthesis =
    "(c) 2026 Meridian Aerospace";

constexpr std::string_view kNoticeCarryingACommaAndASlashPair =
    "Terms at http://meridian.example/ip, revision 3";

constexpr std::string_view kNumberNotice = "2026";

constexpr std::string_view kSubkeywordList = "(lang=\"en\", charset=\"utf-8\")";

std::string Documents(std::string_view value) {
  std::string directive = "`pragma protect comment=";
  directive.append(value).append("\n");
  return directive;
}

void ExpectOutputInTheClear(std::string_view written,
                            std::string_view documenting) {
  std::string envelope = Encrypted(RegionWriting(written));
  EXPECT_FALSE(Holds(envelope, kSealedDesign)) << envelope;
  EXPECT_EQ(TimesWritten(envelope, documenting), 1U) << envelope;
  EXPECT_LT(envelope.find(documenting), envelope.find(kBlockOpening))
      << envelope;
}

TEST(ProtectCommentSyntax, ANumberIsOneWrittenThingToo) {
  ExpectOutputInTheClear(Documents(kNumberNotice), Documents(kNumberNotice));
}

TEST(ProtectCommentSyntax, AStringOpeningWithAParenthesisIsStillAString) {
  std::string documenting = Documents(InQuotes(kNoticeOpeningWithAParenthesis));
  ExpectOutputInTheClear(documenting, documenting);
}

TEST(ProtectCommentSyntax, TheWholeOfAStringStandsInEffectPunctuationAndAll) {
  std::string documenting =
      Documents(InQuotes(kNoticeCarryingACommaAndASlashPair));
  ExpectOutputInTheClear(documenting, documenting);
}

TEST(ProtectCommentSyntax, AListLeavesTheNoticeAlreadyWritten) {
  std::string src = Documents(InQuotes(kFirstNotice));
  src += Documents(kSubkeywordList);
  ExpectOutputInTheClear(src, Documents(InQuotes(kFirstNotice)));
  EXPECT_FALSE(Holds(Encrypted(RegionWriting(src)), "charset"));
}

TEST(ProtectCommentSyntax, TheLineWritingAListIsConsumedAllTheSame) {
  PreprocFixture f;
  std::string text =
      Preprocess("module m;\n" + Documents(kSubkeywordList) + "endmodule\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(text.find("pragma"), std::string::npos);
  EXPECT_EQ(text.find("charset"), std::string::npos);
  EXPECT_NE(text.find("endmodule"), std::string::npos);
}

TEST(ProtectCommentSyntax, ANameMerelyOpeningWithTheKeywordIsNotIt) {
  std::string longer = "`pragma protect comments=\"Copyright 2026\"\n";
  std::string envelope = Encrypted(RegionWriting(longer));
  EXPECT_FALSE(Holds(envelope, "Copyright 2026")) << envelope;
  EXPECT_TRUE(Holds(OpenedBlockWriting(longer), longer));
}

}  // namespace
