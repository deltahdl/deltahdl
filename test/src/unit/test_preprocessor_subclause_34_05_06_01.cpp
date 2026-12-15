#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "helpers_protect_region.h"
#include "helpers_text_lines.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

struct ProtectedTest : ::testing::Test {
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

TEST_F(ProtectedTest, AuthorInfoStringExpressionConsumed) {
  auto result =
      Preprocess("`pragma protect author_info = \"Acme IP Group, Rev 3\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("author_info"), std::string::npos);
}

TEST_F(ProtectedTest, AuthorInfoInEnvelopePreservesSource) {
  auto result = Preprocess(
      "module m;\n"
      "`pragma protect begin_protected\n"
      "`pragma protect author_info = \"contact: ip-support@example.com\"\n"
      "`pragma protect end_protected\n"
      "endmodule\n");
  EXPECT_FALSE(diag_.HasErrors());

  EXPECT_NE(result.find("module m;"), std::string::npos);
  EXPECT_NE(result.find("endmodule"), std::string::npos);

  EXPECT_EQ(result.find("pragma"), std::string::npos);
}

TEST_F(ProtectedTest, AuthorInfoEmptyStringOperandConsumed) {
  auto result = Preprocess("`pragma protect author_info = \"\"\n");
  EXPECT_FALSE(diag_.HasErrors());
  EXPECT_EQ(result.find("pragma"), std::string::npos);
  EXPECT_EQ(result.find("author_info"), std::string::npos);
}

std::string Documents(std::string_view spelled) {
  std::string directive = "`pragma protect author_info=";
  directive.append(spelled).append("\n");
  return directive;
}

TEST(ProtectAuthorInfoSyntax,
     AListLeavesTheDocumentationAlreadyWrittenStanding) {
  std::string documented = Documents("\"Acme IP Group, Rev 3\"");
  std::string listed = Documents("(team=\"Acme IP Group\", revision=\"3\")");
  std::string region = RegionWriting(documented + listed);
  EXPECT_EQ(TimesWritten(Encrypted(region), documented), 1U);
  EXPECT_TRUE(Holds(OpenedBlockWriting(documented + listed), listed));
}

TEST(ProtectAuthorInfoSyntax,
     AListWithNothingDocumentedBeforeItDocumentsNothing) {
  std::string listed = Documents("(team=\"Acme IP Group\", revision=\"3\")");
  SourceManager files;
  GuardedDiagEngine reports{files};
  Preprocessor reading{files, reports, PreprocConfig{}};
  reading.Preprocess(files.AddFile("<test>", listed));
  EXPECT_FALSE(reports.HasErrors());
  std::string written = Encrypted(RegionWriting(listed));
  EXPECT_TRUE(Holds(written, kBeginProtected));
  EXPECT_FALSE(Holds(written, "`pragma protect author_info="));
}

}  // namespace
