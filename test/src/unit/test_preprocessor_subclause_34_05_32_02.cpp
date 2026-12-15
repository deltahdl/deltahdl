#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "helpers_protect_viewport.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kObject = "dut.mem";
constexpr std::string_view kAccess = "read-only";

constexpr std::string_view kOtherObject = "dut.ctrl";

constexpr std::string_view kOwnAccess = "x-meridian-scan";

constexpr std::string_view kOpensDecryption =
    "`pragma protect begin_protected\n";
constexpr std::string_view kOpensEncryption = "`pragma protect begin\n";

constexpr std::string_view kNoEnvelope =
    "viewport expression stands in no protected envelope";

constexpr std::string_view kGrantsNothing = "is not one this tool defines";

std::string NestedEnvelopes(const std::string& outer_header,
                            const std::string& inner_header) {
  return SealedEnvelopeHeadedBy(
      outer_header,
      "module outer_m; endmodule\n" + SealedEnvelopeHeadedBy(inner_header));
}

std::vector<std::string> Only(std::string_view object) {
  return {std::string(object)};
}

TEST(ProtectViewportDescription, ADecryptionEnvelopeIsDescribedByOneInside) {
  ReadingViewports reading(
      SealedEnvelopeHeadedBy(ViewportOf(kObject, kAccess)));
  ASSERT_EQ(reading.EnvelopeSources().size(), 1U) << reading.text;
  EXPECT_EQ(reading.ObjectsFrom(reading.EnvelopeSources().front()),
            Only(kObject));
}

TEST(ProtectViewportDescription, AnEncryptionRegionIsDescribedByOneInside) {
  ReadingViewports reading(std::string(kOpensEncryption) +
                           ViewportOf(kObject, kAccess) +
                           "module region_m; endmodule\n"
                           "`pragma protect end\n");
  ASSERT_EQ(reading.Count(), 1U) << reading.text;
  EXPECT_EQ(reading.Recorded().front().object, kObject);
  EXPECT_EQ(reading.Recorded().front().first_line, 1U);
  EXPECT_EQ(reading.Recorded().front().last_line, 4U);
}

TEST(ProtectViewportDescription, TwoObjectsAreDescribedInTheOrderWritten) {
  ReadingViewports reading(SealedEnvelopeHeadedBy(
      ViewportOf(kObject, kAccess) + ViewportOf(kOtherObject, kAccess)));
  ASSERT_EQ(reading.Count(), 2U) << reading.text;
  EXPECT_EQ(reading.Recorded().front().object, kObject);
  EXPECT_EQ(reading.Recorded().back().object, kOtherObject);
}

TEST(ProtectViewportDescription, AnExpressionInNoEnvelopeIsReported) {
  ReadingViewports reading(ViewportOf(kObject, kAccess));
  EXPECT_TRUE(
      ReportedError(reading.diag.Diagnostics(), kNoEnvelope, 1, "34.5.32.2"));
}

TEST(ProtectViewportDescription, AnExpressionInNoEnvelopeDescribesNothing) {
  ReadingViewports reading(ViewportOf(kObject, kAccess) +
                           SealedEnvelopeHeadedBy(""));
  EXPECT_EQ(reading.Count(), 0U) << reading.text;
  EXPECT_TRUE(
      ReportedError(reading.diag.Diagnostics(),
                    "protect pragma viewport expression stands in no protected "
                    "envelope for its object to be contained within",
                    1, "34.5.32.2"));
}

TEST(ProtectViewportDescription, TheDescriptionEndsWithTheEnvelopeItWasIn) {
  ReadingViewports reading(
      SealedEnvelopeHeadedBy(ViewportOf(kObject, kAccess)) +
      SealedEnvelopeHeadedBy(""));
  ASSERT_EQ(reading.EnvelopeSources().size(), 2U) << reading.text;
  ASSERT_EQ(reading.Count(), 1U) << reading.text;
  EXPECT_LT(reading.Recorded().front().last_source,
            reading.EnvelopeSources().back());
  EXPECT_TRUE(reading.ObjectsFrom(reading.EnvelopeSources().back()).empty());
}

TEST(ProtectViewportDescription, AnEnvelopeOpeningInsideOneDescribesNothing) {
  ReadingViewports reading(NestedEnvelopes(ViewportOf(kObject, kAccess), ""));
  ASSERT_EQ(reading.EnvelopeSources().size(), 2U) << reading.text;
  EXPECT_TRUE(reading.ObjectsFrom(reading.EnvelopeSources().back()).empty());
}

TEST(ProtectViewportDescription, TheInnerEnvelopeIsDescribedByItsOwn) {
  ReadingViewports reading(NestedEnvelopes(ViewportOf(kObject, kAccess),
                                           ViewportOf(kOtherObject, kAccess)));
  ASSERT_EQ(reading.EnvelopeSources().size(), 2U) << reading.text;
  EXPECT_EQ(reading.ObjectsFrom(reading.EnvelopeSources().back()),
            Only(kOtherObject));
}

TEST(ProtectViewportDescription, AResetLeavesWhatTheEnvelopeWasDescribedBy) {
  ReadingViewports reading(SealedEnvelopeHeadedBy(ViewportOf(kObject, kAccess) +
                                                  "`pragma protect reset\n"));
  ASSERT_EQ(reading.Count(), 1U) << reading.text;
  EXPECT_EQ(reading.Recorded().front().object, kObject);
}

TEST(ProtectViewportDescription, TheAccessIsCarriedAsWritten) {
  ReadingViewports reading(
      SealedEnvelopeHeadedBy(ViewportOf(kObject, kAccess)));
  ASSERT_EQ(reading.Count(), 1U) << reading.text;
  EXPECT_EQ(reading.Recorded().front().access, kAccess);
}

TEST(ProtectViewportDescription, AnAccessTheStandardNeverNamesIsCarriedToo) {
  ReadingViewports reading(
      SealedEnvelopeHeadedBy(ViewportOf(kObject, kOwnAccess)));
  ASSERT_EQ(reading.Count(), 1U) << reading.text;
  EXPECT_EQ(reading.Recorded().front().access, kOwnAccess);
}

TEST(ProtectViewportDescription, AReadAccessDrawsNoReport) {
  ReadingViewports reading(std::string(kOpensDecryption) +
                           ViewportOf(kObject, "r"));
  EXPECT_TRUE(reading.diag.Diagnostics().empty()) << reading.text;
}

TEST(ProtectViewportDescription, AReadWriteAccessDrawsNoReport) {
  ReadingViewports reading(std::string(kOpensDecryption) +
                           ViewportOf(kObject, "rw"));
  EXPECT_TRUE(reading.diag.Diagnostics().empty()) << reading.text;
}

TEST(ProtectViewportDescription, AnUndefinedAccessIsReportedAsGrantingNothing) {
  ReadingViewports reading(std::string(kOpensDecryption) +
                           ViewportOf(kObject, kOwnAccess));
  EXPECT_TRUE(ReportedWarning(reading.diag.Diagnostics(), kGrantsNothing, 2,
                              "34.5.32.2"));
}

TEST(ProtectViewportDescription, TheReportLeavesTheViewportGathered) {
  ReadingViewports reading(
      SealedEnvelopeHeadedBy(ViewportOf(kObject, kOwnAccess)));
  ASSERT_EQ(reading.Count(), 1U) << reading.text;
  EXPECT_FALSE(reading.diag.HasErrors());
}

TEST(ProtectViewportDescription, AnEnvelopeAskingForNoAccessIsToldNothing) {
  ReadingViewports reading(std::string(kOpensDecryption) +
                           ProtectDirective("author = \"acme\""));
  EXPECT_TRUE(reading.diag.Diagnostics().empty()) << reading.text;
}

TEST(ProtectViewportDescription, EachUndefinedAccessIsReportedAtItsOwnLine) {
  ReadingViewports reading(std::string(kOpensDecryption) +
                           ViewportOf(kObject, kAccess) +
                           ViewportOf(kOtherObject, kOwnAccess));
  EXPECT_TRUE(ReportedWarning(reading.diag.Diagnostics(), kGrantsNothing, 2,
                              "34.5.32.2"));
  EXPECT_TRUE(ReportedWarning(reading.diag.Diagnostics(), kGrantsNothing, 3,
                              "34.5.32.2"));
}

TEST(ProtectViewportDescription, AnExpressionInNoEnvelopeIsNotAnsweredTwice) {
  ReadingViewports reading(ViewportOf(kObject, kOwnAccess));
  EXPECT_TRUE(
      ReportedError(reading.diag.Diagnostics(), kNoEnvelope, 1, "34.5.32.2"));
  EXPECT_FALSE(ReportedWarning(reading.diag.Diagnostics(), kGrantsNothing, 1,
                               "34.5.32.2"));
}

TEST(ProtectViewportDescription, AnInnerEnvelopeDoesNotWipeTheOuters) {
  ReadingViewports reading(NestedEnvelopes(ViewportOf(kObject, kAccess), ""));
  ASSERT_EQ(reading.EnvelopeSources().size(), 2U) << reading.text;
  EXPECT_EQ(reading.ObjectsFrom(reading.EnvelopeSources().front()),
            Only(kObject));
}

TEST(ProtectViewportDescription, AnInnerEnvelopeIsDescribedByItsOwnAlone) {
  ReadingViewports reading(NestedEnvelopes(ViewportOf(kObject, kAccess),
                                           ViewportOf(kOtherObject, kAccess)));
  ASSERT_EQ(reading.EnvelopeSources().size(), 2U) << reading.text;
  EXPECT_EQ(reading.ObjectsFrom(reading.EnvelopeSources().back()),
            Only(kOtherObject));
  EXPECT_EQ(reading.Count(), 2U) << reading.text;
}

TEST(ProtectViewportDescription, TheOutersViewportsReturnWhenTheInnerCloses) {
  ReadingViewports reading(NestedEnvelopes(ViewportOf(kObject, kAccess),
                                           ViewportOf(kOtherObject, kAccess)));
  ASSERT_EQ(reading.EnvelopeSources().size(), 2U) << reading.text;
  EXPECT_EQ(reading.ObjectsFrom(reading.EnvelopeSources().front()),
            Only(kObject));
}

}  // namespace
