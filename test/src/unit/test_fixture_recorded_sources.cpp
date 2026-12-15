#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include "fixture_checker_elab.h"
#include "fixture_simulator.h"
#include "fixture_synthesizer.h"
#include "helpers_preprocess_and_get.h"

using namespace delta;

namespace {

constexpr const char* kUnparseableSrc =
    "module m;\n"
    "  logic [7:0] x;\n"
    "  initial x = 8'd5\n"
    "endmodule\n";

constexpr const char* kUnreadError = "line 4: expected ';', got 'endmodule'";

void SynthesizeASourceNobodyReads() {
  SynthFixture f;
  EXPECT_NE(ElaborateSrc(f, kUnparseableSrc), nullptr);
}

TEST(RecordedSources, ASyntaxErrorInASynthesizedSourceFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(SynthesizeASourceNobodyReads(), kUnreadError);
  EXPECT_NONFATAL_FAILURE(SynthesizeASourceNobodyReads(), kUnparseableSrc);
}

void ElaborateACheckerSourceNobodyReads() {
  CheckerElabFixture f;
  EXPECT_NE(ElaborateSource(kUnparseableSrc, f, "m"), nullptr);
}

TEST(RecordedSources, ASyntaxErrorInACheckerSourceFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(ElaborateACheckerSourceNobodyReads(), kUnreadError);
  EXPECT_NONFATAL_FAILURE(ElaborateACheckerSourceNobodyReads(),
                          kUnparseableSrc);
}

void PreprocessARunNobodyReads() { PreprocessAndGet(kUnparseableSrc, "x"); }

TEST(RecordedSources, ASyntaxErrorInAPreprocessedRunFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(PreprocessARunNobodyReads(), kUnreadError);
  EXPECT_NONFATAL_FAILURE(PreprocessARunNobodyReads(), "  initial x = 8'd5\n");
}

void CaptureARunNobodyReads() {
  SimFixture f;
  EXPECT_EQ(PreprocessAndCapture(kUnparseableSrc, f), "");
}

void CaptureARunOfEveryTopNobodyReads() {
  SimFixture f;
  EXPECT_EQ(PreprocessAndCaptureAllTops(kUnparseableSrc, f), "");
}

TEST(RecordedSources, ASyntaxErrorInACapturedRunFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(CaptureARunNobodyReads(), kUnreadError);
  EXPECT_NONFATAL_FAILURE(CaptureARunNobodyReads(), kUnparseableSrc);
  EXPECT_NONFATAL_FAILURE(CaptureARunOfEveryTopNobodyReads(), kUnreadError);
}

}  // namespace
