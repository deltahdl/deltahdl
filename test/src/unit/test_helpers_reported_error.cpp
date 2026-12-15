#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "helpers_reported_error.h"

namespace {

constexpr const char* kSource =
    "module m;\n"
    "  logic x;\n"
    "  logic y;\n"
    "endmodule\n";

TEST(LineHoldingText, NamesTheFirstLineThatHoldsIt) {
  EXPECT_EQ(LineHolding(kSource, "logic"), 2u);
  EXPECT_EQ(LineHolding(kSource, "endmodule"), 4u);
}

TEST(LineHoldingText, ATextNoLineHoldsFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(LineHolding(kSource, "logic z"),
                          "no line holds \"logic z\"");
  EXPECT_NONFATAL_FAILURE(LineHolding(kSource, "logic z"), kSource);
}

TEST(LinesHoldingText, NamesEveryLineThatHoldsIt) {
  EXPECT_EQ(LinesHolding(kSource, "logic"), (std::vector<uint32_t>{2, 3}));
}

TEST(LinesHoldingText, ATextNoLineHoldsFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(LinesHolding(kSource, "logic z"),
                          "no line holds \"logic z\"");
  EXPECT_NONFATAL_FAILURE(LinesHolding(kSource, "logic z"), kSource);
}

TEST(LinesMarkedText, GivesTheLinesOfEachMarker) {
  const MarkedLines kBoth = LinesMarked(kSource, "logic x", "logic y");
  EXPECT_EQ(kBoth.reported, std::vector<uint32_t>{2});
  EXPECT_EQ(kBoth.accepted, std::vector<uint32_t>{3});
  EXPECT_TRUE(LinesMarked(kSource, "logic z", "logic y").reported.empty());
  EXPECT_TRUE(LinesMarked(kSource, "logic x", "logic z").accepted.empty());
}

TEST(LinesMarkedText, ASourceWithNeitherMarkerFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(LinesMarked(kSource, "n_bad", "v_ok"),
                          "no line holds \"n_bad\" or \"v_ok\"");
}

}  // namespace
