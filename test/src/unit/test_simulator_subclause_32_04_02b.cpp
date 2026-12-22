#include <gtest/gtest.h>

#include <cstddef>
#include <iterator>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "fixture_specify_manager.h"
#include "simulator/sdf_parser.h"
#include "simulator/specify.h"
#include "simulator/specify_timing_check.h"

using namespace delta;

namespace {

struct SdfReferenceFirstCheck : public ::testing::Test {
  SimFixture f;
  SpecifyManager mgr;

  const TimingCheckEntry& Annotate(const std::string& check,
                                   const std::string& entry) {
    auto* cu = RunModuleSource(
        "module t(input RN, input CK, input CK2, input D);\n"
        "  reg n;\n"
        "  specify\n"
        "    " +
            check +
            "\n"
            "  endspecify\n"
            "endmodule\n",
        f);
    EXPECT_NE(cu, nullptr);
    RegisterTimingChecks(*cu->modules.back(), f, mgr);
    SdfFile file;
    EXPECT_TRUE(ParseSdf(
        "(DELAYFILE (CELL (CELLTYPE \"t\") (INSTANCE u1) (TIMINGCHECK " +
            entry + ")))",
        file));
    warnings = AnnotateSdfToManager(file, mgr, SdfMtm::kTypical).warnings;
    EXPECT_EQ(mgr.GetTimingChecks().size(), 1u);
    return mgr.GetTimingChecks()[0];
  }

  std::vector<std::string> warnings;
};

TEST_F(SdfReferenceFirstCheck, RecoveryReadsItsFirstSignalAsTheReference) {
  const TimingCheckEntry& tc =
      Annotate("$recovery(posedge RN, posedge CK, 3, n);",
               "(RECOVERY (posedge RN) (posedge CK) (7))");
  EXPECT_EQ(tc.limit, 7u);
  EXPECT_TRUE(warnings.empty());
}

TEST_F(SdfReferenceFirstCheck, RemovalReadsItsFirstSignalAsTheReference) {
  const TimingCheckEntry& tc =
      Annotate("$removal(posedge RN, posedge CK, 3, n);",
               "(REMOVAL (posedge RN) (posedge CK) (7))");
  EXPECT_EQ(tc.limit, 7u);
  EXPECT_TRUE(warnings.empty());
}

TEST_F(SdfReferenceFirstCheck, RecremReadsItsFirstSignalAsTheReference) {
  const TimingCheckEntry& tc =
      Annotate("$recrem(posedge RN, posedge CK, 3, 4, n);",
               "(RECREM (posedge RN) (posedge CK) (1) (2))");
  EXPECT_EQ(tc.limit, 1u);
  EXPECT_EQ(tc.limit2, 2u);
  EXPECT_TRUE(warnings.empty());
}

TEST_F(SdfReferenceFirstCheck, SkewReadsItsFirstSignalAsTheReference) {
  const TimingCheckEntry& tc =
      Annotate("$skew(posedge CK, posedge CK2, 3, n);",
               "(SKEW (posedge CK) (posedge CK2) (7))");
  EXPECT_EQ(tc.limit, 7u);
  EXPECT_TRUE(warnings.empty());
}

TEST_F(SdfReferenceFirstCheck, BidirectskewReadsItsFirstSignalAsTheReference) {
  const TimingCheckEntry& tc =
      Annotate("$fullskew(posedge CK, posedge CK2, 3, 4, n);",
               "(BIDIRECTSKEW (posedge CK) (posedge CK2) (1) (2))");
  EXPECT_EQ(tc.limit, 1u);
  EXPECT_EQ(tc.limit2, 2u);
  EXPECT_TRUE(warnings.empty());
}

TEST_F(SdfReferenceFirstCheck, NochangeReadsItsFirstSignalAsTheReference) {
  const TimingCheckEntry& tc = Annotate("$nochange(posedge CK, D, 3, 4, n);",
                                        "(NOCHANGE (posedge CK) D (1) (2))");
  EXPECT_EQ(tc.start_edge_offset, 1);
  EXPECT_EQ(tc.end_edge_offset, 2);
  EXPECT_TRUE(warnings.empty());
}

TEST_F(SdfReferenceFirstCheck, NegedgeReachesTheCheckOnThatEdge) {
  const TimingCheckEntry& tc = Annotate("$hold(negedge CK, D, 3, n);",
                                        "(HOLD D (posedge CK) (6))"
                                        " (HOLD D (negedge CK) (7))");
  EXPECT_EQ(tc.limit, 7u);
  EXPECT_EQ(warnings.size(), 1u);
}

TEST_F(SdfReferenceFirstCheck, SetupholdOfOneValueLeavesTheHoldLimit) {
  const TimingCheckEntry& tc = Annotate("$setuphold(posedge CK, D, 3, 4, n);",
                                        "(SETUPHOLD D (posedge CK) (7))");
  EXPECT_EQ(tc.limit, 7u);
  EXPECT_EQ(tc.limit2, 4u);
  EXPECT_TRUE(warnings.empty());
}

TEST_F(SdfReferenceFirstCheck, CheckOfNoValueLeavesTheNextOneToLand) {
  const TimingCheckEntry& tc =
      Annotate("$setuphold(posedge CK, D, 3, 4, n);",
               "(SETUP D (posedge CK)) (HOLD D (posedge CK) (9))");
  EXPECT_EQ(tc.limit, 3u);
  EXPECT_EQ(tc.limit2, 9u);
  EXPECT_TRUE(warnings.empty());
}

TEST_F(SdfReferenceFirstCheck, CheckCarryingTwoConstructsWarnsOnce) {
  const TimingCheckEntry& tc = Annotate(
      "$hold(posedge CK, D, 3, n);",
      "(HOLD D (posedge CK) (5) (SCOND a) (CCOND b)) (HOLD D (posedge CK) "
      "(6))");
  EXPECT_EQ(tc.limit, 6u);
  ASSERT_EQ(warnings.size(), 1u);
  EXPECT_NE(warnings[0].find("carrying SCOND"), std::string::npos);
}

TEST_F(SdfReferenceFirstCheck, EachCheckReachingNothingIsWarnedOfByItsName) {
  const char* const kNames[] = {
      "SETUP", "HOLD",         "SETUPHOLD", "RECOVERY", "REMOVAL", "RECREM",
      "SKEW",  "BIDIRECTSKEW", "NOCHANGE",  "WIDTH",    "PERIOD",
  };
  std::string entries;
  for (const std::string kName : kNames) {
    const bool kOneSignal = kName == "WIDTH" || kName == "PERIOD";
    entries += "(" + kName + (kOneSignal ? " D (5)) " : " D RN (5)) ");
  }

  const TimingCheckEntry& tc =
      Annotate("$width(posedge CK, 3, 0, n);", entries);
  EXPECT_EQ(tc.limit, 3u);
  ASSERT_EQ(warnings.size(), std::size(kNames));
  for (std::size_t i = 0; i < warnings.size(); ++i) {
    EXPECT_NE(warnings[i].find(std::string("annotate ") + kNames[i] +
                               " timing check on "),
              std::string::npos)
        << warnings[i];
  }
}

}  // namespace
