#include <gtest/gtest.h>

#include <cstdint>
#include <vector>

#include "simulator/sva_engine_sequences.h"

using namespace delta;

TEST(ConcurrentAssertionSim, AssertPropertySequenceDelay) {
  SvaSequence seq;
  seq.kind = SvaSequenceKind::kDelay;
  seq.delay_cycles = 3;
  seq.expr_check = [](uint64_t v) { return v != 0; };

  std::vector<uint64_t> vals_pass = {1, 0, 0, 1};
  EXPECT_TRUE(MatchDelaySequence(seq, vals_pass));

  std::vector<uint64_t> vals_fail = {1, 0, 0, 0};
  EXPECT_FALSE(MatchDelaySequence(seq, vals_fail));
}

TEST(ConcurrentAssertionSim, AssertPropertyConsecutiveRepetition) {
  SvaSequence seq;
  seq.kind = SvaSequenceKind::kConsecutiveRepetition;
  seq.rep_min = 4;
  seq.rep_max = 4;
  seq.expr_check = [](uint64_t v) { return v == 1; };

  EXPECT_TRUE(MatchRepetition(seq, {1, 1, 1, 1}));

  EXPECT_FALSE(MatchRepetition(seq, {1, 1, 1, 0}));

  EXPECT_FALSE(MatchRepetition(seq, {1, 1, 1}));
}

TEST(ConcurrentAssertionSim, AssertPropertyGotoRepetition) {
  SvaSequence seq;
  seq.kind = SvaSequenceKind::kGotoRepetition;
  seq.rep_min = 3;
  seq.rep_max = 3;
  seq.expr_check = [](uint64_t v) { return v == 1; };

  EXPECT_TRUE(MatchGotoRepetition(seq, {0, 1, 0, 1, 0, 1}));

  EXPECT_FALSE(MatchGotoRepetition(seq, {1, 0, 1, 0, 1, 0}));

  EXPECT_FALSE(MatchGotoRepetition(seq, {0, 1, 0, 1}));
}

TEST(ConcurrentAssertionSim, AssertPropertyNonConsecutiveRepetition) {
  SvaSequence seq;
  seq.kind = SvaSequenceKind::kNonConsecutiveRepetition;
  seq.rep_min = 3;
  seq.rep_max = 3;
  seq.expr_check = [](uint64_t v) { return v == 1; };

  EXPECT_TRUE(MatchNonConsecutiveRepetition(seq, {1, 0, 1, 0, 1, 0}));
  EXPECT_TRUE(MatchNonConsecutiveRepetition(seq, {1, 1, 1}));

  EXPECT_FALSE(MatchNonConsecutiveRepetition(seq, {1, 0, 1, 0, 0}));
}

TEST(ConcurrentAssertionSim, SequenceAndOperator) {
  EXPECT_TRUE(EvalSequenceAnd(true, true));
  EXPECT_FALSE(EvalSequenceAnd(true, false));
  EXPECT_FALSE(EvalSequenceAnd(false, true));
  EXPECT_FALSE(EvalSequenceAnd(false, false));
}

TEST(ConcurrentAssertionSim, SequenceOrOperator) {
  EXPECT_TRUE(EvalSequenceOr(true, false));
  EXPECT_TRUE(EvalSequenceOr(false, true));
  EXPECT_TRUE(EvalSequenceOr(true, true));
  EXPECT_FALSE(EvalSequenceOr(false, false));
}

TEST(ConcurrentAssertionSim, SequenceIntersectOperator) {
  EXPECT_TRUE(EvalSequenceIntersect(true, true, 5, 5));

  EXPECT_FALSE(EvalSequenceIntersect(true, true, 5, 6));

  EXPECT_FALSE(EvalSequenceIntersect(true, false, 5, 5));
  EXPECT_FALSE(EvalSequenceIntersect(false, true, 5, 5));
}

TEST(ConcurrentAssertionSim, SequenceThroughoutOperator) {
  auto check = [](uint64_t v) { return v != 0; };
  EXPECT_TRUE(EvalThroughout(check, {1, 2, 3, 4}));

  EXPECT_FALSE(EvalThroughout(check, {1, 0, 3, 4}));

  EXPECT_TRUE(EvalThroughout(check, {}));
}
