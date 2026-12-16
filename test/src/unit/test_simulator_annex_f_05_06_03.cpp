#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "helpers_counter_property_counts.h"

namespace {

constexpr const char* kVacuousPassesOff = "  initial $assertvacuousoff;\n";

void ExpectPassesOfWhichNonvacuous(const std::string& spec, uint64_t passes,
                                   uint64_t nonvacuous,
                                   const std::string& items = "") {
  ExpectCounterPropertyCounts(spec, passes, 0, items);
  ExpectCounterPropertyCounts(spec, nonvacuous, 0, items + kVacuousPassesOff);
}

TEST(NonVacuityLocalsAtARun, AnAntecedentThatAssignsALocalMustMatch) {
  ExpectPassesOfWhichNonvacuous("(v[0], x = v) |-> ##1 (v == x + 1)", 9, 4);
  ExpectPassesOfWhichNonvacuous("(1, x = v) |-> ##1 (v == x + 1)", 9, 9);
}

TEST(NonVacuityLocalsAtARun, AConsequentIsJudgedUnderTheAntecedentsLocal) {
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> ((v == x) |-> ##1 (v == x + 1))", 9, 9);
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> ((v == x + 1) |-> ##1 (v == x + 5))", 10, 0);
}

TEST(NonVacuityLocalsAtARun, EitherOperandOfOrOrAndMakesAPassNonvacuous) {
  for (const char* op : {"or", "and"}) {
    const std::string kOp = std::string(") ") + op + " (";
    ExpectPassesOfWhichNonvacuous(
        "(1, x = v) |-> (((v == x + 1) |-> 0" + kOp + "(v == x) |-> 1))", 10,
        10);
    ExpectPassesOfWhichNonvacuous(
        "(1, x = v) |-> (((v == x) |-> 1" + kOp + "(v == x + 1) |-> 0))", 10,
        10);
    ExpectPassesOfWhichNonvacuous(
        "(1, x = v) |-> (((v == x + 1) |-> 0" + kOp + "(v == x + 2) |-> 0))",
        10, 0);
  }
}

TEST(NonVacuityLocalsAtARun, NexttimeIsJudgedAtTheNextTickUnderTheLocal) {
  ExpectPassesOfWhichNonvacuous("(1, x = v) |-> nexttime ((v == x + 1) |-> 1)",
                                9, 9);
  ExpectPassesOfWhichNonvacuous("(1, x = v) |-> nexttime ((v == x) |-> 0)", 9,
                                0);
}

TEST(NonVacuityLocalsAtARun, UntilNeedsANonvacuousOperandUnderTheLocal) {
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> (((v == x + 9) |-> 0) until ((v == x) |-> 1))", 10, 10);
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> (((v == x + 9) |-> 0) until ((v == x + 1) |-> 1))", 10,
      0);
}

TEST(NonVacuityLocalsAtARun, AStrongOrWeakSequenceIsAlwaysNonvacuous) {
  for (const char* strength : {"strong", "weak"}) {
    ExpectPassesOfWhichNonvacuous(
        std::string("(1, x = v) |-> ") + strength + "(##1 (v == x + 1))", 9, 9);
  }
}

TEST(NonVacuityLocalsAtARun, ANegationIsAsNonvacuousAsItsOperand) {
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> not ((v == x) |-> (v == x + 1))", 10, 10);
}

TEST(NonVacuityLocalsAtARun, AnAbortNeedsANonvacuousOperandAndNoAbort) {
  for (const char* abort : {"accept_on (rst) ", "reject_on (rst) "}) {
    const std::string kLead = std::string("(1, x = v) |-> ") + abort;
    ExpectPassesOfWhichNonvacuous(kLead + "((v == x) |-> 1)", 10, 10);
    ExpectPassesOfWhichNonvacuous(kLead + "((v == x + 1) |-> 0)", 10, 0);
  }
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> accept_on (!rst) ((v == x) |-> 1)", 10, 0);
}

TEST(NonVacuityLocalsAtARun, ADisableIffIsAsNonvacuousAsItsProperty) {
  const std::string kLead = "disable iff (rst) (1, x = v) |-> ";
  ExpectPassesOfWhichNonvacuous(kLead + "((v == x) |-> 1)", 10, 10);
  ExpectPassesOfWhichNonvacuous(kLead + "((v == x + 1) |-> 0)", 10, 0);
}

TEST(NonVacuityLocalsAtARun, AnAlwaysIsWitnessedAtATickOfItsRange) {
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> always [0:1] ((v == x + 1) |-> 1)", 9, 9);
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> always [0:1] ((v == x + 5) |-> 0)", 9, 0);
}

TEST(NonVacuityLocalsAtARun, AnImpliesNeedsANonvacuousConsequent) {
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> (((v == x) |-> 1) implies ((v == x) |-> 1))", 10, 10);
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> (((v == x) |-> 1) implies ((v == x + 1) |-> 0))", 10, 0);
}

TEST(NonVacuityLocalsAtARun, AnIffIsWitnessedByEitherOperand) {
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> (((v == x) |-> 1) iff ((v == x + 1) |-> 0))", 10, 10);
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> (((v == x + 2) |-> 1) iff ((v == x + 1) |-> 0))", 10, 0);
}

TEST(NonVacuityLocalsAtARun, AnEventuallyNeedsAPriorFailure) {
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> s_eventually ((v == x) |-> (v == x + 1))", 9, 9);
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> s_eventually ((v == x + 5) |-> 0)", 10, 0);
}

TEST(NonVacuityLocalsAtARun, AStrongUntilIsWitnessedByEitherOperand) {
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> (((v == x) |-> 1) s_until (v == x + 1))", 9, 9);
  ExpectPassesOfWhichNonvacuous(
      "(1, x = v) |-> (((v == x + 5) |-> 0) s_until ((v == x + 6) |-> 0))", 10,
      0);
}

std::string InnerDeclaration(const std::string& body) {
  return "  property inner;\n    int x;\n    (1, x = v + 1) |-> (" + body +
         ");\n  endproperty\n";
}

TEST(NonVacuityLocalsAtARun, ANestedDeclarationOfTheSameNameIsReadInside) {
  ExpectPassesOfWhichNonvacuous("(1, x = v) |-> inner", 10, 0,
                                InnerDeclaration("(v == x) |-> 0"));
  ExpectPassesOfWhichNonvacuous("(1, x = v) |-> inner", 10, 10,
                                InnerDeclaration("(v == x - 1) |-> 1"));
}

}  // namespace
