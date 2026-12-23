#include <gtest/gtest.h>

#include <string>

#include "helpers_constraint_places.h"

using namespace delta;

namespace {

const char* const kAll = "16\n";

struct RelationCase {
  const char* items;
  const char* check;
};

void ExpectEachHolds(const std::string& decls, const RelationCase& relation) {
  EXPECT_EQ(Held(decls + "  constraint k { " + relation.items + " }\n",
                 relation.check),
            kAll)
      << relation.items;
}

void ExpectNoSolution(const std::string& decls, const std::string& items) {
  EXPECT_EQ(Fails(decls + "  constraint k { " + items + " }\n"), kAll) << items;
}

constexpr RelationCase kOverSixtyFourBits[] = {
    {.items = "x == y;", .check = "o.x == o.y"},
    {.items = "$countones(x) == 1;", .check = "$countones(o.x) == 1"},
    {.items = "b == 1; b -> x == 5;", .check = "o.x == 5"},
    {.items = "b == 1; b -> x inside {5, 9};", .check = "o.x == 5 || o.x == 9"},
    {.items = "b == 1; b -> x < 5;", .check = "o.x < 5"},
    {.items = "x inside {5, 9}; x == y;",
     .check = "(o.x == 5 || o.x == 9) && o.y == o.x"}};

TEST(RelationSolving, AnUnsigned64BitVariableIsSolvedInEachRelation) {
  for (const RelationCase& relation : kOverSixtyFourBits) {
    ExpectEachHolds("  rand bit [63:0] x, y;\n  rand bit b;\n", relation);
  }
}

TEST(RelationSolving, ALongintIsSolvedInEachRelation) {
  for (const RelationCase& relation : kOverSixtyFourBits) {
    ExpectEachHolds("  rand longint x, y;\n  rand bit b;\n", relation);
  }
}

TEST(RelationSolving, ASumOverALongintIsSolvedForItsAddend) {
  ExpectEachHolds("  rand longint x, y;\n",
                  {.items = "x + 1 == y + 2;", .check = "o.x + 1 == o.y + 2"});
}

TEST(RelationSolving, ACountOfOnesHoldsWithinTheVariablesOtherBounds) {
  ExpectEachHolds("  rand int x;\n", {.items = "$countones(x) == 1;",
                                      .check = "$countones(o.x) == 1"});
  ExpectEachHolds("  rand bit [31:0] x;\n",
                  {.items = "x < 32'h4000_0000; $countones(x) == 1;",
                   .check = "o.x < 32'h4000_0000 && $countones(o.x) == 1"});
}

TEST(RelationSolving, EachComparisonOfTwoVariablesHolds) {
  for (const RelationCase& relation :
       {RelationCase{.items = "x >= y;", .check = "o.x >= o.y"},
        RelationCase{.items = "x <= y;", .check = "o.x <= o.y"},
        RelationCase{.items = "x > y;", .check = "o.x > o.y"},
        RelationCase{.items = "x < y;", .check = "o.x < o.y"},
        RelationCase{.items = "x == y;", .check = "o.x == o.y"},
        RelationCase{.items = "x != y;", .check = "o.x != o.y"}}) {
    ExpectEachHolds("  rand bit [7:0] x, y;\n", relation);
  }
}

TEST(RelationSolving, ASumHoldsBesideARelationOfItsOtherOperand) {
  ExpectEachHolds("  rand bit [7:0] x, y;\n",
                  {.items = "x == y + 1; y % 4 == 1;",
                   .check = "o.x == o.y + 1 && o.y % 4 == 1"});
}

TEST(RelationSolving, AChainOfRealsIsOrdered) {
  ExpectEachHolds("  rand real a, b, c, d;\n",
                  {.items = "a < b; b < c; c < d;",
                   .check = "o.a < o.b && o.b < o.c && o.c < o.d"});
}

TEST(RelationSolving, AnUnsatisfiableRelationFails) {
  const std::string kPair = "  rand bit [3:0] x, y;\n";
  ExpectNoSolution(kPair, "x inside {[5:3]};");
  ExpectNoSolution(kPair, "x inside {1, 9}; y inside {4, 5}; x == y;");
  ExpectNoSolution("  rand bit [31:0] x;\n", "x % 64 == 70;");
  ExpectNoSolution("  rand real r;\n", "r * 0.0 == 7.0;");
  ExpectNoSolution("  rand real r;\n  rand bit [3:0] x;\n",
                   "r > 3.0; r < 4.0; r == x;");
}

TEST(RelationSolving, AnUnsatisfiableRelationOfRandcVariablesFails) {
  ExpectNoSolution("  randc bit [3:0] x, y;\n", "x == y; x < 4; y > 8;");
  ExpectNoSolution("  randc bit [2:0] x;\n  rand bit [2:0] y;\n",
                   "x == (y ^ 3'd5); x < 2; y < 2;");
}

const char* const kGated = "  rand bit b;\n  rand bit [3:0] x;\n";

TEST(ConsequentSolving, AConsequentOutsideTheVariablesRangeFails) {
  ExpectNoSolution(kGated, "b == 1; b -> x == 20;");
  ExpectNoSolution(kGated, "b == 1; b -> x inside {20, 30};");
  ExpectNoSolution(kGated, "b == 1; b -> x > 20;");
}

TEST(ConsequentSolving, OnlyTheMembersInTheVariablesRangeAreTaken) {
  ExpectEachHolds(
      kGated, {.items = "b == 1; b -> x inside {20, 5};", .check = "o.x == 5"});
}

TEST(ConsequentSolving, AWideSumHoldsAsAConsequent) {
  const std::string kWide = "  rand bit b;\n  rand bit [31:0] a[2];\n";
  const char* const kSum = "o.a[0] + o.a[1] == 40";
  ExpectEachHolds(kWide,
                  {.items = "b == 1; b -> a.sum() == 40;", .check = kSum});
  ExpectEachHolds(kWide,
                  {.items = "b == 1; if (b) a.sum() == 40;", .check = kSum});
}

TEST(ConsequentSolving, EachReductionHoldsAsAConsequent) {
  for (const RelationCase& relation :
       {RelationCase{.items = "b == 1; b -> a.product() == 40;",
                     .check = "8'(o.a[0] * o.a[1]) == 40"},
        RelationCase{.items = "b == 1; b -> a.and() == 40;",
                     .check = "(o.a[0] & o.a[1]) == 40"},
        RelationCase{.items = "b == 1; b -> a.or() == 40;",
                     .check = "(o.a[0] | o.a[1]) == 40"},
        RelationCase{.items = "b == 1; b -> a.xor() == 40;",
                     .check = "(o.a[0] ^ o.a[1]) == 40"},
        RelationCase{.items = "b == 1; b -> a.sum() with (int'(item)) == 40;",
                     .check = "int'(o.a[0]) + int'(o.a[1]) == 40"}}) {
    ExpectEachHolds("  rand bit b;\n  rand bit [7:0] a[2];\n", relation);
  }
}

}  // namespace
