#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_constraint_item_places.h"
#include "helpers_soft_places.h"

namespace {

constexpr ItemPlace kClassPlaces[] = {
    ItemPlace::kClassBlock, ItemPlace::kOutOfBlock, ItemPlace::kInline};

const char* const kSoftThree = "soft a == 3; a inside {3, 4}; ";
const char* const kEarlierBlock =
    "  constraint k0 { soft a == 3; a inside {3, 4}; soft u[2] == 1; "
    "u[2] inside {1, 2}; }\n";

std::string DisableAt(ItemPlace place, const std::string& directive,
                      const std::string& check) {
  const std::string kBody = std::string(kSoftVars) + kEarlierBlock;
  switch (place) {
    case ItemPlace::kClassBlock:
      return SoftCount("", kBody + "  constraint k { " + directive + " }\n", "",
                       "o.randomize()", check);
    case ItemPlace::kOutOfBlock:
      return SoftCount("", kBody + "  constraint k;\n",
                       "constraint C::k { " + directive + " }\n",
                       "o.randomize()", check);
    case ItemPlace::kInline:
      return SoftCount("", kBody, "",
                       "o.randomize() with { " + directive + " }", check);
    default: {
      const std::string kElements =
          directive.find("u[i]") == std::string::npos
              ? ""
              : "soft u[2] == 1; u[2] inside {1, 2}; ";
      return SoftAt(place, kSoftThree + kElements + directive, check);
    }
  }
}

std::string DisabledBy(ItemPlace place, const std::string& directive) {
  return DisableAt(place, directive, "o.a == 3");
}

TEST(DisableSoftCases, ADirectiveDiscardsAnEarlierSoftOfItsOwnBlock) {
  for (ItemPlace place :
       {ItemPlace::kClassBlock, ItemPlace::kOutOfBlock, ItemPlace::kInline}) {
    EXPECT_TRUE(BothValuesDrawn(
        SoftAt(place, std::string(kSoftThree) + "disable soft a;", "o.a == 3")))
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, ADirectiveBetweenTwoSoftsKeepsTheLaterOne) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_EQ(SoftAt(place,
                     "a inside {3, 4}; soft a == 3; disable soft a; "
                     "soft a dist {4 := 1};",
                     "o.a == 4"),
              "32\n")
        << ItemPlaceName(place);
    EXPECT_TRUE(BothValuesDrawn(
        SoftAt(place,
               "a inside {3, 4}; soft a dist {3 := 1}; disable soft a; "
               "soft b == 1;",
               "o.a == 3 && o.b == 1")))
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, ADirectiveDiscardsTheSoftItNames) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_TRUE(BothValuesDrawn(DisabledBy(place, "disable soft a;")))
        << ItemPlaceName(place);
    EXPECT_EQ(DisabledBy(place, "disable soft b;"), "32\n")
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, DISABLED_ADirectiveDiscardsInScopeRandomize) {
  for (const char* directive :
       {"disable soft a;", "g -> disable soft a;", "if (g) disable soft a;",
        "foreach (u[i]) disable soft a;"}) {
    EXPECT_TRUE(BothValuesDrawn(DisabledBy(ItemPlace::kScope, directive)))
        << directive;
  }
  EXPECT_EQ(DisabledBy(ItemPlace::kScope, "disable soft b;"), "32\n");
}

TEST(DisableSoftCases, ADirectiveInATrueConsequentDiscards) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_TRUE(BothValuesDrawn(DisabledBy(place, "g -> disable soft a;")))
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, ADirectiveInAFalseConsequentKeepsTheSoft) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_EQ(DisabledBy(place, "!g -> disable soft a;"), "32\n")
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, ADirectiveInATrueIfBranchDiscards) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_TRUE(BothValuesDrawn(DisabledBy(place, "if (g) disable soft a;")))
        << ItemPlaceName(place);
    EXPECT_TRUE(BothValuesDrawn(
        DisabledBy(place, "if (!g) b == 0; else disable soft a;")))
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, ADirectiveInAFalseIfBranchKeepsTheSoft) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_EQ(DisabledBy(place, "if (!g) disable soft a;"), "32\n")
        << ItemPlaceName(place);
    EXPECT_EQ(DisabledBy(place, "if (g) b == 0; else disable soft a;"), "32\n")
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, DISABLED_AFalseConditionKeepsTheSoftInScopeRandomize) {
  for (const char* directive :
       {"!g -> disable soft a;", "if (!g) disable soft a;",
        "if (g) b == 0; else disable soft a;"}) {
    EXPECT_EQ(DisabledBy(ItemPlace::kScope, directive), "32\n") << directive;
  }
}

TEST(DisableSoftCases, AConditionInsideAnotherOneThatFailsKeepsTheSoft) {
  for (ItemPlace place : kClassPlaces) {
    for (const char* directive :
         {"if (g) { if (!g) disable soft a; }",
          "if (!g) { if (g) disable soft a; }",
          "if (!g) b == 0; else if (!g) disable soft a;",
          "g -> { if (!g) disable soft a; }",
          "!g -> { if (g) disable soft a; }"}) {
      EXPECT_EQ(DisabledBy(place, directive), "32\n")
          << ItemPlaceName(place) << ": " << directive;
    }
  }
}

TEST(DisableSoftCases, ConditionsInsideOneAnotherThatAllHoldDiscard) {
  for (ItemPlace place : kClassPlaces) {
    for (const char* directive :
         {"if (g) { if (g) disable soft a; }",
          "if (!g) b == 0; else if (g) disable soft a;",
          "g -> { if (!g) b == 0; else disable soft a; }"}) {
      EXPECT_TRUE(BothValuesDrawn(DisabledBy(place, directive)))
          << ItemPlaceName(place) << ": " << directive;
    }
  }
}

TEST(DisableSoftCases, ARandomConditionDecidesWhereTheSoftHolds) {
  for (ItemPlace place : kClassPlaces) {
    for (const char* directive :
         {"b inside {1, 2}; (b == 1) -> disable soft a;",
          "b inside {1, 2}; if (b == 1) disable soft a;",
          "b inside {1, 2}; if (b == 2) g == 1; else disable soft a;"}) {
      EXPECT_EQ(DisableAt(place, directive, "o.b == 1 || o.a == 3"), "32\n")
          << ItemPlaceName(place) << ": " << directive;
      EXPECT_TRUE(BothValuesDrawn(DisabledBy(place, directive)))
          << ItemPlaceName(place) << ": " << directive;
    }
  }
}

struct ClassParts {
  std::string vars;
  std::string items;
  std::string after;
};

std::string CountAt(ItemPlace place, const ClassParts& parts,
                    const std::string& directive, const std::string& check) {
  const std::string kOther = "class D; rand bit [1:0] v; endclass\n";
  const std::string kVars = "  " + parts.vars + "\n";
  const std::string kAfter = "  " + parts.after + "\n";
  const std::string kOpened = "  constraint k { " + parts.items;
  switch (place) {
    case ItemPlace::kOutOfBlock:
      return SoftCount(kOther, kVars + "  constraint k;\n" + kAfter,
                       "constraint C::k { " + parts.items + directive + " }\n",
                       "o.randomize()", check);
    case ItemPlace::kInline:
      return SoftCount(kOther, kVars + kOpened + "}\n" + kAfter, "",
                       "o.randomize() with { " + directive + " }", check);
    default:
      return SoftCount(kOther, kVars + kOpened + directive + " }\n" + kAfter,
                       "", "o.randomize()", check);
  }
}

std::string WithConditionAt(ItemPlace place, const std::string& vars,
                            const std::string& condition,
                            const std::string& check) {
  return CountAt(
      place,
      {.vars = "rand bit [3:0] a; " + vars, .items = kSoftThree, .after = ""},
      condition + " -> disable soft a;", check);
}

TEST(DisableSoftCases, AConditionReadsWhateverIsDrawn) {
  struct Read {
    const char* vars;
    const char* condition;
    const char* holds;
  };
  for (const Read& read :
       {Read{.vars = "rand bit [1:0] w[3];",
             .condition = "w[1] inside {1, 2}; (w[1] == 1)",
             .holds = "o.w[1] == 1"},
        Read{.vars = "rand bit [1:0] w[3];",
             .condition = "w[1] inside {1, 2}; (this.w[1] == 1)",
             .holds = "o.w[1] == 1"},
        Read{.vars = "rand bit [3:0] b;",
             .condition = "b inside {1, 2}; (this.b == 1)",
             .holds = "o.b == 1"},
        Read{.vars = "rand D h = new;",
             .condition = "h.v inside {1, 2}; (this.h.v == 1)",
             .holds = "o.h.v == 1"},
        Read{.vars = "rand bit w[];",
             .condition = "w.size() inside {1, 2}; (w.size() == 1)",
             .holds = "o.w.size() == 1"},
        Read{.vars = "rand real r;",
             .condition = "r dist {0.25 := 1, 0.75 := 1}; (r > 0.5)",
             .holds = "o.r > 0.5"},
        Read{.vars = "rand real r;",
             .condition = "r >= 0.0; r <= 1.0; (r > 0.5)",
             .holds = "o.r > 0.5"},
        Read{.vars = "rand D h = new; rand bit [3:0] b;",
             .condition = "b inside {1, 2}; (b == 1)",
             .holds = "o.b == 1"},
        Read{.vars = "rand D h = new;",
             .condition = "h.v inside {1, 2}; (h.v == 1)",
             .holds = "o.h.v == 1"}}) {
    for (ItemPlace place : kClassPlaces) {
      EXPECT_EQ(WithConditionAt(place, read.vars, read.condition,
                                std::string(read.holds) + " || o.a == 3"),
                "32\n")
          << ItemPlaceName(place) << ": " << read.vars;
      EXPECT_TRUE(BothValuesDrawn(
          WithConditionAt(place, read.vars, read.condition, "o.a == 3")))
          << ItemPlaceName(place) << ": " << read.vars;
    }
  }
}

TEST(DisableSoftCases, AConditionReadsAStateVariableThroughThis) {
  for (ItemPlace place : kClassPlaces) {
    for (const char* vars :
         {"bit g = 1;", "bit g = 1; rand bit gg; rand D h = new;"}) {
      EXPECT_EQ(WithConditionAt(place, vars, "!this.g", "o.a == 3"), "32\n")
          << ItemPlaceName(place) << ": " << vars;
      EXPECT_TRUE(
          BothValuesDrawn(WithConditionAt(place, vars, "this.g", "o.a == 3")))
          << ItemPlaceName(place) << ": " << vars;
    }
  }
}

TEST(DisableSoftCases, AConditionReadsTheSizeAnArrayHasWhenNothingDrawsIt) {
  const std::string kVars =
      "rand bit w[]; function new(); w = new[2]; endfunction";
  for (ItemPlace place : kClassPlaces) {
    EXPECT_EQ(WithConditionAt(place, kVars, "(w.size() == 1)", "o.a == 3"),
              "32\n")
        << ItemPlaceName(place);
    EXPECT_TRUE(BothValuesDrawn(
        WithConditionAt(place, kVars, "(w.size() == 2)", "o.a == 3")))
        << ItemPlaceName(place);
  }
}

std::string DistributionAt(ItemPlace place, const std::string& soft,
                           const std::string& condition,
                           const std::string& check) {
  return CountAt(place,
                 {.vars = "rand bit [3:0] a, b; rand real r;",
                  .items = "soft a dist {" + soft + "}; r >= 0.0; r <= 1.0; ",
                  .after = ""},
                 condition + " -> disable soft a;", check);
}

TEST(DisableSoftCases, ADistributionHoldsWhereTheConditionIsFalse) {
  struct Condition {
    const char* condition;
    const char* holds;
  };
  for (const Condition& drawn :
       {Condition{.condition = "b inside {1, 2}; (b == 1)",
                  .holds = "o.b == 1"},
        Condition{.condition = "b >= 1; b <= 2; (b == 1)", .holds = "o.b == 1"},
        Condition{.condition = "(r > 0.5)", .holds = "o.r > 0.5"}}) {
    for (ItemPlace place : kClassPlaces) {
      EXPECT_EQ(DistributionAt(place, "3 := 1", drawn.condition,
                               std::string(drawn.holds) + " || o.a == 3"),
                "32\n")
          << ItemPlaceName(place) << ": " << drawn.condition;
      EXPECT_NE(DistributionAt(place, "3 := 1", drawn.condition, "o.a == 3"),
                "32\n")
          << ItemPlaceName(place) << ": " << drawn.condition;
    }
  }
}

TEST(DisableSoftCases, ADistributionKeepsItsWeightsWhereTheConditionIsFalse) {
  const char* const kNeverHolds = "b inside {2, 5}; (b == 1)";
  const char* const kWeights = "3 := 1, 4 := 99";
  for (ItemPlace place : kClassPlaces) {
    EXPECT_EQ(DistributionAt(place, "3 := 1", kNeverHolds, "o.a == 3"), "32\n")
        << ItemPlaceName(place);
    EXPECT_EQ(
        DistributionAt(place, kWeights, kNeverHolds, "o.a == 3 || o.a == 4"),
        "32\n")
        << ItemPlaceName(place);
    EXPECT_LT(
        std::stoi(DistributionAt(place, kWeights, kNeverHolds, "o.a == 3")), 4)
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, ARealSetHoldsWhereTheConditionIsFalse) {
  auto counted = [](const std::string& b, const std::string& check) {
    return SoftCount("",
                     "  rand real r;\n"
                     "  rand bit [3:0] b;\n"
                     "  constraint k { r >= 0.0; r <= 8.0;\n"
                     "    soft r inside {2.5, 3.5}; b inside {" +
                         b + "};\n    (b == 1) -> disable soft r; }\n",
                     "", "o.randomize()", check);
  };
  EXPECT_EQ(counted("1, 2", "o.b == 1 || o.r == 2.5 || o.r == 3.5"), "32\n");
  EXPECT_NE(counted("1, 2", "o.r == 2.5 || o.r == 3.5"), "32\n");
  EXPECT_EQ(counted("2, 5", "o.r == 2.5 || o.r == 3.5"), "32\n");
}

int DirectiveHeldOf3000(const std::string& items) {
  SimFixture f;
  return std::stoi(RunCapture(
      "class C;\n"
      "  rand int a;\n"
      "  rand bit [3:0] b;\n"
      "  constraint k { soft a == 3; b inside {1, 2};\n"
      "    (b == 1) -> disable soft a; " +
          items +
          " }\n"
          "endclass\n"
          "module t;\n"
          "  int held = 0;\n"
          "  initial begin\n"
          "    static C o = new;\n"
          "    repeat (3000) if (o.randomize() && o.b == 1) held++;\n"
          "    $display(\"%0d\", held);\n"
          "  end\n"
          "endmodule\n",
      f));
}

TEST(DisableSoftCases, EveryLegalCombinationIsAsLikelyUnderADrawnCondition) {
  const int kDirectiveHeld = DirectiveHeldOf3000("a inside {3, 4};");
  EXPECT_GT(kDirectiveHeld, 1850);
  EXPECT_LT(kDirectiveHeld, 2150);
}

TEST(DisableSoftCases, AConditionSolvedFirstIsAsOftenTrueAsFalse) {
  for (const char* items :
       {"a inside {3, 4}; solve b before a;", "solve b before a;"}) {
    const int kDirectiveHeld = DirectiveHeldOf3000(items);
    EXPECT_GT(kDirectiveHeld, 1350) << items;
    EXPECT_LT(kDirectiveHeld, 1650) << items;
  }
}

TEST(DisableSoftCases, ABoundHoldsWhereTheConditionIsFalse) {
  auto counted = [](const std::string& b, const std::string& check) {
    return SoftCount("",
                     "  rand int unsigned x;\n"
                     "  rand bit [3:0] b;\n"
                     "  constraint k { soft x < 10; b inside {" +
                         b + "};\n    (b == 1) -> disable soft x; }\n",
                     "", "o.randomize()", check);
  };
  EXPECT_EQ(counted("1, 2", "o.b == 1 || o.x < 10"), "32\n");
  EXPECT_NE(counted("1, 2", "o.x < 10"), "32\n");
  EXPECT_EQ(counted("2, 5", "o.x < 10"), "32\n");
}

TEST(DisableSoftCases, AWideVariableHoldsWhereTheConditionIsFalse) {
  auto counted = [](const std::string& soft, const std::string& check) {
    return SoftCount("",
                     "  rand int a, c;\n"
                     "  rand bit [3:0] b;\n"
                     "  constraint k { soft " +
                         soft +
                         "; b inside {2, 5};\n"
                         "    (b == 1) -> disable soft a; }\n",
                     "", "o.randomize()", check);
  };
  EXPECT_EQ(counted("a == 3", "o.a == 3"), "32\n");
  EXPECT_EQ(counted("a inside {3, 4}", "o.a == 3 || o.a == 4"), "32\n");
  EXPECT_EQ(counted("a == c + 1", "o.a == o.c + 1"), "32\n");
}

std::string SizeUnder(ItemPlace place, const std::string& condition,
                      const std::string& check) {
  return CountAt(place,
                 {.vars = "rand bit q[]; rand bit [3:0] b; bit g = 1;",
                  .items = "soft q.size() == 3; q.size() inside {3, 4}; "
                           "b inside {1, 2}; ",
                  .after = ""},
                 condition + " -> disable soft q.size;", check);
}

TEST(DisableSoftCases, AFalseConditionKeepsTheSoftOnASize) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_EQ(SizeUnder(place, "!g", "o.q.size() == 3"), "32\n")
        << ItemPlaceName(place);
    EXPECT_TRUE(BothValuesDrawn(SizeUnder(place, "g", "o.q.size() == 3")))
        << ItemPlaceName(place);
    EXPECT_EQ(SizeUnder(place, "(b == 1)", "o.b == 1 || o.q.size() == 3"),
              "32\n")
        << ItemPlaceName(place);
    EXPECT_TRUE(
        BothValuesDrawn(SizeUnder(place, "(b == 1)", "o.q.size() == 3")))
        << ItemPlaceName(place);
  }
}

std::string OnlySoftOnSizeAt(ItemPlace place, const std::string& array,
                             const std::string& condition,
                             const std::string& check) {
  return CountAt(place,
                 {.vars = array + " rand bit [3:0] b; bit g = 1;",
                  .items = "soft q.size() == 3; b inside {1, 2}; ",
                  .after = ""},
                 condition + " -> disable soft q.size;", check);
}

TEST(DisableSoftCases, AnArrayKeepsItsSizeWhereItsOnlySoftIsDiscarded) {
  for (const char* array :
       {"rand bit q[]; function void pre_randomize(); q = new[2]; "
        "endfunction",
        "rand bit q[$]; function void pre_randomize(); q = {1, 0}; "
        "endfunction"}) {
    for (ItemPlace place : kClassPlaces) {
      EXPECT_EQ(OnlySoftOnSizeAt(place, array, "g", "o.q.size() == 2"), "32\n")
          << ItemPlaceName(place) << ": " << array;
      EXPECT_EQ(OnlySoftOnSizeAt(place, array, "!g", "o.q.size() == 3"), "32\n")
          << ItemPlaceName(place) << ": " << array;
      EXPECT_EQ(OnlySoftOnSizeAt(place, array, "(b == 1)",
                                 "o.q.size() == (o.b == 1 ? 2 : 3)"),
                "32\n")
          << ItemPlaceName(place) << ": " << array;
      EXPECT_TRUE(BothValuesDrawn(
          OnlySoftOnSizeAt(place, array, "(b == 1)", "o.q.size() == 2")))
          << ItemPlaceName(place) << ": " << array;
    }
  }
}

std::string AmongOtherSoftsAt(ItemPlace place, const std::string& directive,
                              const std::string& check) {
  return CountAt(
      place,
      {.vars = "rand bit q[]; rand bit [3:0] a; bit g = 1;",
       .items = "soft q.size() == 3; soft a == 3; a inside {3, 4}; ",
       .after = "constraint off { soft q.size() == 4; }\n"
                "  function new(); this.off.constraint_mode(0); endfunction\n"
                "  function void pre_randomize(); q = new[2]; endfunction"},
      directive, check);
}

TEST(DisableSoftCases, OtherSoftsAndInactiveBlocksDoNotSizeAnArray) {
  const std::string kFour = "disable soft a; soft a dist {4 := 1};";
  for (ItemPlace place : kClassPlaces) {
    EXPECT_EQ(AmongOtherSoftsAt(place, "g -> disable soft q.size;",
                                "o.q.size() == 2 && o.a == 3"),
              "32\n")
        << ItemPlaceName(place);
    EXPECT_EQ(AmongOtherSoftsAt(place, "!g -> disable soft q.size;",
                                "o.q.size() == 3"),
              "32\n")
        << ItemPlaceName(place);
    EXPECT_EQ(AmongOtherSoftsAt(place, "disable soft a;", "o.q.size() == 3"),
              "32\n")
        << ItemPlaceName(place);
    EXPECT_TRUE(BothValuesDrawn(
        AmongOtherSoftsAt(place, "disable soft a;", "o.a == 3")))
        << ItemPlaceName(place);
    EXPECT_EQ(AmongOtherSoftsAt(place, "g -> disable soft q.size; " + kFour,
                                "o.q.size() == 2 && o.a == 4"),
              "32\n")
        << ItemPlaceName(place);
    EXPECT_EQ(AmongOtherSoftsAt(place, "!g -> disable soft q.size; " + kFour,
                                "o.q.size() == 3 && o.a == 4"),
              "32\n")
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, AnInlineConditionReadsTheVariablesOfTheCaller) {
  auto called = [](const std::string& condition) {
    SimFixture f;
    return RunCapture(
        "class C;\n"
        "  rand bit [3:0] a;\n"
        "  constraint k { soft a == 3; a inside {3, 4}; }\n"
        "endclass\n"
        "module t;\n"
        "  function automatic void run(bit on);\n"
        "    C o = new;\n"
        "    int held = 0;\n"
        "    repeat (32)\n"
        "      if (o.randomize() with { if (" +
            condition +
            ") disable soft a; } && o.a == 3) held++;\n"
            "    $display(\"%0d\", held);\n"
            "  endfunction\n"
            "  initial run(1);\n"
            "endmodule\n",
        f);
  };
  EXPECT_EQ(called("!on"), "32\n");
  EXPECT_EQ(called("!local::on"), "32\n");
  EXPECT_TRUE(BothValuesDrawn(called("on")));
  EXPECT_TRUE(BothValuesDrawn(called("local::on")));
}

TEST(DisableSoftCases, AConditionBelongsToTheDirectiveUnderIt) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_EQ(DisabledBy(place, "disable soft u[1]; if (!g) disable soft a;"),
              "32\n")
        << ItemPlaceName(place);
    EXPECT_EQ(
        DisabledBy(place, "if (g) disable soft b; if (!g) disable soft a;"),
        "32\n")
        << ItemPlaceName(place);
    EXPECT_TRUE(BothValuesDrawn(
        DisabledBy(place, "if (!g) disable soft b; if (g) disable soft a;")))
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, AFalseConditionLeavesAContradictedSoftGivenUp) {
  for (ItemPlace place : kClassPlaces) {
    for (const char* directive :
         {"if (!g) disable soft a;", "b == 2; if (b == 1) disable soft a;"}) {
      EXPECT_EQ(
          SoftAt(place,
                 std::string("soft a == 3; a inside {4, 5}; ") + directive,
                 "o.a == 4 || o.a == 5"),
          "32\n")
          << ItemPlaceName(place) << ": " << directive;
    }
  }
}

TEST(DisableSoftCases, AConditionInAForeachBodyThatHoldsDiscards) {
  for (ItemPlace place : kClassPlaces) {
    for (const char* directive : {"foreach (u[i]) if (i == 2) disable soft a;",
                                  "foreach (u[i]) if (g) disable soft a;",
                                  "if (g) foreach (u[i]) disable soft a;"}) {
      EXPECT_TRUE(BothValuesDrawn(DisabledBy(place, directive)))
          << ItemPlaceName(place) << ": " << directive;
    }
  }
}

TEST(DisableSoftCases, AFalseConditionAroundAForeachKeepsTheSoft) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_EQ(DisabledBy(place, "if (!g) foreach (u[i]) disable soft a;"),
              "32\n")
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, ADirectiveInAForeachBodyDiscards) {
  for (ItemPlace place : kClassPlaces) {
    EXPECT_TRUE(
        BothValuesDrawn(DisabledBy(place, "foreach (u[i]) disable soft a;")))
        << ItemPlaceName(place);
  }
}

TEST(DisableSoftCases, DISABLED_ADirectiveOnTheIteratedElementsDiscards) {
  for (ItemPlace place : kEveryItemPlace) {
    EXPECT_TRUE(BothValuesDrawn(
        DisableAt(place, "foreach (u[i]) disable soft u[i];", "o.u[2] == 1")))
        << ItemPlaceName(place);
  }
}

std::string Derived(const std::string& base_item, const std::string& item) {
  SimFixture f;
  return RunCapture(
      "class B;\n"
      "  rand bit [3:0] a;\n"
      "  constraint k { a inside {3, 4}; " +
          base_item +
          " }\n"
          "endclass\n"
          "class C extends B;\n"
          "  constraint d { " +
          item +
          " }\n"
          "endclass\n"
          "module t;\n"
          "  int n, held = 0;\n"
          "  initial begin\n"
          "    static C o = new;\n"
          "    for (n = 0; n < 32; n++)\n"
          "      if (o.randomize() && o.a == 3) held++;\n"
          "    $display(\"%0d\", held);\n"
          "  end\n"
          "endmodule\n",
      f);
}

TEST(DisableSoftCases, ADerivedDirectiveDiscardsTheBasesSoft) {
  EXPECT_TRUE(BothValuesDrawn(Derived("soft a == 3;", "disable soft a;")));
}

TEST(DisableSoftCases, ABaseDirectiveKeepsTheDerivedSoft) {
  EXPECT_EQ(Derived("disable soft a;", "soft a == 3;"), "32\n");
}

TEST(DisableSoftCases, DISABLED_AContainerDirectiveDiscardsTheContainedSoft) {
  const std::string kHeld =
      "class D;\n"
      "  rand bit [3:0] v;\n"
      "  constraint k { soft v == 3; }\n"
      "endclass\n";
  const std::string kBody =
      "  rand D h;\n"
      "  function new(); h = new; endfunction\n";
  EXPECT_TRUE(BothValuesDrawn(SoftCount(
      kHeld,
      kBody + "  constraint c { disable soft h.v; h.v inside {3, 4}; }\n", "",
      "o.randomize()", "o.h.v == 3")));
  EXPECT_EQ(SoftCount(kHeld, kBody + "  constraint c { h.v inside {3, 4}; }\n",
                      "", "o.randomize()", "o.h.v == 3"),
            "32\n");
}

TEST(DisableSoftCases, ADirectiveNamingAnyVariableOfARelationDiscardsIt) {
  const std::string kSum =
      "  rand bit [3:0] x, y;\n"
      "  constraint k { soft x + y == 5; ";
  EXPECT_EQ(SoftCount("", kSum + "}\n", "", "o.randomize()", "o.x + o.y == 5"),
            "32\n");
  for (const char* directive : {"disable soft x; }\n", "disable soft y; }\n"}) {
    EXPECT_NE(
        SoftCount("", kSum + directive, "", "o.randomize()", "o.x + o.y == 5"),
        "32\n")
        << directive;
  }
}

}  // namespace
