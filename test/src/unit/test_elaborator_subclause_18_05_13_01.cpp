#include <gtest/gtest.h>

#include <string>
#include <utility>

#include "fixture_elaborator.h"
#include "helpers_constraint_item_places.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(SoftConstraintVariable, SoftOnRandVariableAccepted) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int x;\n"
             "  constraint c { soft x == 3; }\n"
             "endclass\n"
             "module m; endmodule\n"));
}

TEST(SoftConstraintVariable, SoftOnRandcVariableRejected) {
  ElabFixture f;
  EXPECT_FALSE(
      ElabOk("class C;\n"
             "  randc bit [3:0] x;\n"
             "  rand int y;\n"
             "  constraint c { soft x == 3; }\n"
             "endclass\n"
             "module m; endmodule\n",
             f));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a soft constraint may not be specified on randc variable 'x'", 4,
      "18.5.13.1"));
}

TEST(SoftConstraintVariable, SoftOnRandcInSetMembershipRejected) {
  ElabFixture f;
  EXPECT_FALSE(
      ElabOk("class C;\n"
             "  randc bit [3:0] x;\n"
             "  constraint c { soft x inside {[1:2]}; }\n"
             "endclass\n"
             "module m; endmodule\n",
             f));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a soft constraint may not be specified on randc variable 'x'", 3,
      "18.5.13.1"));
}

TEST(SoftConstraintVariable, SoftDistOnRandVariableAccepted) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int x;\n"
             "  constraint c { soft x dist {1 := 1, 2 := 1}; }\n"
             "endclass\n"
             "module m; endmodule\n"));
}

TEST(SoftConstraintVariable, SoftDistOnRandcVariableRejected) {
  ElabFixture f;
  EXPECT_FALSE(
      ElabOk("class C;\n"
             "  randc bit [3:0] x;\n"
             "  constraint c { soft x dist {1 := 1, 2 := 1}; }\n"
             "endclass\n"
             "module m; endmodule\n",
             f));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a soft constraint may not be specified on randc variable 'x'", 3,
      "18.5.13.1"));
}

TEST(SoftConstraintVariable, RandcInHardConstraintNotFlagged) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  randc bit [3:0] x;\n"
             "  rand int y;\n"
             "  constraint c { x < y; soft y == 3; }\n"
             "endclass\n"
             "module m; endmodule\n"));
}

TEST(SoftConstraintVariable, RandcInHardConstraintAfterSoftNotFlagged) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  rand int y;\n"
             "  randc bit [3:0] x;\n"
             "  constraint c { soft y == 3; x < y; }\n"
             "endclass\n"
             "module m; endmodule\n"));
}

TEST(SoftConstraintVariable, RandcInLaterSoftConstraintRejected) {
  ElabFixture f;
  EXPECT_FALSE(
      ElabOk("class C;\n"
             "  rand int y;\n"
             "  randc bit [3:0] x;\n"
             "  constraint c { soft y == 1; soft x == 2; }\n"
             "endclass\n"
             "module m; endmodule\n",
             f));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a soft constraint may not be specified on randc variable 'x'", 4,
      "18.5.13.1"));
}

TEST(SoftConstraintVariable, SoftOnInheritedRandcRejected) {
  ElabFixture f;
  EXPECT_FALSE(
      ElabOk("class B;\n"
             "  randc bit [3:0] cy;\n"
             "endclass\n"
             "class D extends B;\n"
             "  rand int r;\n"
             "  constraint c { soft cy < r; }\n"
             "endclass\n"
             "module m; endmodule\n",
             f));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a soft constraint may not be specified on randc variable 'cy'", 6,
      "18.5.13.1"));
}

constexpr ItemPlace kClassPlaces[] = {
    ItemPlace::kClassBlock, ItemPlace::kOutOfBlock, ItemPlace::kInline};

const char* const kRandcDecl =
    "randc bit [3:0] x; randc bit [1:0] ra[2]; rand bit g; rand int y; rand "
    "bit [1:0] ry[2];";

void ExpectRandcSoftReported(ItemPlace place, const std::string& item,
                             const std::string& name) {
  ElabFixture f;
  ElaborateSrc(ItemIn(place, kRandcDecl, item), f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a soft constraint may not be specified on randc variable '" + name + "'",
      5, "18.5.13.1"))
      << ItemPlaceName(place) << ": " << item;
}

void ExpectSoftAccepted(ItemPlace place, const std::string& item) {
  EXPECT_TRUE(ElabOk(ItemIn(place, kRandcDecl, item)))
      << ItemPlaceName(place) << ": " << item;
}

TEST(SoftConstraintVariable, ASoftOnARandcVariableIsRejectedInEveryConstruct) {
  for (ItemPlace place : {ItemPlace::kClassBlock, ItemPlace::kOutOfBlock}) {
    ExpectRandcSoftReported(place, "soft x == 3;", "x");
    ExpectRandcSoftReported(place, "g -> soft x == 3;", "x");
    ExpectRandcSoftReported(place, "if (g) soft x == 3;", "x");
    ExpectRandcSoftReported(place, "if (g) y == 1; else soft x == 3;", "x");
    ExpectRandcSoftReported(place, "foreach (ra[i]) soft ra[i] == 1;", "ra");
  }
}

TEST(SoftConstraintVariable,
     DISABLED_ASoftOnARandcVariableIsRejectedInRandomizeWith) {
  ExpectRandcSoftReported(ItemPlace::kInline, "soft x == 3;", "x");
  ExpectRandcSoftReported(ItemPlace::kInline, "g -> soft x == 3;", "x");
  ExpectRandcSoftReported(ItemPlace::kInline,
                          "foreach (ra[i]) soft ra[i] == 1;", "ra");
}

TEST(SoftConstraintVariable, ASoftOnARandVariableIsAcceptedInEveryConstruct) {
  for (ItemPlace place : kClassPlaces) {
    for (const char* item :
         {"soft y == 3;", "g -> soft y == 3;", "if (g) soft y == 3;",
          "if (g) x == 1; else soft y == 3;",
          "foreach (ry[i]) soft ry[i] == 1;"}) {
      ExpectSoftAccepted(place, item);
    }
  }
}

const char* const kPairDecl =
    "rand s_t v; rand n_t w; randc bit [1:0] a; randc bit [1:0] b; rand bit g; "
    "rand bit [1:0] y;";
const char* const kPairTypes =
    "typedef struct packed { bit [1:0] a, b; } s_t; typedef struct packed { "
    "s_t p; bit [1:0] a; } n_t;";

TEST(SoftConstraintVariable, AMemberKeyOfAPatternNamesNoVariable) {
  for (ItemPlace place : kClassPlaces) {
    for (const char* item :
         {"soft v == s_t'{a: 2, b: 1};", "soft v == s_t'{b: 1, a: y};",
          "soft w == n_t'{p: '{a: 2, b: 1}, a: 3};",
          "if (g) soft v == s_t'{a: 2, b: 1};"}) {
      EXPECT_TRUE(ElabOk(ItemIn(place, kPairDecl, item, kPairTypes)))
          << ItemPlaceName(place) << ": " << item;
    }
  }
}

TEST(SoftConstraintVariable, ARandcVariableBesideAColonIsStillRejected) {
  const std::pair<const char*, const char*> kItems[] = {
      {"soft v == s_t'{a: b, b: 1};", "b"},
      {"soft v == s_t'{b: 1, a: b};", "b"},
      {"soft v == s_t'{b, 1};", "b"},
      {"soft y == (g ? a : 2);", "a"},
      {"soft y inside {0, [a:3]};", "a"}};
  for (ItemPlace place : {ItemPlace::kClassBlock, ItemPlace::kOutOfBlock}) {
    for (const auto& [kItem, kName] : kItems) {
      ElabFixture f;
      ElaborateSrc(ItemIn(place, kPairDecl, kItem, kPairTypes), f);
      EXPECT_TRUE(ReportedError(
          f.diag.Diagnostics(),
          std::string(
              "a soft constraint may not be specified on randc variable '") +
              kName + "'",
          6, "18.5.13.1"))
          << ItemPlaceName(place) << ": " << kItem;
    }
  }
}

TEST(SoftConstraintVariable, DISABLED_ASoftOnARandcMemberOfAHandleIsRejected) {
  for (ItemPlace place : kClassPlaces) {
    ElabFixture f;
    ElaborateSrc(
        ItemIn(place, "rand D h; rand int z;", "soft h.x == 3;",
               "class D; randc bit [3:0] x; rand bit [3:0] w; endclass"),
        f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "a soft constraint may not be specified on randc variable 'h.x'", 6,
        "18.5.13.1"))
        << ItemPlaceName(place);
    EXPECT_TRUE(ElabOk(ItemIn(place, "rand D h; rand int z;", "soft h.w == 3;",
                              "class D; randc bit [3:0] x; rand bit [3:0] w; "
                              "endclass")))
        << ItemPlaceName(place);
  }
}

}  // namespace
