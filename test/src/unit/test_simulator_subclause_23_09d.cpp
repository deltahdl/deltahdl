#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct Place {
  std::string_view opening;
  std::string_view closing;
};

constexpr Place kPlaces[] = {
    {.opening = "module m;\n", .closing = ""},
    {.opening = "", .closing = "module m;\n"},
    {.opening = "package pk;\n",
     .closing = "endpackage\nmodule m;\n  import pk::*;\n"},
};

struct Hiding {
  std::string_view declared;
  std::string_view run;
};

void ExpectInEachPlace(std::string_view outer, const Hiding& local,
                       std::string_view after, std::string_view expected) {
  for (const Place& place : kPlaces) {
    const std::string kDesign = std::format(
        "{0}{1}{2}{3}"
        "  int ok;\n"
        "  initial begin\n"
        "{4}{4}{5}"
        "  end\n"
        "endmodule\n",
        place.opening, outer, local.declared, place.closing, local.run, after);
    SCOPED_TRACE(kDesign);
    SimFixture f;
    EXPECT_EQ(RunCapture(kDesign, f), expected);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

constexpr std::string_view kColors =
    "typedef enum {RED, GREEN, BLUE} color_t;\n";

constexpr Hiding kLocalColors[] = {
    {.declared = "function automatic void show(color_t e);\n"
                 "  $display(\"%s\", e.name());\n"
                 "endfunction\n",
     .run = "    show(GREEN);\n"},
    {.declared = "function static void show(color_t e);\n"
                 "  $display(\"%s\", e.name());\n"
                 "endfunction\n",
     .run = "    show(GREEN);\n"},
    {.declared = "task automatic show(color_t e);\n"
                 "  $display(\"%s\", e.name());\n"
                 "endtask\n",
     .run = "    show(GREEN);\n"},
    {.declared = "task static show(color_t e);\n"
                 "  $display(\"%s\", e.name());\n"
                 "endtask\n",
     .run = "    show(GREEN);\n"},
    {.declared = "function automatic void show();\n"
                 "  color_t e = GREEN;\n"
                 "  $display(\"%s\", e.name());\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "function static void show();\n"
                 "  static color_t e = GREEN;\n"
                 "  $display(\"%s\", e.name());\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "task automatic show();\n"
                 "  color_t e = GREEN;\n"
                 "  $display(\"%s\", e.name());\n"
                 "endtask\n",
     .run = "    show();\n"},
    {.declared = "task static show();\n"
                 "  static color_t e = GREEN;\n"
                 "  $display(\"%s\", e.name());\n"
                 "endtask\n",
     .run = "    show();\n"},
    {.declared = "",
     .run = "    begin\n"
            "      automatic color_t e = GREEN;\n"
            "      $display(\"%s\", e.name());\n"
            "    end\n"},
    {.declared = "",
     .run = "    begin\n"
            "      static color_t e = GREEN;\n"
            "      $display(\"%s\", e.name());\n"
            "    end\n"},
    {.declared = "",
     .run = "    begin\n"
            "      automatic enum {OFF, GREEN} e = GREEN;\n"
            "      $display(\"%s\", e.name());\n"
            "    end\n"},
    {.declared = "int keyed [color_t];\n",
     .run = "    keyed[GREEN] = 4;\n"
            "    foreach (keyed[e]) $display(\"%s\", e.name());\n"},
    {.declared = "int keyed [color_t];\n"
                 "function automatic void show();\n"
                 "  foreach (keyed[e]) $display(\"%s\", e.name());\n"
                 "endfunction\n",
     .run = "    keyed[GREEN] = 4; show();\n"},
    {.declared = "int keyed [int][color_t];\n",
     .run = "    keyed[3][GREEN] = 4;\n"
            "    foreach (keyed[k, e]) $display(\"%s\", e.name());\n"},
    {.declared = "color_t c = GREEN;\n"
                 "function automatic void show(ref color_t e);\n"
                 "  $display(\"%s\", e.name());\n"
                 "endfunction\n",
     .run = "    show(c);\n"},
    {.declared = "color_t c [$] = '{RED, GREEN};\n"
                 "function automatic void show(ref color_t e);\n"
                 "  $display(\"%s\", e.name());\n"
                 "endfunction\n",
     .run = "    show(c[1]);\n"},
};

TEST(LocalEnumerations, LeaveTheOuterIntAnInt) {
  const std::string kOuter = std::format("{}int e = 9;\n", kColors);
  for (const Hiding& local : kLocalColors) {
    ExpectInEachPlace(kOuter, local,
                      "    ok = $cast(e, 7); $display(\"%0d %0d\", ok, e);\n",
                      "GREEN\nGREEN\n1 7\n");
  }
}

constexpr Hiding kLocalInts[] = {
    {.declared = "function automatic void show(int e);\n"
                 "  int taken = $cast(e, 7);\n"
                 "  $display(\"%0d %p\", taken, e);\n"
                 "endfunction\n",
     .run = "    show(1);\n"},
    {.declared = "function automatic void show();\n"
                 "  int e;\n"
                 "  int taken = $cast(e, 7);\n"
                 "  $display(\"%0d %p\", taken, e);\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "task automatic show();\n"
                 "  int e;\n"
                 "  int taken = $cast(e, 7);\n"
                 "  $display(\"%0d %p\", taken, e);\n"
                 "endtask\n",
     .run = "    show();\n"},
    {.declared = "",
     .run = "    begin\n"
            "      automatic int e = 1;\n"
            "      ok = $cast(e, 7); $display(\"%0d %p\", ok, e);\n"
            "    end\n"},
    {.declared = "",
     .run = "    begin\n"
            "      static int e = 1;\n"
            "      ok = $cast(e, 7); $display(\"%0d %p\", ok, e);\n"
            "    end\n"},
};

TEST(LocalEnumerations, OfTheOuterVariableDoNotReachALocalInt) {
  const std::string kOuter = std::format("{}color_t e = RED;\n", kColors);
  for (const Hiding& local : kLocalInts) {
    ExpectInEachPlace(kOuter, local,
                      "    ok = $cast(e, 7); $display(\"%0d %p\", ok, e);\n",
                      "1 7\n1 7\n0 RED\n");
  }
}

TEST(LocalEnumerations, OfAnOuterArrayDoNotReachAnArrayFormalOfInts) {
  for (std::string_view dim : {"[$]", "[]", "[1]"}) {
    const std::string kOuter =
        std::format("{}color_t e {} = '{{GREEN}};\n", kColors, dim);
    const std::string kShow = std::format(
        "function automatic void show(int e {});\n"
        "  $display(\"%p\", e);\n"
        "endfunction\n",
        dim);
    ExpectInEachPlace(kOuter, {.declared = kShow, .run = "    show('{1});\n"},
                      "    $display(\"%p\", e);\n", "'{1}\n'{1}\n'{GREEN}\n");
  }
}

TEST(LocalEnumerations, OfAPatternVariableLeaveTheOuterIntAnInt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  typedef enum {RED, GREEN, BLUE} color_t;\n"
                       "  typedef union tagged { int Num; color_t Col; } u_t;\n"
                       "  int e = 9;\n"
                       "  int ok;\n"
                       "  u_t u;\n"
                       "  initial begin\n"
                       "    u = tagged Col GREEN;\n"
                       "    if (u matches tagged Col .e) $display(\"%p\", e);\n"
                       "    ok = $cast(e, 7); $display(\"%0d %0d\", ok, e);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "GREEN\n1 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr Hiding kLocalReals[] = {
    {.declared = "function automatic void show(real r);\n"
                 "  $display(\"%g\", r * 2);\n"
                 "endfunction\n",
     .run = "    show(1.5);\n"},
    {.declared = "function automatic void show();\n"
                 "  real r = 1.5;\n"
                 "  $display(\"%g\", r * 2);\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "task automatic show();\n"
                 "  shortreal r = 1.5;\n"
                 "  $display(\"%g\", r * 2);\n"
                 "endtask\n",
     .run = "    show();\n"},
    {.declared = "",
     .run = "    begin\n"
            "      automatic real r = 1.5;\n"
            "      $display(\"%g\", r * 2);\n"
            "    end\n"},
    {.declared = "",
     .run = "    begin\n"
            "      static realtime r = 1.5;\n"
            "      $display(\"%g\", r * 2);\n"
            "    end\n"},
};

TEST(LocalReals, LeaveTheOuterIntAnInt) {
  for (const Hiding& local : kLocalReals) {
    ExpectInEachPlace("int r = 5;\n", local,
                      "    $display(\"%0d\", r / 2 * 2);\n"
                      "    r = 2.7; $display(\"%0d\", r);\n",
                      "3\n3\n4\n3\n");
  }
}

constexpr Hiding kLocalIntsBesideAReal[] = {
    {.declared = "function automatic void show(int r);\n"
                 "  $display(\"%0d\", r / 2 * 2);\n"
                 "endfunction\n",
     .run = "    show(5);\n"},
    {.declared = "task automatic show();\n"
                 "  int r = 5;\n"
                 "  $display(\"%0d\", r / 2 * 2);\n"
                 "endtask\n",
     .run = "    show();\n"},
    {.declared = "",
     .run = "    begin\n"
            "      automatic int r = 4.6;\n"
            "      $display(\"%0d\", r / 2 * 2);\n"
            "    end\n"},
    {.declared = "",
     .run = "    begin\n"
            "      static int r = 5;\n"
            "      $display(\"%0d\", r / 2 * 2);\n"
            "    end\n"},
};

TEST(LocalReals, OfTheOuterVariableDoNotReachALocalInt) {
  for (const Hiding& local : kLocalIntsBesideAReal) {
    ExpectInEachPlace("real r = 2.5;\n", local,
                      "    $display(\"%g\", r * 2);\n"
                      "    r = 3; $display(\"%g\", r / 2);\n",
                      "4\n4\n5\n1.5\n");
  }
}

TEST(LocalReals, AndEnumerationsOfANestedBlockLeaveTheOuterBlocksInts) {
  constexpr std::string_view kBody =
      "    automatic int r = 5;\n"
      "    automatic int e = 1;\n"
      "    int taken;\n"
      "    begin\n"
      "      automatic real r = 1.5;\n"
      "      automatic color_t e = BLUE;\n"
      "      $display(\"%g %s\", r * 2, e.name());\n"
      "    end\n"
      "    taken = $cast(e, 7);\n"
      "    $display(\"%0d %0d %0d\", r / 2 * 2, taken, e);\n";
  for (const Place& body :
       {Place{.opening = "  initial begin\n", .closing = "  end\n"},
        Place{.opening = "  function automatic void run();\n",
              .closing = "  endfunction\n  initial run();\n"},
        Place{.opening = "  task automatic run();\n",
              .closing = "  endtask\n  initial run();\n"}}) {
    const std::string kDesign =
        std::format("module m;\n{}{}{}{}endmodule\n", kColors, body.opening,
                    kBody, body.closing);
    SCOPED_TRACE(kDesign);
    SimFixture f;
    EXPECT_EQ(RunCapture(kDesign, f), "3 BLUE\n4 1 7\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

}  // namespace
