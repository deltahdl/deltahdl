#include <gtest/gtest.h>

#include <format>
#include <span>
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

void ExpectInPlaces(std::span<const Place> places, std::string_view outer,
                    const Hiding& local, std::string_view after,
                    std::string_view expected) {
  for (const Place& place : places) {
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

void ExpectInEachPlace(std::string_view outer, const Hiding& local,
                       std::string_view after, std::string_view expected) {
  ExpectInPlaces(kPlaces, outer, local, after, expected);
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
     .run = "    show(.e(c[1]));\n"},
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

TEST(LocalInts, OfAFormalArePassedOnInPlaceOfTheOuterQueue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  int x[$] = '{1, 2};\n"
                 "  function automatic int twice(int a);\n"
                 "    return 2 * a;\n"
                 "  endfunction\n"
                 "  function automatic int of_formal(int x);\n"
                 "    return twice(x);\n"
                 "  endfunction\n"
                 "  initial $display(\"%0d %0d\", of_formal(21), x.size());\n"
                 "endmodule\n",
                 f),
      "42 2\n");
}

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

TEST(OuterReals, DoNotReachAVariableNamedThroughAnInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  int v = 5;\n"
                       "  real r = 1.5;\n"
                       "  byte b = 126;\n"
                       "endmodule\n"
                       "module t;\n"
                       "  real v = 0.5;\n"
                       "  int r = 7;\n"
                       "  int whole, wrapped;\n"
                       "  real part;\n"
                       "  leaf u();\n"
                       "  initial begin\n"
                       "    whole = (u.v /= 2);\n"
                       "    part = (u.r += 1);\n"
                       "    wrapped = (u.b += 4);\n"
                       "    $display(\"%0d %g %0d\", whole, part, wrapped);\n"
                       "    $display(\"%0d %g %0d\", u.v, u.r, u.b);\n"
                       "    $display(\"%g %0d\", v, r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 2.5 -126\n2 2.5 -126\n0.5 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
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

constexpr std::string_view kOuterHandle =
    "class C;\n"
    "  int n = 4;\n"
    "  int a [int];\n"
    "  function new();\n"
    "    a[7] = 8;\n"
    "  endfunction\n"
    "endclass\n"
    "C h = new;\n";

constexpr Hiding kLocalVectors[] = {
    {.declared = "function automatic void show(logic [3:0] h);\n"
                 "  $display(\"%b\", c ? h : g);\n"
                 "endfunction\n",
     .run = "    show(4'b0101);\n"},
    {.declared = "function static void show(logic [3:0] h);\n"
                 "  $display(\"%b\", c ? h : g);\n"
                 "endfunction\n",
     .run = "    show(4'b0101);\n"},
    {.declared = "task automatic show(logic [3:0] h);\n"
                 "  $display(\"%b\", c ? h : g);\n"
                 "endtask\n",
     .run = "    show(4'b0101);\n"},
    {.declared = "function automatic void show();\n"
                 "  logic [3:0] h = 4'b0101;\n"
                 "  $display(\"%b\", c ? h : g);\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "function static void show();\n"
                 "  static logic [3:0] h = 4'b0101;\n"
                 "  $display(\"%b\", c ? h : g);\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "task automatic show();\n"
                 "  logic [3:0] h = 4'b0101;\n"
                 "  $display(\"%b\", c ? h : g);\n"
                 "endtask\n",
     .run = "    show();\n"},
    {.declared = "",
     .run = "    begin\n"
            "      automatic logic [3:0] h = 4'b0101;\n"
            "      $display(\"%b\", c ? h : g);\n"
            "    end\n"},
    {.declared = "",
     .run = "    begin\n"
            "      static logic [3:0] h = 4'b0101;\n"
            "      $display(\"%b\", c ? h : g);\n"
            "    end\n"},
};

TEST(OuterClassTypes, DoNotReachALocalVector) {
  const std::string kOuter =
      std::format("{}logic c;\nlogic [3:0] g = 4'b0111;\n", kOuterHandle);
  for (const Hiding& local : kLocalVectors) {
    ExpectInEachPlace(kOuter, local, "    $display(\"%0d\", h.n);\n",
                      "01x1\n01x1\n4\n");
  }
}

constexpr Hiding kLocalStructures[] = {
    {.declared = "function automatic void show(s_t h);\n"
                 "  $write(\"%p \", h.a);\n"
                 "endfunction\n",
     .run = "show(s);\n"},
    {.declared = "function static void show(s_t h);\n"
                 "  $write(\"%p \", h.a);\n"
                 "endfunction\n",
     .run = "show(s);\n"},
    {.declared = "task automatic show();\n"
                 "  s_t h = s;\n"
                 "  $write(\"%p \", h.a);\n"
                 "endtask\n",
     .run = "show();\n"},
    {.declared = "",
     .run = "begin\n"
            "        automatic s_t h = s;\n"
            "        $write(\"%p \", h.a);\n"
            "      end\n"},
    {.declared = "class K;\n"
                 "  C h = new;\n"
                 "  function void show(s_t h);\n"
                 "    $write(\"%p \", h.a);\n"
                 "  endfunction\n"
                 "endclass\n"
                 "K k = new;\n",
     .run = "k.show(s);\n"},
};

TEST(OuterClassTypes, DoNotReachALocalStructureThatHoldsAHandlesNumber) {
  const std::string kOuter =
      std::format("{}typedef struct {{int a;}} s_t;\ns_t s;\n", kOuterHandle);
  for (const Hiding& local : kLocalStructures) {
    const std::string kRun = std::format(
        "    for (int i = 0; i < 8; i++) begin\n"
        "      s.a = i;\n"
        "      {}"
        "    end\n"
        "    $display;\n",
        local.run);
    ExpectInEachPlace(kOuter, {.declared = local.declared, .run = kRun},
                      "    $display(\"%p\", h.a);\n",
                      "0 1 2 3 4 5 6 7 \n0 1 2 3 4 5 6 7 \n'{7:8}\n");
  }
}

constexpr Hiding kLocalsOfAParameterizedClass[] = {
    {.declared = "function automatic void show();\n"
                 "  @ h = new;\n"
                 "  $display(\"%0d\", h.n());\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "function static void show();\n"
                 "  static @ h = new;\n"
                 "  $display(\"%0d\", h.n());\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "task automatic show();\n"
                 "  @ h;\n"
                 "  h = new;\n"
                 "  $display(\"%0d\", h.n());\n"
                 "endtask\n",
     .run = "    show();\n"},
    {.declared = "function automatic void show(@ h);\n"
                 "  h = new;\n"
                 "  $display(\"%0d\", h.n());\n"
                 "endfunction\n",
     .run = "    show(null);\n"},
    {.declared = "task static show(@ h);\n"
                 "  h = new;\n"
                 "  $display(\"%0d\", h.n());\n"
                 "endtask\n",
     .run = "    show(null);\n"},
    {.declared = "",
     .run = "    begin\n"
            "      automatic @ h = new;\n"
            "      $display(\"%0d\", h.n());\n"
            "    end\n"},
    {.declared = "",
     .run = "    begin\n"
            "      static @ h = new;\n"
            "      $display(\"%0d\", h.n());\n"
            "    end\n"},
};

constexpr Hiding kLocalArrayOfAParameterizedClass = {
    .declared = "",
    .run =
        "    begin\n"
        "      automatic @ h [2];\n"
        "      h[0] = new;\n"
        "      $display(\"%0d\", h[0].n());\n"
        "    end\n"};

std::string WithType(std::string_view text, std::string_view type) {
  std::string typed;
  for (char c : text) {
    if (c == '@') {
      typed += type;
    } else {
      typed += c;
    }
  }
  return typed;
}

void ExpectOwnParametersIn(std::span<const Place> places, const Hiding& local,
                           std::string_view type, std::string_view expected) {
  const std::string kDeclared = WithType(local.declared, type);
  const std::string kRun = WithType(local.run, type);
  ExpectInPlaces(places,
                 "class Y #(int N = 1);\n"
                 "  function int n();\n"
                 "    return N;\n"
                 "  endfunction\n"
                 "endclass\n"
                 "Y #(5) h;\n",
                 {.declared = kDeclared, .run = kRun},
                 "    h = new; $display(\"%0d\", h.n());\n", expected);
}

void ExpectOwnParameters(std::string_view type, std::string_view expected) {
  for (const Hiding& local : kLocalsOfAParameterizedClass) {
    ExpectOwnParametersIn(kPlaces, local, type, expected);
  }
  constexpr std::span<const Place> kOutsideTheModule =
      std::span<const Place>(kPlaces).subspan(1);
  ExpectOwnParametersIn(kOutsideTheModule, kLocalArrayOfAParameterizedClass,
                        type, expected);
}

TEST(LocalClassParameters, OfASpecializationLeaveTheOuterHandleItsOwn) {
  ExpectOwnParameters("Y #(3)", "3\n3\n5\n");
}

TEST(LocalClassParameters, OfTheDefaultSpecializationAreNotTheOuterHandles) {
  ExpectOwnParameters("Y", "1\n1\n5\n");
}

constexpr Hiding kFormalsHoldingABaseHandle[] = {
    {.declared = "function automatic void show(B h [$]);\n"
                 "  $display(\"%0d\", h[0].v);\n"
                 "endfunction\n",
     .run = "    q.push_back(e); show(q);\n"},
    {.declared = "function static void show(B h [$]);\n"
                 "  $display(\"%0d\", h[0].v);\n"
                 "endfunction\n",
     .run = "    q.push_back(e); show(q);\n"},
    {.declared = "function automatic void show(B h []);\n"
                 "  $display(\"%0d\", h[0].v);\n"
                 "endfunction\n",
     .run = "    d = new[1]; d[0] = e; show(d);\n"},
    {.declared = "task automatic show(B h [1]);\n"
                 "  $display(\"%0d\", h[0].v);\n"
                 "endtask\n",
     .run = "    s[0] = e; show(s);\n"},
    {.declared = "function automatic void show(B h [string]);\n"
                 "  $display(\"%0d\", h[\"k\"].v);\n"
                 "endfunction\n",
     .run = "    m[\"k\"] = e; show(m);\n"},
    {.declared = "function automatic void show(ref B h);\n"
                 "  $display(\"%0d\", h.v);\n"
                 "endfunction\n",
     .run = "    q.push_back(e); show(q[0]);\n"},
    {.declared = "function automatic void show(ref B h);\n"
                 "  $display(\"%0d\", h.v);\n"
                 "endfunction\n",
     .run = "    m[\"k\"] = e; show(m[\"k\"]);\n"},
};

TEST(LocalClassTypes, OfAFormalArrayOrElementHideTheOuterHandlesClass) {
  for (const Hiding& formal : kFormalsHoldingABaseHandle) {
    ExpectInEachPlace(
        "class B;\n  int v = 1;\nendclass\n"
        "class E extends B;\n  int v = 2;\nendclass\n"
        "class D;\n  int v = 7;\nendclass\n"
        "D h = new;\n"
        "E e = new;\n"
        "B q [$];\n"
        "B d [];\n"
        "B s [1];\n"
        "B m [string];\n",
        formal, "    $display(\"%0d\", h.v);\n", "1\n1\n7\n");
  }
}

TEST(LocalClassTypes, OfAFormalOfAPackagesClassHideTheOuterHandlesClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  class B; int v = 1; endclass\n"
                       "endpackage\n"
                       "module m;\n"
                       "  class E extends pk::B; int v = 2; endclass\n"
                       "  class D; int v = 7; endclass\n"
                       "  D h = new;\n"
                       "  E e = new;\n"
                       "  function automatic void show(pk::B h);\n"
                       "    $display(\"%0d\", h.v);\n"
                       "  endfunction\n"
                       "  function static void kept(pk::B h);\n"
                       "    $display(\"%0d\", h.v);\n"
                       "  endfunction\n"
                       "  task automatic tell(pk::B h);\n"
                       "    $display(\"%0d\", h.v);\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    show(e); kept(e); kept(e); tell(e);\n"
                       "    $display(\"%0d\", h.v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n1\n1\n1\n7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(LocalClassTypes, OfAFormalTypedByATypeParameterAreItsActuals) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  class B; int v = 1; endclass\n"
                       "  class E extends B; int v = 2; endclass\n"
                       "  class P #(type T = B);\n"
                       "    function void show(T h);\n"
                       "      $display(\"%0d\", h.v);\n"
                       "    endfunction\n"
                       "    static function void tell(T h);\n"
                       "      $display(\"%0d\", h.v);\n"
                       "    endfunction\n"
                       "    task say(T h);\n"
                       "      $display(\"%0d\", h.v);\n"
                       "    endtask\n"
                       "  endclass\n"
                       "  E e = new;\n"
                       "  P #(B) p = new;\n"
                       "  P d = new;\n"
                       "  P #(E) o = new;\n"
                       "  initial begin\n"
                       "    p.show(e); p.say(e); P#(B)::tell(e);\n"
                       "    d.show(e);\n"
                       "    o.show(e); o.say(e); P#(E)::tell(e);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n1\n1\n1\n2\n2\n2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr Hiding kLocalWeakReferences[] = {
    {.declared = "function automatic void show();\n"
                 "  weak_reference #(C) w = new(o);\n"
                 "  $display(\"%0d\", w.get() == o);\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "function automatic void show();\n"
                 "  weak_reference #(C) w;\n"
                 "  w = new(o);\n"
                 "  $display(\"%0d\", w.get() == o);\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "function automatic void show();\n"
                 "  weak_reference #(C) other = new(o);\n"
                 "  weak_reference #(C) w = other;\n"
                 "  $display(\"%0d\", w.get() == o);\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "function static void show();\n"
                 "  static weak_reference #(C) w = new(o);\n"
                 "  $display(\"%0d\", w.get() == o);\n"
                 "endfunction\n",
     .run = "    show();\n"},
    {.declared = "function automatic void show(weak_reference #(C) w);\n"
                 "  $display(\"%0d\", w.get() == o);\n"
                 "endfunction\n",
     .run = "    begin\n"
            "      automatic weak_reference #(C) other = new(o);\n"
            "      show(other);\n"
            "    end\n"},
    {.declared = "task static show(weak_reference #(C) w);\n"
                 "  $display(\"%0d\", w.get() == o);\n"
                 "endtask\n",
     .run = "    begin\n"
            "      automatic weak_reference #(C) other = new(o);\n"
            "      show(other);\n"
            "    end\n"},
};

TEST(LocalClassTypes, OfAWeakReferenceHideAnOuterInt) {
  for (const Hiding& local : kLocalWeakReferences) {
    ExpectInEachPlace("class C;\nendclass\nC o = new;\nint w = 9;\n", local,
                      "    $display(\"%0d\", w);\n", "1\n1\n9\n");
  }
}

TEST(OwnParameterArrays, OfFixedSizeHideTheModulesInTheMethodsOfTheClass) {
  SimFixture f;
  auto out = RunCapture(
      "class C #(parameter logic [1:0][3:0] HA [2] = '{8'h1A, 8'h2B},\n"
      "          parameter logic [1:0][3:0] HE [2][2] = '{'{8'h3C, 8'h4D}, "
      "'{8'h5E, 8'h6F}},\n"
      "          parameter logic [1:0][3:0] HB [2] = HA);\n"
      "  parameter logic [1:0][3:0] A [2] = '{8'h6C, 8'h9A};\n"
      "  parameter logic [1:0][3:0] E [2][2] = '{'{8'h12, 8'h34}, '{8'h96, "
      "8'h78}};\n"
      "  parameter logic [1:0][3:0] B [2] = A;\n"
      "  static function void of_class();\n"
      "    $display(\"%h %h %h %h\", HA[1], HE[1][0][1], HE[0][1], HB[1]);\n"
      "    $display(\"%h %h %h %h\", A[1], E[1][0][1], E[0][1], B[1]);\n"
      "  endfunction\n"
      "  function void of_object();\n"
      "    $display(\"%h %h %h %h\", HA[1], HE[1][0][1], HE[0][1], HB[1]);\n"
      "    $display(\"%h %h %h %h\", A[1], E[1][0][1], E[0][1], B[1]);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  parameter logic [1:0][3:0] HA [2] = '{8'hA1, 8'hB2};\n"
      "  parameter logic [1:0][3:0] HE [2][2] = '{'{8'hC3, 8'hD4}, '{8'hE5, "
      "8'hF6}};\n"
      "  parameter logic [1:0][3:0] HB [2] = '{8'hA6, 8'hB7};\n"
      "  parameter logic [1:0][3:0] A [2] = '{8'hC6, 8'hA9};\n"
      "  parameter logic [1:0][3:0] E [2][2] = '{'{8'h21, 8'h43}, '{8'h65, "
      "8'h87}};\n"
      "  parameter logic [1:0][3:0] B [2] = '{8'h11, 8'hC8};\n"
      "  C#() c;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    C#()::of_class();\n"
      "    c.of_object();\n"
      "    $display(\"%h %h %h %h\", HA[1], HE[1][0][1], HE[0][1], HB[1]);\n"
      "    $display(\"%h %h %h %h\", A[1], E[1][0][1], E[0][1], B[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2b 5 4d 2b\n"
            "9a 9 34 9a\n"
            "2b 5 4d 2b\n"
            "9a 9 34 9a\n"
            "b2 e d4 b7\n"
            "a9 6 43 c8\n");
}

TEST(OwnParameterArrays,
     OfAnAssociativeArrayHideTheModulesInMethodsAndInADerivedClass) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  localparam int H [string] = '{\"a\": 10, \"b\": 20, \"c\": 30};\n"
      "  localparam int A [string] = '{\"a\": 40, \"b\": 50};\n"
      "  class C #(parameter int H [string] = '{\"a\": 1, \"b\": 2});\n"
      "    localparam int A [string] = '{\"b\": 4};\n"
      "    static function void of_class();\n"
      "      $display(\"%0d %0d %0d %0d\", H[\"b\"], A[\"b\"], H.num(), "
      "A.num());\n"
      "    endfunction\n"
      "    function void of_object();\n"
      "      $display(\"%0d %0d %0d %0d\", H[\"b\"], A[\"b\"], H.num(), "
      "A.num());\n"
      "    endfunction\n"
      "  endclass\n"
      "  class D extends C#();\n"
      "    static function void of_derived();\n"
      "      $display(\"%0d %0d %0d %0d\", H[\"b\"], A[\"b\"], H.num(), "
      "A.num());\n"
      "    endfunction\n"
      "  endclass\n"
      "  C#() c;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    C#()::of_class();\n"
      "    c.of_object();\n"
      "    D::of_derived();\n"
      "    $display(\"%0d %0d %0d %0d\", H[\"b\"], A[\"b\"], H.num(), "
      "A.num());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2 4 2 1\n"
            "2 4 2 1\n"
            "2 4 2 1\n"
            "20 50 3 2\n");
}

TEST(OwnParameterArrays, OfAClassInAPackageHideThePackages) {
  SimFixture f;
  auto out = RunCapture(
      "package p;\n"
      "  parameter int H [2] = '{50, 60};\n"
      "  parameter int A [2] = '{10, 20};\n"
      "  parameter int B [2] = '{70, 80};\n"
      "  parameter int F [2][2] = '{'{1, 2}, '{3, 4}};\n"
      "  parameter int M [string] = '{\"a\": 30, \"b\": 40};\n"
      "  class C #(parameter int H [2] = '{5, 6});\n"
      "    parameter int A [2] = '{1, 2};\n"
      "    parameter int B [2] = A;\n"
      "    parameter int F [2][2] = '{'{11, 12}, '{13, 14}};\n"
      "    parameter int M [string] = '{\"a\": 3};\n"
      "    static function void of_class();\n"
      "      $display(\"%0d %0d %0d %0d %0d %0d %0d\", H[1], A[1], B[1], "
      "F[1][0], F[0][1], M[\"a\"], M.num());\n"
      "    endfunction\n"
      "    function void of_object();\n"
      "      $display(\"%0d %0d %0d %0d %0d %0d %0d\", H[1], A[1], B[1], "
      "F[1][0], F[0][1], M[\"a\"], M.num());\n"
      "    endfunction\n"
      "  endclass\n"
      "endpackage\n"
      "module t;\n"
      "  import p::*;\n"
      "  C#() c;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    C#()::of_class();\n"
      "    c.of_object();\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", H[1], A[1], B[1], "
      "F[1][0], F[0][1], M[\"a\"], M.num());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "6 2 2 13 12 3 1\n"
            "6 2 2 13 12 3 1\n"
            "60 20 80 3 2 30 2\n");
}

TEST(OwnParameterArrays, LeaveTheNamesInAnActualToTheModuleThatWritesIt) {
  SimFixture f;
  auto out = RunCapture(
      "class C #(parameter int A [2] = '{1, 2}, parameter int M [string] = "
      "'{\"a\": 3});\n"
      "  parameter int B [2] = A;\n"
      "  static function void show();\n"
      "    $display(\"%0d %0d %0d %0d %0d\", A[0], A[1], B[1], M[\"a\"], "
      "M.num());\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  localparam int A [2] = '{10, 20};\n"
      "  localparam int B [2] = '{70, 80};\n"
      "  localparam int M [string] = '{\"a\": 30, \"b\": 40};\n"
      "  initial begin\n"
      "    C#()::show();\n"
      "    C#(.A(A), .M(M))::show();\n"
      "    C#(.A('{A[1], A[0]}))::show();\n"
      "    C#(.A(B))::show();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "1 2 2 3 1\n"
            "10 20 20 30 2\n"
            "20 10 10 3 1\n"
            "70 80 80 3 1\n");
}

TEST(OwnParameterArrays,
     DISABLED_LeaveTheNamesInAPatternToTheModuleThatWritesIt) {
  SimFixture f;
  auto out = RunCapture(
      "class C #(parameter int M [string] = '{\"a\": 3});\n"
      "  localparam int E = M[\"a\"];\n"
      "  static function void show();\n"
      "    $display(\"%0d %0d %0d\", M[\"a\"], M.num(), E);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  localparam int M [string] = '{\"a\": 30, \"b\": 40};\n"
      "  initial begin\n"
      "    C#()::show();\n"
      "    C#(.M('{\"a\": M[\"b\"]}))::show();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "3 1 3\n"
            "40 1 40\n");
}

TEST(OwnParameterArrays, OfOneValueHideTheModulesArrays) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  localparam int H [4] = '{10, 20, 120, 40};\n"
      "  localparam int P [4] = '{1, 2, 3, 4};\n"
      "  localparam int Q [string] = '{\"a\": 30};\n"
      "  class C #(parameter logic [7:0] H = 8'h5C);\n"
      "    localparam logic [7:0] P = 8'h36;\n"
      "    localparam logic [1:0][3:0] Q = 8'h2F;\n"
      "    static function void show();\n"
      "      $display(\"%h %b %h\", H[3:0], P[2], P[7:4]);\n"
      "      $display(\"%h %b %h\", H[7:4], P[0], Q[1]);\n"
      "    endfunction\n"
      "  endclass\n"
      "  initial begin\n"
      "    C#()::show();\n"
      "    $display(\"%0d %0d %0d\", H[2], P[2], Q[\"a\"]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "c 1 3\n"
            "5 0 2\n"
            "120 3 30\n");
}

}  // namespace
