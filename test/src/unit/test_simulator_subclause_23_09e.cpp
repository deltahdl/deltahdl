#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kHidden[] = {
    "typedef string T;\n",
    "typedef real T;\n",
    "typedef shortreal T;\n",
    "typedef logic [7:0] T;\n",
    "typedef int T;\n",
    "typedef enum { RED, BLUE } T;\n",
    "typedef struct { int i; byte j; } T;\n",
    "typedef struct packed { byte i; byte j; } T;\n",
    "typedef event T;\n",
    "typedef int T [2];\n",
    "typedef int T [$];\n",
};

constexpr std::string_view kClassT = R"(class T;
  int x;
  function new(int n);
    x = n;
  endfunction
endclass
)";

constexpr std::string_view kClassK = R"(class K;
  int x;
  function new(int n);
    x = n;
  endfunction
endclass
)";

constexpr std::string_view kVariables = R"(T one;
T many [$];
T sized [];
T pair [2];
T by_number [int];
T lists [int][$];
int count [T];
mailbox #(T) box;
struct { byte n; T h; } record;
)";

constexpr std::string_view kFunctions = R"(function automatic T same(T p);
  return p;
endfunction
function automatic int sum(T p [$]);
  return p[0].x + p[1].x;
endfunction
)";

constexpr std::string_view kStored = R"(automatic T a = new(11);
automatic T b = new(22);
automatic T c;
one = a;
$display("%0d", one.x);
many = {a, b};
$display("%0d %0d %0d", many.size(), many[0].x, many[1].x);
sized = new [2];
sized[0] = a;
sized[1] = b;
$display("%0d %0d", sized[0].x, sized[1].x);
pair[0] = a;
pair[1] = b;
$display("%0d %0d", pair[0].x, pair[1].x);
by_number[3] = a;
by_number[9] = b;
$display("%0d %0d", by_number[3].x, by_number[9].x);
lists[2].push_back(a);
lists[2].push_back(b);
$display("%0d %0d", lists[2][0].x, lists[2][1].x);
count[a] = 5;
count[b] = 6;
$display("%0d %0d %0d", count.num(), count[a], count[b]);
box = new;
void'(box.try_put(b));
void'(box.try_get(c));
$display("%0d", c.x);
record.n = 1;
record.h = b;
$display("%0d", record.h.x);
)";

constexpr std::string_view kPassed = R"(c = same(b);
$display("%0d", c.x);
$display("%0d", sum({a, b}));
)";

constexpr std::string_view kStoredOutput =
    "11\n2 11 22\n11 22\n11 22\n11 22\n11 22\n2 5 6\n22\n22\n";
constexpr std::string_view kPassedOutput = "22\n33\n";

void ExpectUnderEachHiddenType(std::string_view design,
                               const std::string& output) {
  for (const std::string_view kType : kHidden) {
    const std::string kSource = std::format("{}{}", kType, design);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), output);
    EXPECT_FALSE(f.has_errors);
  }
}

void ExpectOutput(const std::string& source, const std::string& output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

std::string ClassWithRun(std::string_view named) {
  return std::format(
      "class Outer;\n{}{}{}function void run();\n{}{}endfunction\nendclass\n",
      named, kVariables, kFunctions, kStored, kPassed);
}

TEST(NearestClassHandleSim, AHandleIsKeptWhereItsClassHidesAnOuterType) {
  const std::string kPlaces[] = {
      std::format("module top;\n{}{}{}initial begin\n{}{}end\nendmodule\n",
                  kClassT, kVariables, kFunctions, kStored, kPassed),
      std::format(
          "module top;\nif (1) begin : g\n{}{}{}initial begin\n{}{}end\n"
          "end\nendmodule\n",
          kClassT, kVariables, kFunctions, kStored, kPassed),
      std::format("package p;\n{}endpackage\nmodule top;\nimport p::T;\n{}{}"
                  "initial begin\n{}{}end\nendmodule\n",
                  kClassT, kVariables, kFunctions, kStored, kPassed),
      std::format("{}module top;\ntypedef K T;\n{}{}initial begin\n{}{}end\n"
                  "endmodule\n",
                  kClassK, kVariables, kFunctions, kStored, kPassed),
      std::format(
          "{}module top;\nOuter o = new;\ninitial o.run();\nendmodule\n",
          ClassWithRun(kClassT)),
      std::format("{}{}module top;\nOuter o = new;\ninitial o.run();\n"
                  "endmodule\n",
                  kClassK, ClassWithRun("typedef K T;\n")),
      std::format("package p;\n{}endpackage\nmodule top;\np::Outer o = new;\n"
                  "initial o.run();\nendmodule\n",
                  ClassWithRun(kClassT)),
      std::format(
          "module top;\n{}Outer o = new;\ninitial o.run();\nendmodule\n",
          ClassWithRun(kClassT)),
  };
  for (const std::string& place : kPlaces)
    ExpectUnderEachHiddenType(
        place, std::format("{}{}", kStoredOutput, kPassedOutput));
}

TEST(NearestClassHandleSim, AHandleIsKeptInAVariableOfABlockOrAMethod) {
  ExpectUnderEachHiddenType(
      std::format("module top;\n{}initial begin\n{}{}end\nendmodule\n", kClassT,
                  kVariables, kStored),
      std::string(kStoredOutput));
  ExpectUnderEachHiddenType(
      std::format("class Outer;\n{}function void run();\n{}{}endfunction\n"
                  "endclass\nmodule top;\nOuter o = new;\ninitial o.run();\n"
                  "endmodule\n",
                  kClassT, kVariables, kStored),
      std::string(kStoredOutput));
}

TEST(NearestClassHandleSim,
     AHandleOfAHiddenClassIsKeptInAMemberNamedFromOutside) {
  ExpectUnderEachHiddenType(R"(class Outer;
  class T;
    int x;
    function new(int n);
      x = n;
    endfunction
  endclass
  T one;
  T many [$];
  T sized [];
  T pair [2];
  T by_number [int];
  T lists [int][$];
  int count [T];
  mailbox #(T) box;
  function automatic T same(T p);
    return p;
  endfunction
  function automatic int sum(T p [$]);
    return p[0].x + p[1].x;
  endfunction
endclass
module top;
  Outer o = new;
  initial begin
    automatic Outer::T a = new(11);
    automatic Outer::T b = new(22);
    automatic Outer::T c;
    o.one = a;
    $display("%0d", o.one.x);
    o.many = {a, b};
    $display("%0d %0d %0d", o.many.size(), o.many[0].x, o.many[1].x);
    o.sized = new [2];
    o.sized[0] = a;
    o.sized[1] = b;
    $display("%0d %0d", o.sized[0].x, o.sized[1].x);
    o.pair[0] = a;
    o.pair[1] = b;
    $display("%0d %0d", o.pair[0].x, o.pair[1].x);
    o.by_number[3] = a;
    o.by_number[9] = b;
    $display("%0d %0d", o.by_number[3].x, o.by_number[9].x);
    o.lists[2].push_back(a);
    o.lists[2].push_back(b);
    $display("%0d %0d", o.lists[2][0].x, o.lists[2][1].x);
    o.count[a] = 5;
    o.count[b] = 6;
    $display("%0d %0d %0d", o.count.num(), o.count[a], o.count[b]);
    o.box = new;
    void'(o.box.try_put(b));
    void'(o.box.try_get(c));
    $display("%0d", c.x);
    c = o.same(b);
    $display("%0d", c.x);
    $display("%0d", o.sum({a, b}));
  end
endmodule
)",
                            "11\n2 11 22\n11 22\n11 22\n11 22\n11 22\n2 5 6\n"
                            "22\n22\n33\n");
  ExpectUnderEachHiddenType(R"(class Outer;
  class T;
    int x;
    function new(int n);
      x = n;
    endfunction
  endclass
  static T one;
  static T many [$];
  static T by_number [int];
  static T lists [int][$];
  static int count [T];
  static mailbox #(T) box;
  static function T same(T p);
    return p;
  endfunction
  static function int sum(T p [$]);
    return p[0].x + p[1].x;
  endfunction
endclass
module top;
  initial begin
    automatic Outer::T a = new(11);
    automatic Outer::T b = new(22);
    automatic Outer::T c;
    Outer::one = a;
    $display("%0d", Outer::one.x);
    Outer::many = {a, b};
    $display("%0d %0d %0d", Outer::many.size(), Outer::many[0].x, Outer::many[1].x);
    Outer::by_number[3] = a;
    Outer::by_number[9] = b;
    $display("%0d %0d", Outer::by_number[3].x, Outer::by_number[9].x);
    Outer::lists[2].push_back(a);
    Outer::lists[2].push_back(b);
    $display("%0d %0d", Outer::lists[2][0].x, Outer::lists[2][1].x);
    Outer::count[a] = 5;
    Outer::count[b] = 6;
    $display("%0d %0d %0d", Outer::count.num(), Outer::count[a], Outer::count[b]);
    Outer::box = new;
    void'(Outer::box.try_put(b));
    void'(Outer::box.try_get(c));
    $display("%0d", c.x);
    c = Outer::same(b);
    $display("%0d", c.x);
    $display("%0d", Outer::sum({a, b}));
  end
endmodule
)",
                            "11\n2 11 22\n11 22\n11 22\n2 5 6\n22\n22\n33\n");
}

TEST(NearestClassHandleSim, AQueueFormalOfAMethodHoldsTheHandlesOfItsOwnClass) {
  ExpectOutput(R"(class K;
  int x;
  function new(int n);
    x = n;
  endfunction
endclass
class Nested;
  class T;
    int x;
    function new(int n);
      x = n;
    endfunction
  endclass
  function automatic int sum(T p [$]);
    return p[0].x + p[1].x;
  endfunction
endclass
class Renamed;
  typedef K T;
  function automatic int sum(T p [$]);
    return p[0].x + p[1].x;
  endfunction
endclass
module top;
  Nested n = new;
  Renamed r = new;
  initial begin
    automatic Nested::T a = new(11);
    automatic Nested::T b = new(22);
    automatic Nested::T held [$] = {b, b};
    automatic K c = new(11);
    automatic K d = new(22);
    $display("%0d", n.sum({a, b}));
    $display("%0d", r.sum({c, d}));
    $display("%0d %0d", held.size(), held[1].x);
    held[0] = a;
    $display("%0d", n.sum(held));
  end
endmodule
)",
               "33\n33\n2 22\n33\n");
}

TEST(NearestClassHandleSim, AStaticArrayOfASpecializationHoldsHandles) {
  ExpectOutput(R"(class K;
  int x;
  function new(int n);
    x = n;
  endfunction
endclass
class Outer #(type T = int, int N = 1);
  static T many [$];
  static int count [T];
endclass
module top;
  initial begin
    automatic K a = new(11);
    automatic K b = new(22);
    automatic int at [$];
    Outer#(K)::many = {a, b};
    at = Outer#(K)::many.find_index with (item.x == 22);
    $display("%0d %0d %0d", Outer#(K)::many.size(), at.size(), at[0]);
    Outer#(K)::count[a] = 5;
    Outer#(K)::count[b] = 6;
    $display("%0d %0d %0d", Outer#(K)::count.num(), Outer#(K)::count[a],
             Outer#(K)::count[b]);
    $display("%0d %0d", Outer#(K, 2)::many.size(), Outer#(K, 2)::count.num());
  end
endmodule
)",
               "2 1 1\n2 5 6\n0 0\n");
}

TEST(NearestClassHandleSim, AStaticArrayOfASpecializationHasItsOwnFirstValue) {
  ExpectOutput(R"(class Outer #(int N = 1);
  static int first [$] = {N, 7};
endclass
module top;
  initial begin
    $display("%0d %0d %0d", Outer#(3)::first.size(), Outer#(3)::first[0],
             Outer#(3)::first[1]);
    $display("%0d %0d %0d", Outer#(4)::first.size(), Outer#(4)::first[0],
             Outer#(4)::first[1]);
    Outer#(3)::first.push_back(9);
    $display("%0d %0d %0d %0d", Outer#(3)::first.size(), Outer#(3)::first[0],
             Outer#(3)::first[1], Outer#(3)::first[2]);
    $display("%0d %0d %0d", Outer#(4)::first.size(), Outer#(4)::first[0],
             Outer#(4)::first[1]);
  end
endmodule
)",
               "2 3 7\n2 4 7\n3 3 7 9\n2 4 7\n");
}

void ExpectOutputOfEveryTop(const std::string& source,
                            const std::string& output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(LikeNamedTypesSim, AModulesClassHidesTheUnitsUnderItsBareName) {
  ExpectOutput(R"(class C; int z = 7;
  function int f(); return z + 1; endfunction endclass
module top; class C; int z = 9; endclass
  typedef struct {C c; int a;} t; t v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
)",
               "9\n");
}

TEST(LikeNamedTypesSim, TheUnitsClassIsOneClassBareAndScoped) {
  ExpectOutput(R"(class C; int x = 7; endclass
module top; typedef $unit::C t; t v; C w;
  initial begin w = new; v = w; $display("%0d", v.x); v = new; v.x = 9; w = v;
    $display("%0d", w.x); end
endmodule
)",
               "7\n9\n");
}

TEST(LikeNamedTypesSim, APackagesClassStandsBesideAnotherOfItsName) {
  ExpectOutput(R"(package pk; class C; int z = 7; static int s = 70;
    function int f(); return 71; endfunction
    static function int g(); return 72; endfunction endclass
endpackage
module top; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction
    static function int g(); return 92; endfunction endclass
  pk::C d;
  initial begin d = new; $display("%0d %0d %0d", d.z, d.f(), $bits(d.z)); end
endmodule
)",
               "7 71 32\n");
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction endclass
package pk; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction endclass
endpackage
module top; C d; pk::C e;
  initial begin d = new; $display("%0d %0d", d.z, d.f()); e = new;
    $display("%0d %0d", e.z, e.f()); end
endmodule
)",
               "7 71\n9 91\n");
}

TEST(LikeNamedTypesSim, AScopedTypeStandsBesideAModulesTypedefOfItsName) {
  ExpectOutput(R"(package pk; typedef logic [6:0] u;
endpackage
module top; typedef logic [1:0] u; typedef pk::u t; t v;
  initial begin v = '1;
    $display("%0d %0d %0d %0d", v, $bits(t), $bits(v), $bits(pk::u)); end
endmodule
)",
               "127 7 7 7\n");
  ExpectOutput(R"(class C; int x = 7; endclass
module top; typedef $unit::C t; typedef logic C; t v; C w;
  initial begin w = 1; v = new; $display("%0d %0d", v.x, w); end
endmodule
)",
               "7 1\n");
}

TEST(LikeNamedTypesSim, DISABLED_TheUnitsClassIsReachedPastTheModules) {
  ExpectOutput(R"(class C; int z = 7;
  function int f(); return z + 1; endfunction endclass
module top; class C; int z = 9; endclass
  typedef struct {$unit::C c; int a;} t; t v; $unit::C d; C e;
  initial begin d = new; e = new; $display("%0d %0d", d.z, e.z); v.c = new;
    $display("%0d", v.c.z); end
endmodule
)",
               "7 9\n7\n");
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction
  static function int g(); return 72; endfunction endclass
module top; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction
    static function int g(); return 92; endfunction endclass
  $unit::C d;
  initial begin d = new; $display("%0d %0d %0d", d.z, d.f(), $bits(d.z)); end
endmodule
)",
               "7 71 32\n");
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction
  static function int g(); return 72; endfunction endclass
module top; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction
    static function int g(); return 92; endfunction endclass
  initial begin automatic $unit::C d = new; $display("%0d %0d", d.z, d.f()); end
endmodule
)",
               "7 71\n");
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction
  static function int g(); return 72; endfunction endclass
module top; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction
    static function int g(); return 92; endfunction endclass
  typedef $unit::C t; t d;
  initial begin d = new; $display("%0d %0d %0d", d.z, d.f(), $bits(d.z)); end
endmodule
)",
               "7 71 32\n");
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction
  static function int g(); return 72; endfunction endclass
module top; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction
    static function int g(); return 92; endfunction endclass
  initial $display("%0d %0d %0d %0d", $unit::C::s, $unit::C::g(), C::s, C::g());
endmodule
)",
               "70 72 90 92\n");
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction
  static function int g(); return 72; endfunction endclass
module top; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction
    static function int g(); return 92; endfunction endclass
  class H; $unit::C d = new; endclass
  H h = new;
  initial $display("%0d %0d", h.d.z, h.d.f());
endmodule
)",
               "7 71\n");
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction
  static function int g(); return 72; endfunction endclass
module top; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction
    static function int g(); return 92; endfunction endclass
  function int f($unit::C d); return d.z; endfunction C e; $unit::C d;
  initial begin d = new; $display("%0d", f(d)); end
endmodule
)",
               "7\n");
}

TEST(LikeNamedTypesSim, DISABLED_AnotherModulesClassIsNotTheOneNamed) {
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction
  static function int g(); return 72; endfunction endclass
module a; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction
    static function int g(); return 92; endfunction endclass
  C e;
  initial e = new;
endmodule
module top; a x(); C d;
  initial begin d = new; $display("%0d %0d %0d", d.z, d.f(), $bits(d.z)); end
endmodule
)",
               "7 71 32\n");
  ExpectOutput(R"(module a; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction endclass
  C e;
  initial begin e = new; $display("%0d %0d", e.z, e.f()); end
endmodule
module top; a x(); class C; int z = 7; static int s = 70;
    function int f(); return 71; endfunction endclass
  C d;
  initial begin #1 d = new; $display("%0d %0d", d.z, d.f()); end
endmodule
)",
               "9 91\n7 71\n");
  ExpectOutputOfEveryTop(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction endclass
module a; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction endclass
  C e;
endmodule
module top; C d;
  initial begin d = new; $display("%0d %0d", d.z, d.f()); end
endmodule
)",
                         "7 71\n");
  ExpectOutputOfEveryTop(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction endclass
module top; b x(); C d;
  initial begin d = new; $display("%0d %0d", d.z, d.f()); end
endmodule
module b; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction endclass
  C e;
  initial begin #1 e = new; $display("%0d %0d", e.z, e.f()); end
endmodule
)",
                         "7 71\n9 91\n");
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction endclass
module a; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction endclass
  C e;
endmodule
module top; a x();
  initial $display("%0d", C::s);
endmodule
)",
               "70\n");
  ExpectOutput(R"(package pk; class C; int z = 7; static int s = 70;
    function int f(); return 71; endfunction endclass
endpackage
module a; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction endclass
  C e;
endmodule
module top; import pk::*; a x(); C d;
  initial begin d = new; $display("%0d %0d", d.z, d.f()); end
endmodule
)",
               "7 71\n");
  ExpectOutput(R"(module a; class C; int x = 7; endclass
  C v;
  initial begin v = new; $display("%0d", v.x); end
endmodule
module b; class C; int y = 3; endclass
  C v;
  initial begin #1 v = new; $display("%0d", v.y); end
endmodule
module top; a a1(); b b1();
endmodule
)",
               "7\n3\n");
}

TEST(LikeNamedTypesSim, DISABLED_ABaseNamedThroughTheUnitIsNotTheModulesClass) {
  ExpectOutput(R"(class C; int z = 7; static int s = 70;
  function int f(); return 71; endfunction
  static function int g(); return 72; endfunction endclass
module top; class C; int z = 9; static int s = 90;
    function int f(); return 91; endfunction
    static function int g(); return 92; endfunction endclass
  class D extends $unit::C; endclass
  D d = new;
  initial $display("%0d %0d", d.z, d.f());
endmodule
)",
               "7 71\n");
}

TEST(LikeNamedTypesSim,
     DISABLED_APackagesClassStandsBesideAModulesTypedefOfItsName) {
  ExpectOutput(R"(package pk; class C; int x = 7; endclass
endpackage
module top; typedef pk::C t; typedef logic C; t v; C w;
  initial begin w = 1; v = new; $display("%0d %0d", v.x, w); end
endmodule
)",
               "7 1\n");
}

TEST(LikeNamedTypesSim, DISABLED_BitsOfTheUnitsTypeAreNotThoseOfTheModules) {
  ExpectOutput(R"(typedef logic [6:0] u;
module top; typedef logic [1:0] u; typedef $unit::u t; t v;
  initial begin v = '1;
    $display("%0d %0d %0d %0d", v, $bits(t), $bits(v), $bits($unit::u)); end
endmodule
)",
               "127 7 7 7\n");
}

TEST(LikeNamedTypesSim, AModulesTypeParameterComesBeforeATypedefOutside) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; } T;
typedef struct packed { logic a; } P;
typedef struct packed { logic b; } U;
module low #(parameter type T = U, parameter type P = U);
  struct packed { T f; } s;
  struct packed { P f; } r;
  initial begin
    s.f.b = 1;
    r.f.b = 0;
  end
endmodule
module t;
  low m();
  initial #1 $display("%b %b %b %b", m.s.f.b, m.r.f.b, m.s.f, m.r.f);
endmodule
)",
                       f),
            "1 0 1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
