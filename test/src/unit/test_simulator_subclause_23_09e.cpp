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
  for (const std::string_view hidden : kHidden) {
    const std::string kSource = std::format("{}{}", hidden, design);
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

}  // namespace
