#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

constexpr std::string_view kOutside =
    "package pk;\n"
    "  typedef logic [11:0] t;\n"
    "  logic [8:0] w9;\n"
    "  class K; int m = 5; endclass\n"
    "endpackage\n"
    "package q;\n"
    "  class C2 #(int W = 1, type T = int); typedef T u; endclass\n"
    "endpackage\n"
    "class C #(int W = 1, type T = int); typedef T u; endclass\n";

constexpr std::string_view kInside =
    "class C3 #(int W = 1, type T = int); typedef T u; endclass\n"
    "logic [6:0] n;\n"
    "localparam logic [2:0] L = 1;\n"
    "pk::K k;\n";

constexpr std::string_view kScopes[][2] = {
    {"module top;\n", "endmodule\n"},
    {"interface itf;\n", "endinterface\nmodule top; itf i(); endmodule\n"},
    {"program p;\n", "endprogram\nmodule top; p i(); endmodule\n"},
};

void ExpectEachScopePrints(std::string_view body, std::string_view printed) {
  for (const auto& [kOpen, kClose] : kScopes) {
    std::string text(kOutside);
    text.append(kOpen).append(kInside).append(body).append(kClose);
    SCOPED_TRACE(text);
    SimFixture f;
    EXPECT_EQ(RunCapture(text, f), printed);
  }
}

TEST(TypeOperatorOfSpecializationTypedefSim, TakesTheArgumentsType) {
  ExpectEachScopePrints(
      "var type(C#(1, type(n))::u) b;\n"
      "var type(q::C2#(1, type(n))::u) c;\n"
      "var type(C3#(1, type(n))::u) d;\n"
      "initial $display(\"%0d %0d %0d\", $bits(b), $bits(c), $bits(d));\n",
      "7 7 7\n");
}

TEST(TypeOperatorOfSpecializationTypedefSim,
     StandsInAFormalALocalAndAProperty) {
  ExpectEachScopePrints(
      "function int f(var type(C#(1, type(n))::u) x);\n"
      "  return $bits(x);\n"
      "endfunction\n"
      "task t(output int w, input var type(C3#(1, type(n))::u) y);\n"
      "  w = $bits(y);\n"
      "endtask\n"
      "class D; var type(C3#(1, type(n))::u) p; endclass\n"
      "initial begin\n"
      "  var type(C#(1, type(n))::u) l;\n"
      "  automatic D o = new;\n"
      "  int w;\n"
      "  t(w, 0);\n"
      "  $display(\"%0d %0d %0d %0d\", f(0), w, $bits(l), $bits(o.p));\n"
      "end\n",
      "7 7 7 7\n");
}

TEST(TypeOperatorOfSpecializationTypedefSim, TakesEachOperand) {
  ExpectEachScopePrints(
      "var type(C#(1, type(n + 10'd0))::u) e1;\n"
      "var type(C#(.T(type(L)))::u) e2;\n"
      "var type(C#(1, type(pk::w9))::u) e3;\n"
      "var type(C#(.W(2), .T(type(pk::t)))::u) e4;\n"
      "var type(C#(1, type(logic [5:0]))::u) e5;\n"
      "var type(C#(1, type(k))::u) e6;\n"
      "initial begin\n"
      "  e6 = new;\n"
      "  $display(\"%0d %0d %0d %0d %0d %0d\",\n"
      "           $bits(e1), $bits(e2), $bits(e3), $bits(e4), $bits(e5),\n"
      "           e6.m);\n"
      "end\n",
      "10 3 9 12 6 5\n");
}

TEST(TypeOfArrayExpressionSim, AQueuesPopGivesTheElementWithItsDimensions) {
  const std::string kSrc =
      "module t;\n"
      "  typedef int i2_t [2];\n"
      "  int qq [$][2];\n"
      "  var type(qq.pop_front()) d;\n"
      "  bit [2:0] r;\n"
      "  int n;\n"
      "  initial begin\n"
      "    r[0] = type(qq.pop_front()) == type(i2_t);\n"
      "    r[1] = type(qq.pop_back()) == type(i2_t);\n"
      "    r[2] = type(qq.pop_back()) == type(int);\n"
      "    n = $size(d);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(kSrc, "r"), 3u);
  EXPECT_EQ(RunAndGet(kSrc, "n"), 2u);
}

TEST(TypeOfArrayExpressionSim, AnIndexLocatorTakesTheIndexTypeInEveryPlace) {
  EXPECT_EQ(
      RunAndGet(
          "package pk;\n"
          "  int pa [byte];\n"
          "endpackage\n"
          "module t;\n"
          "  import pk::pa;\n"
          "  typedef byte bq_t [$];\n"
          "  class K;\n"
          "    int ka [byte];\n"
          "  endclass\n"
          "  K k;\n"
          "  bit [3:0] r;\n"
          "  initial begin\n"
          "    int la [byte];\n"
          "    r[0] = type(pa.find_index with (item > 1)) == type(bq_t);\n"
          "    r[1] = type(k.ka.unique_index()) == type(bq_t);\n"
          "    r[2] = type(la.unique_index()) == type(bq_t);\n"
          "    r[3] = type(la.unique_index()) == type(la.unique());\n"
          "  end\n"
          "endmodule\n",
          "r"),
      7u);
}

TEST(TypeOfArrayExpressionSim, AnElementIsTakenThroughALongChainOfTypedefs) {
  std::string src = "module t;\n  typedef logic [1:0][3:0] t0;\n";
  for (int k = 1; k <= 20; ++k)
    src += std::format("  typedef t{} t{};\n", k - 1, k);
  src +=
      "  t20 v;\n"
      "  bit [1:0] r;\n"
      "  initial begin\n"
      "    r[0] = type(v[1]) == type(logic [3:0]);\n"
      "    r[1] = type(v[1]) == type(logic);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "r"), 1u);
}

}  // namespace
