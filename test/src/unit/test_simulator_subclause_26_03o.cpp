#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

std::string RunClean(const std::string& design) {
  SimFixture f;
  std::string out = RunCapture(design, f);
  EXPECT_FALSE(f.has_errors) << design;
  return out;
}

std::string RunInTop(std::string_view items) {
  return RunClean(std::format("module top;\n{}endmodule\n", items));
}

constexpr std::string_view kReadsAboveAndBelow =
    "    T v = 300;\n"
    "    typedef int T;\n"
    "    T w = 300;\n"
    "    initial #1 $display(\"%0d %0d %0d %0d\", $bits(v), $bits(w), v, w);\n";

TEST(TypeNameAboveTheBlocksOwn, IsTheOneAnyScopeAroundDeclares) {
  for (std::string_view around :
       {"module top;\n  typedef byte T;\n  if (1) begin : g\n{}  end\n"
        "endmodule\n",
        "interface i;\n  typedef byte T;\n  if (1) begin : g\n{}  end\n"
        "endinterface\nmodule top;\n  i u();\nendmodule\n",
        "program p;\n  typedef byte T;\n  if (1) begin : g\n{}  end\n"
        "endprogram\nmodule top;\n  p u();\nendmodule\n",
        "module top;\n  if (1) begin : o\n  typedef byte T;\n"
        "  if (1) begin : g\n{}  end\n  end\nendmodule\n",
        "typedef byte T;\nmodule top;\n  if (1) begin : g\n{}  end\n"
        "endmodule\n",
        "package pk;\n  typedef byte T;\nendpackage\nmodule top;\n"
        "  import pk::T;\n  if (1) begin : g\n{}  end\nendmodule\n",
        "package pk;\n  typedef byte T;\nendpackage\nmodule top;\n"
        "  import pk::*;\n  if (1) begin : g\n{}  end\nendmodule\n",
        "module m #(parameter type T = shortint);\n  if (1) begin : g\n{}"
        "  end\nendmodule\nmodule top;\n  m #(.T(byte)) u();\nendmodule\n"}) {
    EXPECT_EQ(RunClean(std::vformat(
                  around, std::make_format_args(kReadsAboveAndBelow))),
              "8 32 44 300\n")
        << around;
  }
}

TEST(TypeNameAboveTheBlocksOwn, IsTheOuterOneInEachKindOfGenerateBlock) {
  for (std::string_view block :
       {"  if (0) ; else begin : g\n{}  end\n",
        "  case (1)\n    1: begin : g\n{}    end\n  endcase\n",
        "  for (genvar i = 0; i < 1; i++) begin : g\n{}  end\n"}) {
    EXPECT_EQ(RunInTop("  typedef byte T;\n" +
                       std::vformat(
                           block, std::make_format_args(kReadsAboveAndBelow))),
              "8 32 44 300\n")
        << block;
  }
}

TEST(TypeNameAboveTheBlocksOwn, IsTheOuterOneForANet) {
  EXPECT_EQ(RunInTop("  typedef logic [7:0] T;\n"
                     "  if (1) begin : g\n"
                     "    wire T n = 100;\n"
                     "    typedef logic [15:0] T;\n"
                     "    wire T m = 400;\n"
                     "    initial #1 $display(\"%0d %0d %0d %0d\", $bits(n),\n"
                     "                        $bits(m), n, m);\n"
                     "  end\n"),
            "8 16 100 400\n");
}

TEST(TypeNameAboveTheBlocksOwn, IsTheOuterOneInAConstant) {
  EXPECT_EQ(RunInTop("  typedef byte T;\n"
                     "  if (1) begin : g\n"
                     "    localparam int K = $bits(T);\n"
                     "    localparam T C = 300;\n"
                     "    typedef int T;\n"
                     "    localparam int L = $bits(T);\n"
                     "    localparam T D = 300;\n"
                     "    initial $display(\"%0d %0d %0d %0d\", K, L, C, D);\n"
                     "  end\n"),
            "8 32 44 300\n");
}

TEST(TypeNameAboveTheBlocksOwn, IsTheOuterOneAboveATypeParameter) {
  EXPECT_EQ(RunInTop("  typedef byte T;\n"
                     "  if (1) begin : g\n"
                     "    T v = 300;\n"
                     "    localparam type T = int;\n"
                     "    T w = 300;\n"
                     "    localparam int K = $bits(T);\n"
                     "    initial #1 $display(\"%0d %0d %0d %0d %0d\", K,\n"
                     "                        $bits(v), $bits(w), v, w);\n"
                     "  end\n"),
            "32 8 32 44 300\n");
}

TEST(TypeNameAboveTheBlocksOwn, IsTheOuterOneThroughATypedefOfTheBlock) {
  EXPECT_EQ(RunInTop("  typedef logic [2:0] T;\n"
                     "  if (1) begin : g\n"
                     "    typedef T U;\n"
                     "    U v = 7;\n"
                     "    typedef logic T;\n"
                     "    T w = 7;\n"
                     "    initial #1 $display(\"%0d %0d %0d %0d\", $bits(v),\n"
                     "                        $bits(w), v, w);\n"
                     "  end\n"),
            "3 1 7 1\n");
}

TEST(TypeNameAboveTheBlocksOwn, IsAnEnumerationWithItsOwnNames) {
  EXPECT_EQ(
      RunInTop(
          "  typedef enum logic [2:0] {E0, E1, E2} T;\n"
          "  if (1) begin : g\n"
          "    T e = E2;\n"
          "    typedef int T;\n"
          "    T w = 300;\n"
          "    initial #1 $display(\"%s %0d %0d %0d\", e.name(), e.num(),\n"
          "                        $bits(e), w);\n"
          "  end\n"),
      "E2 3 3 300\n");
}

TEST(TypeNameAboveTheBlocksOwn, IsAnArrayWithItsOwnElements) {
  EXPECT_EQ(RunInTop("  typedef int T [2];\n"
                     "  if (1) begin : g\n"
                     "    T a = '{3, 4};\n"
                     "    typedef byte T [3];\n"
                     "    T b = '{5, 6, 7};\n"
                     "    initial #1 $display(\"%0d %0d %0d %0d\", $size(a),\n"
                     "                        $size(b), a[1], b[2]);\n"
                     "  end\n"),
            "2 3 4 7\n");
}

TEST(TypeNameAboveTheBlocksOwn, LeavesTheOuterTypeToTheItemsAfterTheBlock) {
  EXPECT_EQ(
      RunInTop("  typedef byte T;\n"
               "  if (1) begin : g\n"
               "    typedef int T;\n"
               "    T w = 300;\n"
               "  end\n"
               "  T v = 300;\n"
               "  initial #1 $display(\"%0d %0d %0d\", $bits(v), v, g.w);\n"),
      "8 44 300\n");
}

constexpr std::string_view kOuterStructure =
    "typedef struct packed { logic [3:0] a, b; } S;\n";
constexpr std::string_view kOwnStructure =
    "typedef struct packed { logic [7:0] c, a; } S;\n";

TEST(StructureTypeAboveAScopesOwn, HasTheMembersOfTheOuterOne) {
  constexpr std::string_view kShown = "s.a, s.b, u.a, u.c);\n";
  for (std::string_view scope :
       {"  S s = 8'hab;\n  {0}  S u = 16'habcd;\n"
        "  initial #1 $display(\"%h %h %h %h\", {1}",
        "  if (1) begin : g\n  S s = 8'hab;\n  {0}  S u = 16'habcd;\n"
        "  initial #1 $display(\"%h %h %h %h\", {1}  end\n",
        "  initial begin\n  S s;\n  {0}  S u;\n  s = 8'hab;\n"
        "  u = 16'habcd;\n  $display(\"%h %h %h %h\", {1}  end\n",
        "  function automatic void f();\n  S s;\n  {0}  S u;\n"
        "  s = 8'hab;\n  u = 16'habcd;\n"
        "  $display(\"%h %h %h %h\", {1}  endfunction\n  initial f();\n"}) {
    const std::string kDesign = std::format(
        "{}module top;\n{}endmodule\n", kOuterStructure,
        std::vformat(scope, std::make_format_args(kOwnStructure, kShown)));
    EXPECT_EQ(RunClean(kDesign), "a b cd ab\n") << kDesign;
  }
}

TEST(StructureTypeAboveAScopesOwn, HoldsForTheScopesBetweenTheTwo) {
  const std::string kDesign = std::format(
      "{}module top;\n"
      "  if (1) begin : o\n"
      "    if (1) begin : early\n"
      "      S n = 8'h12;\n"
      "      initial #1 $display(\"%h %h\", n.a, n.b);\n"
      "    end\n"
      "    initial begin\n"
      "      S l;\n"
      "      l = 8'h34;\n"
      "      #2 $display(\"%h %h\", l.a, l.b);\n"
      "    end\n"
      "    function automatic int above(S f);\n"
      "      return f.a * 100 + f.b;\n"
      "    endfunction\n"
      "    {}"
      "    initial #3 $display(\"%0d\", above(8'h12));\n"
      "    if (1) begin : late\n"
      "      S n = 16'h5678;\n"
      "      initial #4 $display(\"%h %h\", n.a, n.c);\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      kOuterStructure, kOwnStructure);
  EXPECT_EQ(RunClean(kDesign), "1 2\n3 4\n102\n78 56\n");
}

TEST(TypeNameAboveAVariableOfThatName, IsMeasuredWhereAScopeAroundDeclaresIt) {
  constexpr std::string_view kBlock =
      "  if (1) begin : g\n"
      "    localparam int K = $bits(T);\n"
      "    initial #1 $display(\"%0d %0d\", K, $bits(T));\n"
      "    int T = 3;\n"
      "    initial #2 $display(\"%0d\", T);\n"
      "  end\n";
  for (std::string_view around :
       {"module top;\n  typedef byte T;\n{}endmodule\n",
        "module top;\n  if (1) begin : o\n  typedef byte T;\n{}  end\n"
        "endmodule\n",
        "module top;\n  localparam type T = byte;\n{}endmodule\n",
        "module top;\n  if (1) begin : o\n  localparam type T = byte;\n{}"
        "  end\nendmodule\n",
        "package pk;\n  localparam type T = byte;\nendpackage\nmodule top;\n"
        "  import pk::*;\n{}endmodule\n",
        "module m #(parameter type T = shortint);\n{}endmodule\n"
        "module top;\n  m #(.T(byte)) u();\nendmodule\n"}) {
    EXPECT_EQ(RunClean(std::vformat(around, std::make_format_args(kBlock))),
              "8 8\n3\n")
        << around;
  }
}

TEST(TypeNameAboveAVariableOfThatName, IsNamedWhereItIsAPackagesParameter) {
  for (std::string_view import : {"import pk::T;", "import pk::*;"}) {
    EXPECT_EQ(
        RunClean(std::format("package pk;\n"
                             "  localparam type T = byte;\n"
                             "endpackage\n"
                             "module top;\n"
                             "  {}\n"
                             "  if (1) begin : g\n"
                             "    initial $display(\"%s\", $typename(T));\n"
                             "    int T;\n"
                             "  end\n"
                             "endmodule\n",
                             import)),
        "byte\n")
        << import;
  }
}

TEST(TypeNameAboveAVariableOfThatName, IsMeasuredInAProceduralBlock) {
  EXPECT_EQ(RunInTop("  initial begin\n"
                     "    typedef byte T;\n"
                     "    begin\n"
                     "      automatic int k = $bits(T);\n"
                     "      int T;\n"
                     "      T = 3;\n"
                     "      $display(\"%0d %0d\", k, T);\n"
                     "    end\n"
                     "  end\n"),
            "8 3\n");
}

TEST(TypeNameAboveAVariableOfThatName, IsReadInEveryPlaceThatTakesAType) {
  struct Read {
    std::string_view use;
    std::string_view shown;
  };
  for (const Read& read :
       {Read{.use = "logic [$bits(T)-1:0] v; initial $display(\"%0d\", "
                    "$bits(v));",
             .shown = "8\n"},
        Read{.use = "var type(T) v; initial $display(\"%0d\", $bits(v));",
             .shown = "8\n"},
        Read{.use = "if ($bits(T) == 8) initial $display(\"taken\");",
             .shown = "taken\n"},
        Read{.use = "localparam int K = $left(T) * 100 + $size(T); "
                    "initial $display(\"%0d\", K);",
             .shown = "708\n"},
        Read{.use = "initial $display(\"%0d %0d %0d %0d\", $size(T), $left(T), "
                    "$dimensions(T), $unpacked_dimensions(T));",
             .shown = "8 7 1 0\n"},
        Read{.use = "initial $display(\"%s\", $typename(T));",
             .shown = "logic[7:0]\n"},
        Read{.use = "initial if ($bits(T) == 8) $display(\"taken\");",
             .shown = "taken\n"},
        Read{.use = "initial assert ($bits(T) == 9) else $display(\"failed\");",
             .shown = "failed\n"},
        Read{.use = "function automatic int f(); return $bits(T); endfunction "
                    "initial $display(\"%0d\", f());",
             .shown = "8\n"},
        Read{.use = "bit clk; initial #1 clk = 1; assert property "
                    "(@(posedge clk) $bits(T) == 9) else $display(\"failed\");",
             .shown = "failed\n"}}) {
    EXPECT_EQ(RunInTop(std::format("  typedef logic [7:0] T;\n"
                                   "  if (1) begin : g\n    {}\n"
                                   "    int T;\n  end\n",
                                   read.use)),
              read.shown)
        << read.use;
  }
}

TEST(TypeNameAboveAVariableOfThatName, IsReadByATypeOperatorInAnAssertion) {
  for (std::string_view assertion :
       {"assert property (@(posedge clk) $bits(type(T)) == 8)",
        "assert property (@(posedge clk) type(T) == type(logic [7:0]))",
        "assert property (@(posedge clk) type(T) != type(int))",
        "property p; @(posedge clk) $bits(type(T)) == 8; endproperty "
        "assert property (p)"}) {
    EXPECT_EQ(RunInTop(std::format("  typedef logic [7:0] T;\n"
                                   "  if (1) begin : g\n"
                                   "    bit clk;\n"
                                   "    initial #1 clk = 1;\n"
                                   "    {} $display(\"held\");\n"
                                   "    int T;\n"
                                   "  end\n",
                                   assertion)),
              "held\n")
        << assertion;
  }
}

}  // namespace
