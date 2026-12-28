#include <gtest/gtest.h>

#include <span>
#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct Design {
  std::string source;
  std::string output;
};

void ExpectOutputs(std::span<const Design> designs) {
  for (const Design& design : designs) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(HiddenTypeReadSim, AClasssArgumentInARangeOrABoundIsTheOuterType) {
  const Design kDesigns[] = {
      {"class C #(type U = int);\n"
       "  localparam int W = 8;\n"
       "endclass\n"
       "typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef logic [C#(T)::W-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "255\n"},
      {"class C #(type U = int);\n"
       "  localparam int W = 8;\n"
       "endclass\n"
       "typedef logic [4:0] T;\n"
       "module top;\n"
       "  initial begin\n"
       "    typedef logic [C#(T)::W-1:0] T;\n"
       "    T v;\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "255\n"},
      {"class C #(type U = int);\n"
       "  localparam int W = 8;\n"
       "endclass\n"
       "typedef logic [4:0] T;\n"
       "class D;\n"
       "  typedef logic [C#(T)::W-1:0] T;\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  D o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n",
       "255\n"},
      {"class C #(type U = int);\n"
       "  localparam int W = 3;\n"
       "endclass\n"
       "typedef logic [1:0] T;\n"
       "module top;\n"
       "  typedef struct { int q [$:C#(T)::W]; } T;\n"
       "  T s;\n"
       "  initial begin\n"
       "    repeat (5) s.q.push_back(1);\n"
       "    $display(\"%0d\", s.q.size());\n"
       "  end\n"
       "endmodule\n",
       "4\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, ACastThatKeepsTheValueNamesTheOuterType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef logic [T'($bits(T))-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [2:0] T;\n"
       "module top;\n"
       "  typedef struct { int a [T'(5)]; } T;\n"
       "  T s;\n"
       "  initial $display(\"%0d\", $size(s.a));\n"
       "endmodule\n",
       "5\n"},
      {"typedef logic [2:0] T;\n"
       "module top;\n"
       "  typedef enum logic [7:0] {A = T'(5), B} T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = B;\n"
       "    $display(\"%0d %0d\", A, v);\n"
       "  end\n"
       "endmodule\n",
       "5 6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, ADimensionBehindTheNewNameNamesTheOuterType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef int T [T];\n"
       "  T v;\n"
       "  initial begin\n"
       "    v[33] = 4;\n"
       "    $display(\"%0d %0d\", v[1], v.num());\n"
       "  end\n"
       "endmodule\n",
       "4 1\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef int T [$bits(T)];\n"
       "  T v;\n"
       "  initial $display(\"%0d\", $size(v));\n"
       "endmodule\n",
       "5\n"},
      {"typedef logic [2:0] T;\n"
       "module top;\n"
       "  typedef int T [T'(5)];\n"
       "  T a;\n"
       "  initial $display(\"%0d\", $size(a));\n"
       "endmodule\n",
       "5\n"},
      {"typedef logic [1:0] T;\n"
       "module top;\n"
       "  typedef int T [$:$bits(T)];\n"
       "  T v;\n"
       "  initial begin\n"
       "    repeat (9) v.push_back(1);\n"
       "    $display(\"%0d\", v.size());\n"
       "  end\n"
       "endmodule\n",
       "3\n"},
      {"class C #(type U = int);\n"
       "  localparam int W = $bits(U);\n"
       "endclass\n"
       "typedef logic [1:0] T;\n"
       "module top;\n"
       "  initial begin\n"
       "    typedef int T [$:C#(T)::W];\n"
       "    T q;\n"
       "    repeat (5) q.push_back(1);\n"
       "    $display(\"%0d\", q.size());\n"
       "  end\n"
       "endmodule\n",
       "3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, ANestedClassOrABlockReadsTheTypeAroundIt) {
  const Design kDesigns[] = {
      {"class C;\n"
       "  typedef byte T;\n"
       "  class D;\n"
       "    typedef enum T {A = 5} T;\n"
       "    T v;\n"
       "  endclass\n"
       "endclass\n"
       "module top;\n"
       "  C::D o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = C::D::A;\n"
       "    $display(\"%0d %0d\", o.v, $bits(o.v));\n"
       "  end\n"
       "endmodule\n",
       "5 8\n"},
      {"module top;\n"
       "  function automatic int f();\n"
       "    typedef logic [7:0] T;\n"
       "    begin\n"
       "      typedef struct packed { T a; T b; } T;\n"
       "      T v;\n"
       "      v = 16'hAB12;\n"
       "      return int'(v.b);\n"
       "    end\n"
       "  endfunction\n"
       "  initial $display(\"%0d\", f());\n"
       "endmodule\n",
       "18\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, TheOuterTypeCanBeATypeOperatorOrDeclaredForward) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  logic [4:0] n;\n"
       "  typedef type(n) T;\n"
       "  if (1) begin : g\n"
       "    typedef logic [$bits(T)-1:0] T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      v = '1;\n"
       "      $display(\"%0d\", v);\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"module top;\n"
       "  typedef T;\n"
       "  typedef logic [4:0] T;\n"
       "  if (1) begin : g\n"
       "    typedef logic [$bits(T)-1:0] T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      v = '1;\n"
       "      $display(\"%0d\", v);\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"package p;\n"
       "  byte n;\n"
       "  typedef type(n) T;\n"
       "  class C;\n"
       "    typedef struct { T a; int b; } T;\n"
       "    T v;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  p::C o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v.a = 263;\n"
       "    $display(\"%0d %0d\", o.v.a, $bits(o.v.a));\n"
       "  end\n"
       "endmodule\n",
       "7 8\n"},
      {"byte n;\n"
       "typedef type(n) T;\n"
       "module top;\n"
       "  typedef struct { T a; int b; } T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v.a = 263;\n"
       "    $display(\"%0d %0d\", v.a, $bits(v.a));\n"
       "  end\n"
       "endmodule\n",
       "7 8\n"},
      {"module top;\n"
       "  if (1) begin : g\n"
       "    byte n;\n"
       "    typedef type(n) T;\n"
       "    if (1) begin : h\n"
       "      typedef struct { T a; int b; } T;\n"
       "      T v;\n"
       "      initial begin\n"
       "        v.a = 263;\n"
       "        $display(\"%0d %0d\", v.a, $bits(v.a));\n"
       "      end\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "7 8\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
