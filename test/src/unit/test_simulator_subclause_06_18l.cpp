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

TEST(HiddenTypeReadSim, ABitsCallReadsTheOuterType) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  typedef logic [4:0] T;\n"
       "  if (1) begin : g\n"
       "  typedef logic [$bits(T)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  if (1) begin : g\n"
       "  typedef logic [$bits(T)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef logic [$bits(T)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, ABitsCallReadsTheOuterTypeThroughItsScope) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  if (1) begin : g\n"
       "  typedef logic [$bits($unit::T)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef logic [$bits($unit::T)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, AnIndexTypeIsTheOuterType) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  typedef logic [4:0] T;\n"
       "  if (1) begin : g\n"
       "  typedef int T [T];\n"
       "  T v;\n"
       "  initial begin\n"
       "    v[33] = 4;\n"
       "    $display(\"%0d %0d\", v[1], v.num());\n"
       "  end\n"
       "  end\n"
       "endmodule\n",
       "4 1\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  if (1) begin : g\n"
       "  typedef int T [T];\n"
       "  T v;\n"
       "  initial begin\n"
       "    v[33] = 4;\n"
       "    $display(\"%0d %0d\", v[1], v.num());\n"
       "  end\n"
       "  end\n"
       "endmodule\n",
       "4 1\n"},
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
       "class C;\n"
       "  typedef int T [T];\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  C o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v[33] = 4;\n"
       "    $display(\"%0d %0d\", o.v[1], o.v.num());\n"
       "  end\n"
       "endmodule\n",
       "4 1\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  if (1) begin : g\n"
       "  typedef int T [$unit::T];\n"
       "  T v;\n"
       "  initial begin\n"
       "    v[33] = 4;\n"
       "    $display(\"%0d %0d\", v[1], v.num());\n"
       "  end\n"
       "  end\n"
       "endmodule\n",
       "4 1\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef int T [$unit::T];\n"
       "  T v;\n"
       "  initial begin\n"
       "    v[33] = 4;\n"
       "    $display(\"%0d %0d\", v[1], v.num());\n"
       "  end\n"
       "endmodule\n",
       "4 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, AnArrayQueryReadsTheOuterType) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  typedef logic [4:0] T;\n"
       "  if (1) begin : g\n"
       "  typedef logic [$size(T)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  if (1) begin : g\n"
       "  typedef logic [$size(T)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef logic [$size(T)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef logic [$left(T)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "15\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, AnEnumerationReadsTheOuterType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef enum logic [$bits(T)-1:0] { A } T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    $display(\"%0d\", $bits(v));\n"
       "  end\n"
       "endmodule\n",
       "5\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef enum int { A = $bits(T) } T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = A;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, ADimensionOrABoundReadsTheOuterType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef int T [$bits(T)];\n"
       "  T v;\n"
       "  initial begin\n"
       "    $display(\"%0d\", $size(v));\n"
       "  end\n"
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
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef struct packed { logic [$bits(T)-1:0] a; logic b; } T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v.a = '1;\n"
       "    $display(\"%0d %0d\", v.a, $bits(v));\n"
       "  end\n"
       "endmodule\n",
       "31 6\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef struct { int a [T]; } T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v.a[33] = 4;\n"
       "    $display(\"%0d %0d\", v.a[1], v.a.num());\n"
       "  end\n"
       "endmodule\n",
       "4 1\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef struct { int a [$bits(T)]; } T;\n"
       "  T v;\n"
       "  initial $display(\"%0d %0d\", $size(v.a), $bits(v));\n"
       "endmodule\n",
       "5 160\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, AClasssArgumentIsTheOuterType) {
  const Design kDesigns[] = {
      {"class V #(int N = 1);\n"
       "  logic [N-1:0] w;\n"
       "endclass\n"
       "typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef V #($bits(T)) T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = new;\n"
       "    $display(\"%0d\", $bits(v.w));\n"
       "  end\n"
       "endmodule\n",
       "5\n"},
      {"class G #(type U = int);\n"
       "  U w;\n"
       "endclass\n"
       "module top;\n"
       "  typedef int T [2];\n"
       "  class C;\n"
       "    typedef G #(T) T;\n"
       "    T v = new;\n"
       "  endclass\n"
       "  C c;\n"
       "  initial begin\n"
       "    c = new;\n"
       "    c.v.w[1] = 5;\n"
       "    $display(\"%0d %0d\", c.v.w[1], $size(c.v.w));\n"
       "  end\n"
       "endmodule\n",
       "5 2\n"},
      {"class G #(type U = int);\n"
       "  U w;\n"
       "endclass\n"
       "module top;\n"
       "  typedef struct packed { logic [4:0] a; logic [3:0] b; } T;\n"
       "  class C;\n"
       "    typedef G #(T) T;\n"
       "    T v = new;\n"
       "  endclass\n"
       "  C c;\n"
       "  initial begin\n"
       "    c = new;\n"
       "    c.v.w.a = '1;\n"
       "    c.v.w.b = 4;\n"
       "    $display(\"%0d %0d %0d\", c.v.w.a, c.v.w.b, $bits(c.v.w));\n"
       "  end\n"
       "endmodule\n",
       "31 4 9\n"},
      {"class G #(type U = int);\n"
       "  U w;\n"
       "endclass\n"
       "module sub #(parameter type T = int);\n"
       "  if (1) begin : g\n"
       "    typedef G #(T) T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      v = new;\n"
       "      $display(\"%0d\", $bits(v.w));\n"
       "    end\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(.T(logic [4:0])) a();\n"
       "endmodule\n",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, AModulesTypeParameterIsTheOuterType) {
  const Design kDesigns[] = {
      {"module sub #(parameter type T = int);\n"
       "  if (1) begin : g\n"
       "    typedef logic [$bits(T)-1:0] T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      v = '1;\n"
       "      $display(\"%0d\", v);\n"
       "    end\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(.T(logic [4:0])) a();\n"
       "endmodule\n",
       "31\n"},
      {"module sub #(parameter type T = int);\n"
       "  if (1) begin : g\n"
       "    typedef T T [2];\n"
       "    T v;\n"
       "    initial begin\n"
       "      v[1] = '1;\n"
       "      $display(\"%0d %0d\", v[1], $size(v));\n"
       "    end\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(.T(logic [4:0])) a();\n"
       "endmodule\n",
       "31 2\n"},
      {"module sub #(parameter type T = logic [4:0], int D = 0);\n"
       "  if (1) begin : g\n"
       "    typedef struct packed { T a; logic b; } T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      #D v.a = '1;\n"
       "      $display(\"%0d %0d\", v.a, $bits(v));\n"
       "    end\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub a();\n"
       "  sub #(.T(logic [2:0]), .D(1)) b();\n"
       "endmodule\n",
       "31 6\n"
       "7 4\n"},
      {"module sub #(parameter type T = logic [4:0], int D = 0);\n"
       "  if (1) begin : g\n"
       "    typedef logic [$bits(T)-1:0] T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      #D v = '1;\n"
       "      $display(\"%0d\", v);\n"
       "    end\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub a();\n"
       "  sub #(.T(logic [2:0]), .D(1)) b();\n"
       "endmodule\n",
       "31\n"
       "7\n"},
      {"module sub #(parameter type T = logic [4:0], int D = 0);\n"
       "  if (1) begin : g\n"
       "    typedef T T [2];\n"
       "    T v;\n"
       "    initial begin\n"
       "      #D v[1] = '1;\n"
       "      $display(\"%0d %0d\", v[1], $size(v));\n"
       "    end\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub a();\n"
       "  sub #(.T(logic [2:0]), .D(1)) b();\n"
       "endmodule\n",
       "31 2\n"
       "7 2\n"},
      {"typedef logic [4:0] T;\n"
       "module sub #(type U = struct packed { T a; logic b; });\n"
       "  typedef U T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v.a = '1;\n"
       "    $display(\"%0d %0d\", v.a, $bits(v));\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub s();\n"
       "endmodule\n",
       "31 6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, AClasssTypedefHidesTheModulesClass) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  class T;\n"
       "    int x = 4;\n"
       "  endclass\n"
       "  class C;\n"
       "    typedef logic [4:0] T;\n"
       "    T v;\n"
       "  endclass\n"
       "  C c;\n"
       "  initial begin\n"
       "    c = new;\n"
       "    c.v = '1;\n"
       "    $display(\"%0d %0d\", c.v, $bits(c.v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, ANestedClassHasTheOuterClasssParameter) {
  const Design kDesigns[] = {
      {"class O #(type T = int);\n"
       "  class N;\n"
       "    T v;\n"
       "  endclass\n"
       "  N n = new;\n"
       "endclass\n"
       "module top;\n"
       "  O #(logic [4:0]) o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.n.v = '1;\n"
       "    $display(\"%0d %0d\", o.n.v, $bits(o.n.v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
      {"class O #(type T = int);\n"
       "  class N;\n"
       "    typedef T Z;\n"
       "    Z v;\n"
       "  endclass\n"
       "  N n = new;\n"
       "endclass\n"
       "module top;\n"
       "  O #(logic [4:0]) o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.n.v = '1;\n"
       "    $display(\"%0d %0d\", o.n.v, $bits(o.n.v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, ANestedClassNamesTheTypeOfAParameterizedClass) {
  const Design kDesigns[] = {
      {"class o #(int n = 1);\n"
       "  class T; int x = 7; endclass\n"
       "  class c; typedef T T; T v = new; endclass\n"
       "  c in = new;\n"
       "endclass\n"
       "module top;\n"
       "  o #(3) h = new;\n"
       "  initial $display(\"%0d\", h.in.v.x);\n"
       "endmodule\n",
       "7\n"},
      {"class o #(int n = 2);\n"
       "  typedef logic [n-1:0] t;\n"
       "  class m;\n"
       "    class c; typedef t t; t v; endclass\n"
       "    c in = new;\n"
       "  endclass\n"
       "  m mid = new;\n"
       "endclass\n"
       "module top;\n"
       "  o #(5) h = new;\n"
       "  initial begin\n"
       "    h.mid.in.v = '1;\n"
       "    $display(\"%0d\", h.mid.in.v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"class o #(int n = 2);\n"
       "  typedef logic [n-1:0] t;\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c in = new;\n"
       "endclass\n"
       "module top;\n"
       "  o #(5) h = new;\n"
       "  o #(3) k = new;\n"
       "  initial begin\n"
       "    h.in.v = '1;\n"
       "    k.in.v = '1;\n"
       "    $display(\"%0d %0d\", h.in.v, k.in.v);\n"
       "  end\n"
       "endmodule\n",
       "31 7\n"},
      {"class o #(type t = int);\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c in = new;\n"
       "endclass\n"
       "module top;\n"
       "  o #(string) h = new;\n"
       "  initial begin\n"
       "    h.in.v = \"abc\";\n"
       "    $display(\"%s %0d\", h.in.v, h.in.v.len());\n"
       "  end\n"
       "endmodule\n",
       "abc 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, AClassNamesTheModulesTypeParameter) {
  const Design kDesigns[] = {
      {"module sub;\n"
       "  parameter type t = int;\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v = '1;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(.t(logic [4:0])) s ();\n"
       "endmodule\n",
       "31\n"},
      {"module sub #(type t = int);\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v = '1;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub s ();\n"
       "endmodule\n",
       "-1\n"},
      {"module sub #(type t = int);\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v = -3;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(logic signed [4:0]) s ();\n"
       "endmodule\n",
       "-3\n"},
      {"module sub #(type t = int);\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v = \"abc\";\n"
       "    $display(\"%s %0d\", o.v, o.v.len());\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(string) s ();\n"
       "endmodule\n",
       "abc 3\n"},
      {"module sub #(type t = int);\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v = 'x;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(bit [4:0]) s ();\n"
       "endmodule\n",
       "0\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, AModulesClassIsTheOuterType) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  class T;\n"
       "    int x = 4;\n"
       "  endclass\n"
       "  if (1) begin : g\n"
       "    typedef T T [2];\n"
       "    T v;\n"
       "    initial begin\n"
       "      v[1] = new;\n"
       "      $display(\"%0d %0d\", v[1].x, $size(v));\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "4 2\n"},
      {"module top;\n"
       "  class T;\n"
       "    int x = 4;\n"
       "  endclass\n"
       "  if (1) begin : g\n"
       "    typedef struct { T a; } T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      v.a = new;\n"
       "      $display(\"%0d\", v.a.x);\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "4\n"},
      {"module top;\n"
       "  class T;\n"
       "    int x = 4;\n"
       "  endclass\n"
       "  if (1) begin : g\n"
       "    typedef struct { T a; int i; } T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      v.a = new;\n"
       "      v.i = 9;\n"
       "      $display(\"%0d %0d\", v.a.x, v.i);\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "4 9\n"},
      {"module top;\n"
       "  class T;\n"
       "    int x = 4;\n"
       "  endclass\n"
       "  if (1) begin : g\n"
       "    typedef struct { T a; } T;\n"
       "    typedef T U;\n"
       "    U v;\n"
       "    initial begin\n"
       "      v.a = new;\n"
       "      $display(\"%0d\", v.a.x);\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "4\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, TheOuterTypeStaysInUseBesideTheInnerOne) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef logic [$bits(T)-1:0] W;\n"
       "  typedef logic [2:0] T;\n"
       "  W w;\n"
       "  T v;\n"
       "  initial begin\n"
       "    $display(\"%0d %0d\", $bits(w), $bits(v));\n"
       "  end\n"
       "endmodule\n",
       "5 3\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef struct packed { logic [$bits(T)-1:0] a; T b; } T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v.a = '1;\n"
       "    $display(\"%0d %0d %0d\", v.a, $bits(v.a), $bits(v.b));\n"
       "  end\n"
       "endmodule\n",
       "31 5 5\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef logic [$bits(T)-1:0] U;\n"
       "  typedef U T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"module top;\n"
       "  typedef struct { int x; int y; } T;\n"
       "  T o;\n"
       "  if (1) begin : g\n"
       "    typedef struct { T a; int i; } T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      o.x = 5;\n"
       "      o.y = 6;\n"
       "      v.a = o;\n"
       "      $display(\"%0d %0d\", v.a.x, v.a.y);\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "5 6\n"},
      {"package p;\n"
       "  typedef logic [4:0] T;\n"
       "endpackage\n"
       "module top;\n"
       "  import p::*;\n"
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
       "  if (1) begin : a\n"
       "    typedef logic [4:0] T;\n"
       "    if (1) begin : b\n"
       "      typedef logic [$bits(T)-1:0] T;\n"
       "      T v;\n"
       "      initial begin\n"
       "        v = '1;\n"
       "        $display(\"%0d\", v);\n"
       "      end\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"module top;\n"
       "  for (genvar i = 1; i < 3; i++) begin : a\n"
       "    typedef logic [i-1:0] T;\n"
       "    if (1) begin : b\n"
       "      typedef logic [$bits(T)-1:0] T;\n"
       "      T v;\n"
       "      initial begin\n"
       "        #i v = '1;\n"
       "        $display(\"%0d\", v);\n"
       "      end\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "1\n"
       "3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, ATypeNameIsTheOneTheOuterTypeWasDeclaredWith) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  typedef enum {A, B} T;\n"
       "  if (1) begin : g\n"
       "    typedef T T [0:1];\n"
       "    T v;\n"
       "    initial $display(\"%s\", $typename(v[0]));\n"
       "  end\n"
       "endmodule\n",
       "enum{A=32'sd0,B=32'sd1}top.T\n"},
      {"module top;\n"
       "  typedef struct { bit x; } T;\n"
       "  if (1) begin : g\n"
       "    typedef T T [0:1];\n"
       "    T v;\n"
       "    initial $display(\"%s\", $typename(v[0]));\n"
       "  end\n"
       "endmodule\n",
       "struct{bit x;}top.T\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
