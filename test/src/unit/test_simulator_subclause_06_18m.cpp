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

TEST(HiddenTypeReadSim, DISABLED_ACastInARangeTakesTheOuterType) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  typedef logic [4:0] T;\n"
       "  if (1) begin : g\n"
       "  typedef logic [T'(37)-1:0] T;\n"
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
       "  typedef logic [T'(37)-1:0] T;\n"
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
       "  typedef logic [T'(37)-1:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] T;\n"
       "class C;\n"
       "  typedef logic [T'(37)-1:0] T;\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  C o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d %0d\", o.v, $bits(o.v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
      {"typedef logic [2:0] T;\n"
       "module top;\n"
       "  typedef struct { int a [T'(13)]; } T;\n"
       "  T s;\n"
       "  initial $display(\"%0d\", $size(s.a));\n"
       "endmodule\n",
       "5\n"},
      {"typedef logic [2:0] T;\n"
       "module top;\n"
       "  typedef enum logic [7:0] {A = T'(13), B} T;\n"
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

TEST(HiddenTypeReadSim,
     DISABLED_AClasssOrASubroutinesTypedefTakesTheOuterTypesSize) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] T;\n"
       "class C;\n"
       "  typedef logic [$bits(T)-1:0] T;\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  C o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d %0d\", o.v, $bits(o.v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
      {"class B;\n"
       "  typedef logic [4:0] T;\n"
       "endclass\n"
       "class C extends B;\n"
       "  typedef logic [$bits(T)-1:0] T;\n"
       "  T v;\n"
       "endclass\n"
       "module top;\n"
       "  C o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d %0d\", o.v, $bits(o.v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
      {"module top;\n"
       "  typedef logic [4:0] T;\n"
       "  class C;\n"
       "    typedef logic [$bits(T)-1:0] T;\n"
       "    T v;\n"
       "  endclass\n"
       "  C o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d %0d\", o.v, $bits(o.v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
      {"class O;\n"
       "  typedef logic [4:0] T;\n"
       "  class N;\n"
       "    typedef logic [$bits(T)-1:0] T;\n"
       "    T v;\n"
       "  endclass\n"
       "endclass\n"
       "module top;\n"
       "  O::N o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d %0d\", o.v, $bits(o.v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
      {"package p;\n"
       "  typedef logic [4:0] T;\n"
       "  class C;\n"
       "    typedef logic [$bits(T)-1:0] T;\n"
       "    T v;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  p::C o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.v = '1;\n"
       "    $display(\"%0d %0d\", o.v, $bits(o.v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  function automatic int f();\n"
       "    typedef logic [$bits(T)-1:0] T;\n"
       "    T v;\n"
       "    v = '1;\n"
       "    return v;\n"
       "  endfunction\n"
       "  initial $display(\"%0d\", f());\n"
       "endmodule\n",
       "31\n"},
      {"module top;\n"
       "  function automatic int f();\n"
       "    typedef logic [4:0] T;\n"
       "    begin\n"
       "      typedef logic [$bits(T)-1:0] T;\n"
       "      T v;\n"
       "      v = '1;\n"
       "      return v;\n"
       "    end\n"
       "  endfunction\n"
       "  initial $display(\"%0d\", f());\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  initial begin\n"
       "    typedef logic [$bits(T)-1:0] T;\n"
       "    static T v = '1;\n"
       "    $display(\"%0d\", v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, DISABLED_ATypeOperatorInARangeReadsTheOuterType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] T;\n"
       "module top;\n"
       "  typedef logic [$bits(type(T))-1:0] T;\n"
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

TEST(HiddenTypeReadSim, DISABLED_ABitsCallOfAPackagesTypeReadsIt) {
  const Design kDesigns[] = {
      {"package p;\n"
       "  typedef logic [4:0] T;\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [$bits(p::T)-1:0] T;\n"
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

TEST(HiddenTypeReadSim, DISABLED_AnEnumerationsMethodOnAMemberOfTheOuterType) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  typedef enum logic [2:0] { A, B = 2 } T;\n"
       "  if (1) begin : g\n"
       "    typedef struct { T a; int i; } T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      v.a = B;\n"
       "      $display(\"%0d %s\", v.a, v.a.name());\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "2 B\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim,
     DISABLED_AStructureOfANestedClassHasTheOuterClasssParameter) {
  const Design kDesigns[] = {
      {"class O #(type T = int);\n"
       "  class N;\n"
       "    typedef struct packed { T a; logic b; } Z;\n"
       "    Z v;\n"
       "  endclass\n"
       "  N n = new;\n"
       "endclass\n"
       "module top;\n"
       "  O #(logic [4:0]) o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.n.v.a = '1;\n"
       "    $display(\"%0d %0d\", o.n.v.a, $bits(o.n.v));\n"
       "  end\n"
       "endmodule\n",
       "31 6\n"},
      {"class O #(type T = logic [4:0]);\n"
       "  class N;\n"
       "    typedef struct packed { T a; logic b; } Z;\n"
       "    Z v;\n"
       "  endclass\n"
       "  N n = new;\n"
       "endclass\n"
       "module top;\n"
       "  O o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.n.v.a = '1;\n"
       "    $display(\"%0d %0d\", o.n.v.a, $bits(o.n.v));\n"
       "  end\n"
       "endmodule\n",
       "31 6\n"},
      {"class O #(type T = int);\n"
       "  class N;\n"
       "    typedef struct { T a; logic b; } Z;\n"
       "    Z v;\n"
       "  endclass\n"
       "  N n = new;\n"
       "endclass\n"
       "module top;\n"
       "  O #(logic [4:0]) o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.n.v.a = '1;\n"
       "    $display(\"%0d %0d\", o.n.v.a, $bits(o.n.v));\n"
       "  end\n"
       "endmodule\n",
       "31 6\n"},
      {"class O #(int W = 32);\n"
       "  class N;\n"
       "    typedef struct packed { logic [W-1:0] a; logic b; } Z;\n"
       "    Z v;\n"
       "  endclass\n"
       "  N n = new;\n"
       "endclass\n"
       "module top;\n"
       "  O #(5) o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.n.v.a = '1;\n"
       "    $display(\"%0d %0d\", o.n.v.a, $bits(o.n.v));\n"
       "  end\n"
       "endmodule\n",
       "31 6\n"},
      {"class O #(type T = int);\n"
       "  class N;\n"
       "    typedef struct packed { T a; logic b; } T;\n"
       "    T v;\n"
       "  endclass\n"
       "  N n = new;\n"
       "endclass\n"
       "module top;\n"
       "  O #(logic [4:0]) o;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.n.v.a = '1;\n"
       "    $display(\"%0d %0d\", o.n.v.a, $bits(o.n.v));\n"
       "  end\n"
       "endmodule\n",
       "31 6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, DISABLED_AClassNamesTheTypeOfItsParameterizedBase) {
  const Design kDesigns[] = {
      {"class b #(int n = 2);\n"
       "  typedef logic [n-1:0] t;\n"
       "endclass\n"
       "class c extends b #(5);\n"
       "  typedef t t;\n"
       "  t v;\n"
       "endclass\n"
       "module top;\n"
       "  c h = new;\n"
       "  initial begin\n"
       "    h.v = '1;\n"
       "    $display(\"%0d\", h.v);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, DISABLED_AnInterfacesTypeParameterSizesAVariable) {
  const Design kDesigns[] = {
      {"interface i #(type T = int);\n"
       "  typedef T data_t;\n"
       "endinterface\n"
       "module sub (interface p);\n"
       "  typedef p.data_t my_t;\n"
       "  my_t v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d %0d\", v, $bits(my_t));\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  i #(logic [4:0]) u ();\n"
       "  sub s (u);\n"
       "endmodule\n",
       "31 5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, DISABLED_ARealTypeParameterOfAModuleIsAPropertysType) {
  const Design kDesigns[] = {
      {"module sub #(type t = int);\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v = 2.5;\n"
       "    $display(\"%0.1f\", o.v);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(real) s ();\n"
       "endmodule\n",
       "2.5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, DISABLED_AModulesClassHasEachInstancesTypeParameter) {
  const Design kDesigns[] = {
      {"module sub #(type t = int, int d = 0);\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    #d o.v = '1;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(logic [4:0], 1) s ();\n"
       "  sub #(logic [2:0], 2) u ();\n"
       "endmodule\n",
       "31\n"
       "7\n"},
      {"module sub #(type t = int, int d = 0);\n"
       "  class c; t v; endclass\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    #d o.v = '1;\n"
       "    $display(\"%0d\", o.v);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(logic [4:0], 1) s ();\n"
       "  sub #(logic [2:0], 2) u ();\n"
       "endmodule\n",
       "31\n"
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, DISABLED_AModulesTypeParameterHidesTheUnitsTypedef) {
  const Design kDesigns[] = {
      {"typedef int T;\n"
       "module sub #(type T = struct packed { logic [4:0] a; logic b; });\n"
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
      {"typedef int T;\n"
       "module sub;\n"
       "  parameter type T = struct packed { logic [4:0] a; logic b; };\n"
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
      {"typedef int T;\n"
       "typedef struct packed { logic [4:0] a; logic b; } S;\n"
       "module sub #(type T = int);\n"
       "  T v;\n"
       "  initial begin\n"
       "    v.a = '1;\n"
       "    $display(\"%0d %0d\", v.a, $bits(v));\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  sub #(.T(S)) s();\n"
       "endmodule\n",
       "31 6\n"},
      {"package p; typedef int T; endpackage\n"
       "import p::*;\n"
       "module sub #(type T = struct packed { logic [4:0] a; logic b; });\n"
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
      {"typedef logic [4:0] T;\n"
       "module sub #(type T = struct packed { $unit::T a; logic b; });\n"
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

TEST(HiddenTypeReadSim, DISABLED_ATypedefThatHidesAClassIsNoHandle) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  class T;\n"
       "    int x = 4;\n"
       "  endclass\n"
       "  if (1) begin : g\n"
       "    typedef logic [4:0] T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      v = '1;\n"
       "      $display(\"%0d %0d\", v, $bits(v));\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
      {"class T;\n"
       "  int x = 4;\n"
       "endclass\n"
       "module top;\n"
       "  typedef logic [4:0] T;\n"
       "  T v;\n"
       "  initial begin\n"
       "    v = '1;\n"
       "    $display(\"%0d %0d\", v, $bits(v));\n"
       "  end\n"
       "endmodule\n",
       "31 5\n"},
      {"class G #(type U = int);\n"
       "  U w;\n"
       "endclass\n"
       "module top;\n"
       "  class T;\n"
       "    int x = 4;\n"
       "  endclass\n"
       "  if (1) begin : g\n"
       "    typedef G #(T) T;\n"
       "    T v;\n"
       "    initial begin\n"
       "      v = new;\n"
       "      v.w = new;\n"
       "      $display(\"%0d\", v.w.x);\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "4\n"},
      {"class G #(type U = int);\n"
       "  U w;\n"
       "endclass\n"
       "module top;\n"
       "  class T;\n"
       "    int x = 4;\n"
       "  endclass\n"
       "  if (1) begin : g\n"
       "    typedef G #(T) T;\n"
       "    typedef T U;\n"
       "    U v;\n"
       "    initial begin\n"
       "      v = new;\n"
       "      v.w = new;\n"
       "      $display(\"%0d\", v.w.x);\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "4\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, DISABLED_ATypedefOfAnArrayTypedefHasItsDimensions) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  class T;\n"
       "    int x = 4;\n"
       "  endclass\n"
       "  if (1) begin : g\n"
       "    typedef T T [2];\n"
       "    typedef T U;\n"
       "    U v;\n"
       "    initial begin\n"
       "      v[1] = new;\n"
       "      $display(\"%0d %0d\", v[1].x, $size(v));\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "4 2\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, DISABLED_ATypedefOfAStructureTypedefHasItsMembers) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  typedef struct packed { logic [4:0] a; logic [3:0] b; } T;\n"
       "  typedef T K;\n"
       "  struct { K w; } o;\n"
       "  struct packed { K w; } p;\n"
       "  initial begin\n"
       "    o.w.a = 5'd31;\n"
       "    o.w.b = 4;\n"
       "    $display(\"%0d %0d %0d\", o.w.a, o.w.b, $bits(o.w));\n"
       "    p.w.a = 5'd31;\n"
       "    p.w.b = 4;\n"
       "    $display(\"%0d %0d %0d\", p.w.a, p.w.b, $bits(p.w));\n"
       "  end\n"
       "endmodule\n",
       "31 4 9\n"
       "31 4 9\n"},
      {"class G #(type U = int);\n"
       "  U w;\n"
       "endclass\n"
       "module top;\n"
       "  typedef struct packed { logic [4:0] a; logic [3:0] b; } T;\n"
       "  typedef T K;\n"
       "  class H;\n"
       "    K w;\n"
       "  endclass\n"
       "  G #(K) o;\n"
       "  H p;\n"
       "  initial begin\n"
       "    o = new;\n"
       "    o.w.a = '1;\n"
       "    o.w.b = 4;\n"
       "    $display(\"%0d %0d %0d\", o.w.a, o.w.b, $bits(o.w));\n"
       "    p = new;\n"
       "    p.w.a = '1;\n"
       "    p.w.b = 4;\n"
       "    $display(\"%0d %0d %0d\", p.w.a, p.w.b, $bits(p.w));\n"
       "  end\n"
       "endmodule\n",
       "31 4 9\n"
       "31 4 9\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim, DISABLED_AClasssConstantReadsTheOuterTypeItIsGiven) {
  const Design kDesigns[] = {
      {"class C #(type U = int);\n"
       "  localparam int W = $bits(U);\n"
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
       "31\n"},
      {"class C #(type U = int);\n"
       "  localparam int W = $bits(U);\n"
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
       "3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim,
     DISABLED_ATypedefOfAPackagesTypedefStandsBesideOneOfItsName) {
  const Design kDesigns[] = {
      {"package p;\n"
       "  class C;\n"
       "    int x = 5;\n"
       "  endclass\n"
       "  typedef C T;\n"
       "endpackage\n"
       "module top;\n"
       "  typedef int T;\n"
       "  typedef p::T U;\n"
       "  U o = new;\n"
       "  initial $display(\"%0d\", o.x);\n"
       "endmodule\n",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(HiddenTypeReadSim,
     DISABLED_ATypedefKeepsItsClassWhereAModuleHidesTheFirstOne) {
  const Design kDesigns[] = {
      {"class C;\n"
       "  int x = 5;\n"
       "endclass\n"
       "typedef C T;\n"
       "typedef T U;\n"
       "module top;\n"
       "  typedef int T;\n"
       "  T v = 3;\n"
       "  U o = new;\n"
       "  initial $display(\"%0d\", o.x);\n"
       "endmodule\n",
       "5\n"},
      {"class C;\n"
       "  int x = 5;\n"
       "endclass\n"
       "typedef C T;\n"
       "typedef T U;\n"
       "class D;\n"
       "  static U o = new;\n"
       "endclass\n"
       "module top;\n"
       "  typedef int T;\n"
       "  T v = 3;\n"
       "  initial $display(\"%0d\", D::o.x);\n"
       "endmodule\n",
       "5\n"},
      {"class C;\n"
       "  int x = 5;\n"
       "endclass\n"
       "typedef C T;\n"
       "typedef T U;\n"
       "class D;\n"
       "  U o = new;\n"
       "endclass\n"
       "module top;\n"
       "  typedef int T;\n"
       "  D d = new;\n"
       "  initial $display(\"%0d\", d.o.x);\n"
       "endmodule\n",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
