#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct Design {
  std::string_view source;
  std::string_view output;
};

void ExpectOutputs(std::span<const Design> designs) {
  for (const Design& design : designs) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string(design.source), f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

struct OuterType {
  std::string_view declared;
  std::string_view use;
  std::string_view output;
};

void ExpectSameHoweverNamed(const OuterType& outer) {
  const std::string kDeclared(outer.declared);
  const std::string kUse(outer.use);
  const std::string kInPackage =
      "package p; " + kDeclared + " endpackage\nmodule top; typedef p::T T;\n";
  const std::string kSources[] = {
      kDeclared + "\nmodule top; typedef T T;\n" + kUse + "\nendmodule\n",
      kDeclared + "\nmodule top; if (1) begin : g typedef T T;\n" + kUse +
          "\nend endmodule\n",
      kDeclared + "\nmodule top; typedef $unit::T T;\n" + kUse +
          "\nendmodule\n",
      kInPackage + kUse + "\nendmodule\n",
  };
  for (const std::string& source : kSources) {
    SCOPED_TRACE(source);
    SimFixture f;
    EXPECT_EQ(RunCapture(source, f), outer.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(TypedefNamedLikeItsTypeSim, AConstantReadsTheHiddenTypesRanges) {
  ExpectSameHoweverNamed(
      {"typedef logic [7:4][2:0] e; typedef e T;",
       "localparam int L = $left(T); localparam int D = $size(T, 2);"
       " initial $display(\"%0d %0d\", L, D);",
       "7 3\n"});
  ExpectSameHoweverNamed(
      {"typedef logic [7:4][2:0] e; typedef e T;",
       "if ($left(T) == 7) begin : h initial $display(\"yes\"); end"
       " else begin : k initial $display(\"no\"); end",
       "yes\n"});
}

TEST(TypedefNamedLikeItsTypeSim, AHiddenClassIsReachedBeforeTheScopeOperator) {
  ExpectSameHoweverNamed(
      {"class G #(int N = 2); typedef logic [N-1:0] t; endclass"
       " typedef G#(5) e; typedef e T;",
       "T::t v; initial begin v = '1; $display(\"%0d\", v); end", "31\n"});
  constexpr Design kOfAClass[] = {
      {"class G #(int N = 2); typedef logic [N-1:0] t; endclass\n"
       "class O; typedef G#(5) T; endclass\n"
       "module top; typedef O::T T; T::t v;\n"
       "  initial begin v = '1; $display(\"%0d\", v); end\n"
       "endmodule\n",
       "31\n"},
      {"class G #(int N = 2); typedef logic [N:0] t; endclass\n"
       "class O; class G #(int N = 2); typedef logic [N-1:0] t; endclass\n"
       "  typedef G#(5) T; endclass\n"
       "module top; typedef O::T T; T::t v;\n"
       "  initial begin v = '1; $display(\"%0d\", v); end\n"
       "endmodule\n",
       "31\n"},
      {"package p; class G #(int N = 2); typedef logic [N-1:0] t; endclass\n"
       "  typedef G#(5) T; endpackage\n"
       "package q; class G #(int N = 2); typedef logic [N:0] t; endclass\n"
       "  typedef G#(5) T; endpackage\n"
       "module top; typedef p::T T; typedef q::T U; T::t v; U::t w;\n"
       "  initial begin v = '1; w = '1; $display(\"%0d %0d\", v, w); end\n"
       "endmodule\n",
       "31 63\n"},
  };
  ExpectOutputs(kOfAClass);
}

TEST(TypedefNamedLikeItsTypeSim, ATypeOperatorMatchesTheHiddenClass) {
  ExpectSameHoweverNamed(
      {"class C; int x; endclass typedef C e; typedef e T;",
       "T v; T u; initial $display(\"%0d %0d\", type(v) == type(u),"
       " type(T) == type(v));",
       "1 1\n"});
  constexpr Design kAgainstTheClass[] = {
      {"class C; int x; endclass class D; int x; endclass typedef C T;\n"
       "module top; typedef T T; T v;\n"
       "  initial $display(\"%0d %0d %0d\", type(T) == type(C),\n"
       "                   type(v) == type(C), type(T) == type(D));\n"
       "endmodule\n",
       "1 1 0\n"},
      {"class C; int x; endclass class D; int x; endclass typedef C T;\n"
       "module top; if (1) begin : g typedef T T; T v;\n"
       "  initial $display(\"%0d %0d %0d\", type(T) == type(C),\n"
       "                   type(v) == type(C), type(T) == type(D));\n"
       "end endmodule\n",
       "1 1 0\n"},
  };
  ExpectOutputs(kAgainstTheClass);
}

TEST(TypedefNamedLikeItsTypeSim, AClassNamesTheUnitsTypeOfEveryKind) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] t;\n"
       "class c; typedef t t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d %0d\", o.v, $bits(o.v)); end\n"
       "endmodule\n",
       "31 5\n"},
      {"typedef int t;\n"
       "class c; typedef t t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = -3; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "-3\n"},
      {"typedef struct { int a; int b; } t;\n"
       "class c; typedef t t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = '{1, 2}; $display(\"%0d %0d\", o.v.a, o.v.b);\n"
       "  end\nendmodule\n",
       "1 2\n"},
      {"typedef enum { A, B = 6 } t;\n"
       "class c; typedef t t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = B; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "6\n"},
      {"typedef string t;\n"
       "class c; typedef t t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = \"ab\"; $display(\"%s\", o.v); end\n"
       "endmodule\n",
       "ab\n"},
      {"typedef int t [2];\n"
       "class c; typedef t t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = '{3, 4};\n"
       "    $display(\"%0d %0d\", o.v[1], $size(o.v)); end\n"
       "endmodule\n",
       "4 2\n"},
      {"typedef int t [$];\n"
       "class c; typedef t t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v.push_back(3); o.v.push_back(4);\n"
       "    $display(\"%0d %0d\", o.v[1], o.v.size()); end\n"
       "endmodule\n",
       "4 2\n"},
      {"typedef mailbox #(int) t;\n"
       "class c; typedef t t; t v = new; endclass\n"
       "module top; c o = new; int n;\n"
       "  initial begin o.v.put(7); o.v.get(n); $display(\"%0d\", n); end\n"
       "endmodule\n",
       "7\n"},
      {"class held; int x = 9; endclass\n"
       "typedef weak_reference #(held) t;\n"
       "class c; typedef t t; t v; endclass\n"
       "module top; c o = new; held h = new; held got;\n"
       "  initial begin o.v = new(h); got = o.v.get(); $display(\"%0d\", "
       "got.x);\n"
       "  end\nendmodule\n",
       "9\n"},
      {"class t; int x = 3; endclass\n"
       "class c; typedef t t; t v = new; endclass\n"
       "module top; c o = new;\n"
       "  initial $display(\"%0d\", o.v.x);\n"
       "endmodule\n",
       "3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AMethodsLocalAndFormalHaveTheOuterType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] t;\n"
       "class c; typedef t t;\n"
       "  function int f(t x); t l; l = x; return l + $bits(t); endfunction\n"
       "endclass\n"
       "module top; c o = new;\n"
       "  initial $display(\"%0d\", o.f(255));\n"
       "endmodule\n",
       "36\n"},
      {"typedef int t [2];\n"
       "class c; typedef t t;\n"
       "  function int f(); t q [$]; q.push_back('{3, 4});\n"
       "    return $size(q[0]) * 10 + q[0][1]; endfunction\n"
       "endclass\n"
       "module top; c o = new;\n"
       "  initial $display(\"%0d\", o.f());\n"
       "endmodule\n",
       "24\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AClassNamesTheTypeOfTheClassAroundOrAboveIt) {
  const Design kDesigns[] = {
      {"class o; typedef logic [4:0] t;\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c in = new;\n"
       "endclass\n"
       "module top; o h = new;\n"
       "  initial begin h.in.v = '1; $display(\"%0d\", h.in.v); end\n"
       "endmodule\n",
       "31\n"},
      {"class b; typedef logic [4:0] t; endclass\n"
       "class c extends b; typedef t t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "31\n"},
      {"class o #(int n = 2); typedef logic [n-1:0] t;\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c in = new;\n"
       "endclass\n"
       "module top; o #(5) h = new;\n"
       "  initial begin h.in.v = '1; $display(\"%0d\", h.in.v); end\n"
       "endmodule\n",
       "31\n"},
      {"class o #(type t = int);\n"
       "  class c; typedef t t; t v; endclass\n"
       "  c in = new;\n"
       "endclass\n"
       "module top; o #(logic [4:0]) h = new;\n"
       "  initial begin h.in.v = '1; $display(\"%0d\", h.in.v); end\n"
       "endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, APackageNamesTheUnitsOrItsOwnType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] t;\n"
       "package p; typedef t t; endpackage\n"
       "module top; p::t v;\n"
       "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(p::t)); end\n"
       "endmodule\n",
       "31 5\n"},
      {"package p; typedef logic [4:0] t;\n"
       "  class c; typedef t t; t v; endclass\n"
       "endpackage\n"
       "module top; p::c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "31\n"},
      {"package q; typedef logic [4:0] t; endpackage\n"
       "package p; class c; typedef q::t t; t v; endclass endpackage\n"
       "module top; p::c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AGenerateBlockNamesTheOuterType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] t;\n"
       "module top; if (1) begin : g typedef t t; t v;\n"
       "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(t)); end end\n"
       "endmodule\n",
       "31 5\n"},
      {"module top; typedef logic [4:0] t;\n"
       "  for (genvar i = 0; i < 1; i++) begin : g typedef t t; t v;\n"
       "  initial begin v = '1; $display(\"%0d\", v); end end\n"
       "endmodule\n",
       "31\n"},
      {"module top; typedef logic [4:0] t;\n"
       "  case (1) 1: begin : g typedef t [1:0] t; t v;\n"
       "  initial begin v = '1; $display(\"%0d\", v); end end endcase\n"
       "endmodule\n",
       "1023\n"},
      {"module sub #(parameter type t = int); if (1) begin : g typedef t t;\n"
       "  t v; initial begin v = '1; $display(\"%0d\", v); end end endmodule\n"
       "module top; sub #(logic [4:0]) s(); endmodule\n",
       "31\n"},
      {"typedef int t [2];\n"
       "module top; if (1) begin : g typedef t t [3]; t v;\n"
       "  initial begin v[2][1] = 5;\n"
       "    $display(\"%0d %0d\", v[2][1], $size(v)); end end\n"
       "endmodule\n",
       "5 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AGenerateBlockNamesATypeFromElsewhere) {
  const Design kDesigns[] = {
      {"package p; typedef logic [4:0] V; endpackage\n"
       "module top; typedef p::V T;\n"
       "  if (1) begin : g typedef T T; T v;\n"
       "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(T)); end end\n"
       "endmodule\n",
       "31 5\n"},
      {"package p; typedef struct packed {logic [2:0] a; logic b;} S;\n"
       "endpackage\n"
       "module top; typedef p::S T;\n"
       "  if (1) begin : g typedef T T; T v;\n"
       "  initial begin v = '1; v.b = 0;\n"
       "    $display(\"%0d %0d %0d\", v, v.a, $bits(T)); end end\n"
       "endmodule\n",
       "14 7 4\n"},
      {"module top;\n"
       "  class D; typedef logic [4:0] V;\n"
       "    typedef struct packed {logic [2:0] a; logic b;} S; endclass\n"
       "  typedef D::V T; typedef D::S U;\n"
       "  if (1) begin : g typedef T T; T v; typedef U U; U w;\n"
       "  initial begin v = '1; w = '1; w.b = 0;\n"
       "    $display(\"%0d %0d %0d %0d %0d\", v, $bits(T), w, w.a, $bits(U));\n"
       "  end end\n"
       "endmodule\n",
       "31 5 14 7 4\n"},
      {"typedef logic [4:0] U;\n"
       "module top; typedef logic [2:0] T;\n"
       "  if (1) begin : g typedef struct packed {T a; U b;} T; T v;\n"
       "  initial begin v = '1; v.b = 9;\n"
       "    $display(\"%0d %0d %0d\", v.a, v.b, $bits(v)); end end\n"
       "endmodule\n",
       "7 9 8\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, ABlockNamesTheTypeParameterAroundIt) {
  const Design kDesigns[] = {
      {"module top; localparam type T = logic [4:0];\n"
       "  if (1) begin : g typedef T T; T v;\n"
       "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(T)); end end\n"
       "endmodule\n",
       "31 5\n"},
      {"module m #(parameter type T = logic [4:0]);\n"
       "  if (1) begin : g typedef T T; T v;\n"
       "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(T)); end end\n"
       "endmodule\n"
       "module top; m #(byte) b(); endmodule\n",
       "-1 8\n"},
      {"module m #(parameter type T = logic [4:0]);\n"
       "  initial begin : b typedef T T; T v; v = '1;\n"
       "    $display(\"%0d %0d\", v, $bits(T)); end\n"
       "endmodule\n"
       "module top; m #(shortint) c(); endmodule\n",
       "-1 16\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AModuleNamesTheUnitsArray) {
  const Design kDesigns[] = {
      {"typedef int t [2];\n"
       "module top; typedef t t; parameter t p = '{3, 4};\n"
       "  initial $display(\"%0d\", p[1]);\n"
       "endmodule\n",
       "4\n"},
      {"typedef int t [2];\n"
       "module top; typedef t t [3]; t v;\n"
       "  initial begin v[2][1] = 5;\n"
       "    $display(\"%0d %0d\", v[2][1], $size(v)); end\n"
       "endmodule\n",
       "5 3\n"},
      {"typedef logic [3:0] t;\n"
       "module top; typedef t t; let f(t x) = x;\n"
       "  initial $display(\"%0d\", f(255));\n"
       "endmodule\n",
       "15\n"},
      {"typedef enum { A, B } t;\n"
       "module top; typedef t t; t v; $unit::t w;\n"
       "  initial begin v = B; w = v; v = w; $display(\"%0d\", v); end\n"
       "endmodule\n",
       "1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AClassInAModuleNamesTheModulesType) {
  const Design kDesigns[] = {
      {"module top; typedef logic [4:0] t;\n"
       "  class c; typedef t t; t v; endclass c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "31\n"},
      {"module top; typedef int t [2];\n"
       "  class c; typedef t t [3]; t v; endclass c o = new;\n"
       "  initial begin o.v[2][1] = 5;\n"
       "    $display(\"%0d %0d\", o.v[2][1], $size(o.v)); end\n"
       "endmodule\n",
       "5 3\n"},
      {"module top; class t; int x = 6; endclass\n"
       "  class c; typedef t t; t v = new; endclass c o = new;\n"
       "  initial $display(\"%0d\", o.v.x);\n"
       "endmodule\n",
       "6\n"},
      {"module sub #(parameter type t = int);\n"
       "  class c; typedef t t; t v; endclass c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n"
       "module top; sub #(logic [4:0]) s(); endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, ATypeParametersDefaultNamesTheOuterType) {
  const Design kDesigns[] = {
      {"typedef int t;\n"
       "class c #(type t = t); t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = -3; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "-3\n"},
      {"class held; int x = 9; endclass\n"
       "typedef weak_reference #(held) t;\n"
       "class c #(type t = t); t v; endclass\n"
       "module top; c o = new; held h = new; held got;\n"
       "  initial begin o.v = new(h); got = o.v.get(); $display(\"%0d\", "
       "got.x);\n"
       "  end\nendmodule\n",
       "9\n"},
      {"module top; typedef logic [4:0] t;\n"
       "  class c #(type t = t); t v; endclass c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] t;\n"
       "class c #(type t = t); typedef t u; u v; endclass\n"
       "module top; c #() o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, ATypedefOfATypedefNamesTheHiddenType) {
  const Design kDesigns[] = {
      {"typedef logic [2:0] a; typedef a b;\n"
       "class c; typedef b a; a v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "7\n"},
      {"typedef logic [2:0] a; typedef a b;\n"
       "module top; typedef b [1:0] a; a v; b w;\n"
       "  initial begin v = '1; w = '1; $display(\"%0d %0d\", v, w); end\n"
       "endmodule\n",
       "63 7\n"},
      {"module top; typedef logic [2:0] a; typedef a b;\n"
       "  if (1) begin : g typedef b a; a v;\n"
       "  initial begin v = '1; $display(\"%0d\", v); end end\n"
       "endmodule\n",
       "7\n"},
      {"module top; typedef logic [2:0] a; typedef a b;\n"
       "  initial begin : k typedef b a; a v; v = '1; $display(\"%0d\", v); "
       "end\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AStructuresMemberHasTheHiddenType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] t;\n"
       "module top; typedef struct { t a; logic b; } t; t v;\n"
       "  initial begin v.a = '1; $display(\"%0d %0d\", v.a, $bits(v)); end\n"
       "endmodule\n",
       "31 6\n"},
      {"typedef logic [4:0] t;\n"
       "package p; typedef struct packed { t a; logic b; } t; endpackage\n"
       "module top; p::t v;\n"
       "  initial begin v = '1; $display(\"%0d %0d\", v, v.a); end\n"
       "endmodule\n",
       "63 31\n"},
      {"module top; typedef logic [4:0] t;\n"
       "  if (1) begin : g\n"
       "  typedef struct { struct { t a; } n; logic b; } t; t v;\n"
       "  initial begin v.n.a = '1; $display(\"%0d %0d\", v.n.a, $bits(v));\n"
       "  end end\nendmodule\n",
       "31 6\n"},
      {"module top; typedef logic [4:0] t;\n"
       "  if (1) begin : g typedef struct packed { t a; logic b; } t; t v;\n"
       "  initial begin v = '1; $display(\"%0d %0d\", v, v.a); end end\n"
       "endmodule\n",
       "63 31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, ATypeArgumentAndAnElementHaveTheHiddenType) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] t;\n"
       "class h #(type u = int); u w; endclass\n"
       "class c; typedef h #(t) t; t v = new; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v.w = '1; $display(\"%0d\", o.v.w); end\n"
       "endmodule\n",
       "31\n"},
      {"class h #(type u = int); u w; endclass\n"
       "module top; typedef logic [4:0] t;\n"
       "  class c; typedef h #(.u(t)) t; t v = new; endclass c o = new;\n"
       "  initial begin o.v.w = '1; $display(\"%0d\", o.v.w); end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] t;\n"
       "class c; typedef t t [$]; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v.push_back('1); $display(\"%0d\", o.v[0]); end\n"
       "endmodule\n",
       "31\n"},
      {"typedef logic [4:0] t;\n"
       "class c; typedef type(t) t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AnEnumerationHasTheHiddenBase) {
  const Design kDesigns[] = {
      {"typedef logic [4:0] t;\n"
       "package p; typedef enum t { A, B } t; endpackage\n"
       "module top; p::t v;\n"
       "  initial begin v = p::B; $display(\"%0d\", v); end\n"
       "endmodule\n",
       "1\n"},
      {"typedef logic signed [4:0] t;\n"
       "module top; typedef enum t { A = -1, B } t; t v;\n"
       "  initial begin v = A;\n"
       "    $display(\"%0d %0d %b\", v, $bits(v), v < 0); end\n"
       "endmodule\n",
       "-1 5 1\n"},
      {"typedef logic [4:0] t;\n"
       "class c; typedef enum t { A, B } t; t v; endclass\n"
       "module top; c o = new;\n"
       "  initial begin $display(\"%0d\", o.v === 'x); o.v = c::B;\n"
       "    $display(\"%0d %0d\", o.v, $bits(o.v)); end\n"
       "endmodule\n",
       "1\n1 5\n"},
      {"module top; typedef bit [4:0] t;\n"
       "  if (1) begin : g typedef enum t { A, B } t; t v;\n"
       "  initial begin $display(\"%0d\", v); v = B;\n"
       "    $display(\"%0d %0d\", v, $bits(v)); end end\n"
       "endmodule\n",
       "0\n1 5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, TheOuterTypesOwnNamesKeepTheirMeaning) {
  const Design kDesigns[] = {
      {"module top; typedef logic [4:0] a; typedef struct { a m; } t;\n"
       "  if (1) begin : g typedef int a; typedef t t; t v;\n"
       "  initial begin v.m = '1; $display(\"%0d\", v.m); end end\n"
       "endmodule\n",
       "31\n"},
      {"module top; typedef logic [4:0] a; typedef struct { a m; } t;\n"
       "  class c; typedef int a; typedef t t; t v; endclass c o = new;\n"
       "  initial begin o.v.m = '1; $display(\"%0d\", o.v.m); end\n"
       "endmodule\n",
       "31\n"},
      {"module top; typedef logic [4:0] a; typedef a [1:0] t;\n"
       "  class c; typedef int a; typedef t t; t v; endclass c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "1023\n"},
      {"class h #(type u = int); u w; endclass\n"
       "module top; typedef logic [4:0] a; typedef h #(a) t;\n"
       "  class c; typedef int a; typedef t t; t v = new; endclass\n"
       "  c o = new;\n"
       "  initial begin o.v.w = '1; $display(\"%0d\", o.v.w); end\n"
       "endmodule\n",
       "31\n"},
      {"module top; typedef logic [4:0] t;\n"
       "  class k; typedef t u; endclass\n"
       "  class c; typedef k::u t; t v; endclass c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "31\n"},
      {"module top; typedef logic [4:0] t;\n"
       "  class k #(int n = 2); typedef t u; endclass\n"
       "  class c; typedef k#(3)::u t; t v; endclass c o = new;\n"
       "  initial begin o.v = '1; $display(\"%0d\", o.v); end\n"
       "endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AStructuresOtherMembersKeepTheirTypes) {
  const Design kDesigns[] = {
      {"module top; typedef logic [4:0] t;\n"
       "  if (1) begin : g\n"
       "  typedef struct { t a; union { int x; int y; } b;\n"
       "    enum { A, B } c; type(int) d; } t; t v;\n"
       "  initial begin v.a = '1; v.b.x = 3; v.c = B; v.d = -9;\n"
       "    $display(\"%0d %0d %0d %0d\", v.a, v.b.y, v.c, v.d); end end\n"
       "endmodule\n",
       "31 3 1 -9\n"},
      {"typedef logic [4:0] t;\n"
       "module top; typedef struct { type(t) a; int b; } t; t v;\n"
       "  initial begin v.a = '1; v.b = -9;\n"
       "    $display(\"%0d %0d\", v.a, v.b); end\n"
       "endmodule\n",
       "31 -9\n"},
      {"class h #(type u = int); int k = 4; endclass\n"
       "typedef struct t; typedef struct { h #(t) n; int a; } t;\n"
       "module top; t v;\n"
       "  initial begin v.a = 5; v.n = new;\n"
       "    $display(\"%0d %0d\", v.a, v.n.k); end\n"
       "endmodule\n",
       "5 4\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim, AnUnusedTypedefOfAHiddenParameterIsAccepted) {
  const Design kDesigns[] = {
      {"module sub #(parameter type t = int);\n"
       "  if (1) begin : g typedef t [1:0] t; end\n"
       "  initial $display(\"%0d\", $bits(t));\n"
       "endmodule\n"
       "module top; sub #(logic [4:0]) s(); endmodule\n",
       "5\n"},
      {"module sub #(parameter type t = int);\n"
       "  if (1) begin : g typedef struct { t a; int b; } t; end\n"
       "  initial $display(\"%0d\", $bits(t));\n"
       "endmodule\n"
       "module top; sub #(logic [4:0]) s(); endmodule\n",
       "5\n"},
      {"class o #(type t = int);\n"
       "  class c; typedef t t [2]; int k = 7; endclass\n"
       "  c in = new;\n"
       "endclass\n"
       "module top; o #(logic [4:0]) h = new;\n"
       "  initial $display(\"%0d\", h.in.k);\n"
       "endmodule\n",
       "7\n"},
      {"module top; if (1) begin : g typedef int t; t v = 3;\n"
       "  initial begin : k typedef t t; t w; w = v; $display(\"%0d\", w); "
       "end end\n"
       "endmodule\n",
       "3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefNamedLikeItsTypeSim,
     AnInterfaceBasedTypedefKeepsTheInterfacesType) {
  const Design kDesigns[] = {
      {"interface i; typedef logic [4:0] t; endinterface\n"
       "typedef int t;\n"
       "module sub(i p); typedef p.t t; t v;\n"
       "  initial begin v = '1; $display(\"%0d\", v); end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "31\n"},
      {"interface i; typedef logic [4:0] t; endinterface\n"
       "module sub(i p); typedef p.t t; if (1) begin : g typedef t t; t v;\n"
       "  initial begin v = '1; $display(\"%0d\", v); end end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
