#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string SeventyTypedefs() {
  std::string chain = " typedef e t0;";
  for (int i = 1; i < 69; ++i) {
    chain += " typedef t";
    chain += std::to_string(i - 1);
    chain += " t";
    chain += std::to_string(i);
    chain += ";";
  }
  chain += " typedef t68 T;\n";
  return chain;
}

struct DistantDesign {
  std::string_view before;
  std::string_view after;
  std::string_view output;
};

void ExpectOutputs(std::span<const DistantDesign> designs) {
  const std::string kTypedefs = SeventyTypedefs();
  for (const DistantDesign& design : designs) {
    std::string source(design.before);
    source += kTypedefs;
    source += design.after;
    SCOPED_TRACE(source);
    SimFixture f;
    EXPECT_EQ(RunCapture(source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(TypeBehindManyTypedefsSim, AStructuresMembersAreReached) {
  constexpr DistantDesign kDesigns[] = {
      {"typedef struct packed {logic [3:0] a; logic b;} e;",
       "module top; T v; initial begin v.a = 4'hF; v.b = 0;"
       " $display(\"%0d %b\", v.a, v); end endmodule\n",
       "15 11110\n"},
      {"typedef struct packed {logic [3:0] a; logic b;} e;",
       "module sub(input T p); initial #1 $display(\"%0d\", p.a); endmodule\n"
       "module top; T v = 5'b10101; sub u(v); endmodule\n",
       "10\n"},
      {"typedef struct {int a; int b;} e;",
       "module top; T v; initial begin v = '{b: 6, a: 5};"
       " $display(\"%p\", v); end endmodule\n",
       "'{a:5, b:6}\n"},
      {"typedef struct {int q [$];} e;",
       "module top; T v; initial begin v.q = {v.q, 1, 2};"
       " $display(\"%0d\", v.q.size()); end endmodule\n",
       "2\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeBehindManyTypedefsSim, AnArraysElementsAndBoundsAreReached) {
  constexpr DistantDesign kDesigns[] = {
      {"typedef int e [2];",
       "module top; parameter T p = '{4, 5};"
       " initial $display(\"%0d %0d\", p[1], $size(p)); endmodule\n",
       "5 2\n"},
      {"typedef logic [7:4][2:0] e;",
       "module top; localparam int L = $left(T);"
       " localparam int D = $size(T, 2);"
       " initial $display(\"%0d %0d\", L, D); endmodule\n",
       "7 3\n"},
      {"typedef logic [7:4][2:0] e;",
       "module top; if ($left(T) == 7) begin : g initial $display(\"yes\");"
       " end else begin : h initial $display(\"no\"); end endmodule\n",
       "yes\n"},
      {"typedef int e;",
       "module top; T a [2]; int b [2]; initial begin b = '{1, 2}; a = b;"
       " $display(\"%0d\", a[1]); end endmodule\n",
       "2\n"},
      {"typedef int e;",
       "module top; int b [2] = '{3, 4};"
       " task t(T a [2]); $display(\"%0d\", a[1]); endtask"
       " initial t(b); endmodule\n",
       "4\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeBehindManyTypedefsSim, ItsWidthIsTakenWhereverItIsNamed) {
  constexpr DistantDesign kDesigns[] = {
      {"typedef logic [4:0] e;",
       "module top; wire T w; assign w = '1;"
       " initial #1 $display(\"%0d\", w); endmodule\n",
       "31\n"},
      {"typedef logic [4:0] e;",
       "module top; let f(T x) = x; initial $display(\"%0d\", f(8'hFF));"
       " endmodule\n",
       "31\n"},
      {"typedef bit e;",
       "module top; T a; bit b; int ok; initial begin"
       " ok = std::randomize(a, b) with {unique {a, b};};"
       " $display(\"%0d %0d\", ok, a != b); end endmodule\n",
       "1 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeBehindManyTypedefsSim, ItsBitsAreStreamed) {
  constexpr DistantDesign kDesigns[] = {
      {"typedef struct {int a; int b;} e;",
       "module top; T s; typedef byte b8 [8]; b8 b; initial begin s.a = 1;"
       " s.b = 2; b = b8'(s); $display(\"%0d %0d\", b[3], b[7]);"
       " end endmodule\n",
       "1 2\n"},
      {"typedef struct {int a; int b;} e;",
       "module top; T s; logic [63:0] v; initial begin s.a = 1; s.b = 2;"
       " v = {>>{s}}; $display(\"%h\", v); end endmodule\n",
       "0000000100000002\n"},
      {"typedef shortint e [];",
       "module top; e q; initial begin q = T'(32'h00010203);"
       " $display(\"%0d %0h\", q.size(), q[1]); end endmodule\n",
       "2 203\n"},
      {"typedef string e;",
       "module top; string s; initial begin s = T'(24'h616263);"
       " $display(\"%s %0d\", s, s.len()); end endmodule\n",
       "abc 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeBehindManyTypedefsSim, ACastOfTooManyBitsForItsElementsIsReported) {
  const std::string kSource =
      "typedef shortint e [];" + SeventyTypedefs() +
      "module top; e q; initial q = T'(24'h010203); endmodule\n";
  SimFixture f;
  RunCapture(kSource, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bit-stream cast to 'T': the 24-bit source is no "
                            "whole number of its 16-bit elements",
                            2, "6.24.3"));
}

TEST(TypeBehindManyTypedefsSim, TypeReferencesMatchItsEnd) {
  constexpr DistantDesign kDesigns[] = {
      {"typedef int e;",
       "module top; T v; initial $display(\"%0d %0d %0d\","
       " type(v) == type(int), type(T) == type(int), type(v) == type(byte));"
       " endmodule\n",
       "1 1 0\n"},
      {"typedef struct packed {logic [3:0] a; logic b;} e;",
       "module top; T v; var type(v) w; initial begin w = 5'b11110;"
       " $display(\"%0d\", w.a); end endmodule\n",
       "15\n"},
      {"typedef struct {int a; int b;} e;",
       "module top; T v; var type(v.a) w;"
       " initial $display(\"%0d\", $bits(w)); endmodule\n",
       "32\n"},
      {"typedef struct {int a;} e; typedef struct {int a;} f;",
       "module top; T v; e w; f x; initial $display(\"%0d %0d\","
       " type(v) == type(w), type(v) == type(x)); endmodule\n",
       "1 0\n"},
      {"class C; int x; endclass class D; int x; endclass typedef C e;",
       "module top; T v; T u; C c; D d; initial $display(\"%0d %0d %0d %0d\","
       " type(v) == type(u), type(v) == type(c), type(T) == type(C),"
       " type(v) == type(d)); endmodule\n",
       "1 1 1 0\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeBehindManyTypedefsSim, AClassIsReachedBeforeTheScopeOperator) {
  constexpr DistantDesign kDesigns[] = {
      {"class C; localparam int P = 5; endclass typedef C e;",
       "module top; initial $display(\"%0d\", T::P); endmodule\n", "5\n"},
      {"class R; static function real res(input real d []); res = 7.5;"
       " endfunction endclass typedef R e;",
       "module top; nettype real n with T::res; n w; assign w = 1.0;"
       " initial #1 $display(\"%g\", w); endmodule\n",
       "7.5\n"},
      {"class C #(int N = 2); typedef logic [N-1:0] t; endclass"
       " typedef C#(5) e;",
       "module top; T::t v; t0::t w; t6::t x; t7::t y; C#(5)::t z;"
       " initial begin v = '1; w = '1; x = '1; y = '1; z = '1;"
       " $display(\"%0d %0d %0d %0d %0d\", v, w, x, y, z); end endmodule\n",
       "31 31 31 31 31\n"},
      {"class C #(int N = 2); typedef logic [N-1:0] t; endclass"
       " typedef C#(5) e;",
       "module top; typedef T::t u; u v; initial begin v = '1;"
       " $display(\"%0d\", v); end endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeBehindManyTypedefsSim, AClassNamesItThroughItsOwnTypedefs) {
  constexpr DistantDesign kDesigns[] = {
      {"class K; typedef logic [4:0] e;",
       "T v = '1; endclass module top; K k = new;"
       " initial $display(\"%0d %0d\", k.v, $bits(k.v)); endmodule\n",
       "31 5\n"},
      {"class K; typedef bit [3:0] e;",
       "T v; endclass module top; K k = new;"
       " initial $display(\"%b\", k.v); endmodule\n",
       "0000\n"},
      {"class K; typedef enum {A, B = 6} e;",
       "T v = B; endclass module top; K k = new;"
       " initial $display(\"%s %0d\", k.v.name(), k.v); endmodule\n",
       "B 6\n"},
      {"class I; int x = 8; endclass class K; typedef I e;",
       "T v = new; endclass module top; K k = new;"
       " initial $display(\"%0d\", k.v.x); endmodule\n",
       "8\n"},
      {"class K; typedef logic [4:0] e;",
       "class N; T v = '1; endclass endclass module top; K::N n = new;"
       " initial $display(\"%0d\", n.v); endmodule\n",
       "31\n"},
      {"class K; typedef logic [4:0] e;",
       "function int f(T x); T l; l = x; return l; endfunction endclass"
       " module top; K k = new; initial $display(\"%0d\", k.f(8'hFF));"
       " endmodule\n",
       "31\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeBehindManyTypedefsSim, ASpecializationNamesItThroughItsOwnTypedefs) {
  constexpr DistantDesign kDesigns[] = {
      {"class K #(int N = 2); typedef logic [N-1:0] e;",
       "endclass module top; K#(5)::T v; initial begin v = '1;"
       " $display(\"%0d\", v); end endmodule\n",
       "31\n"},
      {"class K #(int N = 2); typedef logic [N-1:0] e;",
       "endclass module top; typedef K#(5)::T w; w v; initial begin v = '1;"
       " $display(\"%0d\", v); end endmodule\n",
       "31\n"},
      {"class K #(int N = 2); typedef logic [N-1:0] e;",
       "endclass module top; var type(K#(5)::T) v; initial begin v = '1;"
       " $display(\"%0d\", v); end endmodule\n",
       "31\n"},
      {"class K #(int N = 2); typedef logic [N-1:0] e;",
       "T v = '1; endclass module top; K#(5) k = new; K#() d = new;"
       " initial $display(\"%0d %0d\", k.v, d.v); endmodule\n",
       "31 3\n"},
      {"class K #(type P = int); typedef P e;",
       "function int f(); T l; l = '1; return l; endfunction endclass"
       " module top; K#(logic [4:0]) k = new; K#(logic [2:0]) d = new;"
       " initial $display(\"%0d %0d\", k.f(), d.f()); endmodule\n",
       "31 7\n"},
  };
  ExpectOutputs(kDesigns);
}

struct EndedSearch {
  std::string_view source;
  std::string_view output;
};

void ExpectEnds(std::span<const EndedSearch> searches) {
  for (const EndedSearch& search : searches) {
    SCOPED_TRACE(search.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string(search.source), f), search.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(TypeBehindManyTypedefsSim, AnInterfacesTypeOfTheTypedefsNameIsTaken) {
  constexpr EndedSearch kSearches[] = {
      {"interface i; typedef logic [4:0] t; endinterface\n"
       "module sub(i p); typedef p.t t; t v; let f(t x) = x;\n"
       "  initial begin v = '1; $display(\"%0d %0d\", v, f(v)); end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "31 31\n"},
      {"interface i; typedef struct {int a; int b;} t; endinterface\n"
       "module sub(i p); typedef p.t t; t v;\n"
       "  initial begin v = '{b: 6, a: 5}; $display(\"%0d %0d\", v.a, v.b);\n"
       "  end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "5 6\n"},
      {"interface i; class C; int x = 3; endclass typedef C t; endinterface\n"
       "module sub(i p); typedef p.t t; t v = new;\n"
       "  initial $display(\"%0d\", v.x);\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "3\n"},
  };
  ExpectEnds(kSearches);
}

TEST(TypeBehindManyTypedefsSim, ATypeParameterOfTheTypedefsNameIsTaken) {
  constexpr EndedSearch kSearches[] = {
      {"module sub #(parameter type t = int);\n"
       "  if (1) begin : g\n"
       "    typedef t [1:0] t;\n"
       "    let f(t x) = x;\n"
       "    t i;\n"
       "    initial begin i = 1; $display(\"%0d\", f(i)); end\n"
       "  end\n"
       "endmodule\n"
       "module top; sub #(logic [4:0]) s(); endmodule\n",
       "1\n"},
      {"module sub #(parameter type t = int);\n"
       "  class c #(int n = 1);\n"
       "    typedef t t [$];\n"
       "  endclass\n"
       "  c#(2)::t v;\n"
       "  initial $display(\"%0d\", v.size());\n"
       "endmodule\n"
       "module top; sub #(logic [4:0]) s(); endmodule\n",
       "0\n"},
  };
  ExpectEnds(kSearches);
}

}  // namespace
