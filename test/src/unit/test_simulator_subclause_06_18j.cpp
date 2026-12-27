#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct TakenType {
  std::string_view ahead = "";
  std::string_view header = "";
  std::string_view declared;
  std::string_view port = "i p";
  std::string_view own;
  std::string_view run;
  std::string_view held = "i held();";
  std::string_view output;
};

constexpr std::string_view kTake = "typedef p.t w; w v;";

constexpr std::string_view kFill =
    "v = '1; $display(\"%0d %0d\", v, $bits(w));";

constexpr std::string_view kPair =
    "class K #(type T = int, int W = 3); T x; logic [W-1:0] y; endclass";

constexpr std::string_view kFillObject =
    "v = new; v.x = '1; v.y = '1; $display(\"%0d %0d\", v.x, v.y);";

std::string DesignOf(const TakenType& taken) {
  std::string source(taken.ahead);
  source.append("\ninterface i").append(taken.header).append("; ");
  source.append(taken.declared).append(" endinterface\nmodule sub(");
  source.append(taken.port).append("); ").append(taken.own);
  source.append("\n  initial begin ").append(taken.run);
  source.append(" end\nendmodule\nmodule top; ").append(taken.held);
  source.append(" sub s(held); endmodule\n");
  return source;
}

void ExpectTaken(std::span<const TakenType> types) {
  for (const TakenType& taken : types) {
    const std::string kSource = DesignOf(taken);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), taken.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(InterfaceTypeOperandSim, TheOtherArgumentsOfAClassStayAsWritten) {
  constexpr TakenType kTypes[] = {
      {.ahead = kPair,
       .declared = "typedef logic [6:0] u; typedef K #(.T(u), .W()) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 7\n"},
      {.ahead = kPair,
       .declared = "typedef logic [6:0] u; typedef struct {K #(.T(), .W(4)) c; "
                   "u a;} t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = "v.c = new; v.c.x = 200; v.c.y = '1; v.a = '1; $display(\"%0d "
              "%0d %0d\", v.c.x, v.c.y, v.a);",
       .output = "200 15 127\n"},
      {.ahead = kPair,
       .declared = "typedef logic [6:0] u; typedef K #(u, 2 + 2) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 15\n"},
      {.ahead =
           "class R #(type T = int, real F = 1.0); T x; real f = F; endclass ",
       .declared = "typedef logic [6:0] u; typedef R #(u, 2.5) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = "v = new; v.x = '1; $display(\"%0d %0.2f\", v.x, v.f);",
       .output = "127 2.50\n"},
      {.ahead = "class S #(type T = int, string N = \"a\"); T x; string f = N; "
                "endclass ",
       .declared = "typedef logic [6:0] u; typedef S #(u, \"bc\") t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = "v = new; v.x = '1; $display(\"%0d %s\", v.x, v.f);",
       .output = "127 bc\n"},
      {.ahead = "class V #(int W = 1); logic [W-1:0] x; endclass ",
       .declared =
           "typedef logic [6:0] u; typedef struct {V #(2 + 2) c; u a;} t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = "v.a = '1; v.c = new; v.c.x = '1; $display(\"%0d %0d\", v.a, "
              "v.c.x);",
       .output = "127 15\n"},
      {.ahead = "class K #(type T = int, int W = 3); T x; logic [W-1:0] y; "
                "endclass localparam int N = 6; ",
       .declared = "typedef logic [6:0] u; typedef K #(u, N) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 63\n"},
      {.ahead = "class K #(type T = int, int W = 3); T x; logic [W-1:0] y; "
                "endclass class C; endclass ",
       .declared =
           "typedef logic [6:0] u; localparam int C = 4; typedef K #(u, C) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = "v = new; v.x = '1; $display(\"%0d\", v.x);",
       .output = "127\n"},
      {.ahead = kPair,
       .declared = "typedef logic [6:0] u; typedef K #(.W(4), .T(u)) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 15\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, AClassArgumentMayBeATypeOperator) {
  constexpr TakenType kTypes[] = {
      {.ahead = kPair,
       .declared = "typedef logic [6:0] u; typedef K #(type(u)) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 7\n"},
      {.ahead = kPair,
       .declared = "logic [6:0] r; typedef K #(type(r)) t;",
       .own = "logic [1:0] r; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 7\n"},
      {.ahead = kPair,
       .declared = "logic [6:0] r; typedef K #(type(r + 1)) t;",
       .own = kTake,
       .run = "v = new; v.x = 200; v.y = '1; $display(\"%0d %0d\", v.x, v.y);",
       .output = "200 7\n"},
      {.ahead = kPair,
       .declared = "logic [6:0] r; typedef K #(type({r, r})) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "16383 7\n"},
      {.ahead = "class K #(type T = int); T x; endclass ",
       .declared = "typedef K #(type(logic [6:0])) t;",
       .own = kTake,
       .run = "v = new; v.x = '1; $display(\"%0d %0d\", v.x, $bits(v.x));",
       .output = "127 7\n"},
      {.ahead = kPair,
       .declared = "typedef logic [6:0] u; typedef K #(.W(4), .T(type(u))) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 15\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, AClassArgumentMayBeAnArray) {
  constexpr TakenType kTypes[] = {
      {.ahead = kPair,
       .declared = "typedef logic [3:0] n; typedef n d [2]; typedef K #(d) t;",
       .own = "typedef logic n; typedef p.t w; w v;",
       .run =
           "v = new; v.x[1] = 9; v.y = '1; $display(\"%0d %0d\", v.x[1], v.y);",
       .output = "9 7\n"},
      {.ahead = kPair,
       .declared = "typedef logic [3:0] n; typedef n d [2]; typedef struct {K "
                   "#(d) c; int k;} t;",
       .own = "typedef logic n; typedef p.t w; w v;",
       .run = "v.c = new; v.c.x[1] = 9; v.k = 5; $display(\"%0d %0d\", "
              "v.c.x[1], v.k);",
       .output = "9 5\n"},
      {.ahead = kPair,
       .declared =
           "typedef logic [3:0] n; typedef n d [2]; typedef K #(K #(d)) t;",
       .own = "typedef logic n; typedef p.t w; w v;",
       .run = "v = new; v.x = new; v.x.x[1] = 9; $display(\"%0d\", v.x.x[1]);",
       .output = "9\n"},
      {.ahead = kPair,
       .declared = "logic [3:0] r [2]; typedef K #(type(r)) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run =
           "v = new; v.x[1] = 9; v.y = '1; $display(\"%0d %0d\", v.x[1], v.y);",
       .output = "9 7\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, AnIndexTypeMayBeATypeOperator) {
  constexpr TakenType kTypes[] = {
      {.declared = "typedef logic [3:0] n; typedef int t [type(n)];",
       .own = kTake,
       .run = "v[4'd9] = 3; v[4'd1] = 5; $display(\"%0d %0d %0d %0d\", "
              "v.exists(4'd9), v.exists(4'd1), v.exists(4'd5), v.num());",
       .output = "1 1 0 2\n"},
      {.declared = "typedef logic [3:0] n; typedef int t [type(n)];",
       .own = "typedef logic [1:0] n; typedef p.t w; w v;",
       .run = "v[4'd9] = 3; v[4'd1] = 5; $display(\"%0d %0d %0d %0d\", "
              "v.exists(4'd9), v.exists(4'd1), v.exists(4'd5), v.num());",
       .output = "1 1 0 2\n"},
      {.declared = "logic [3:0] r; typedef int t [type(r)];",
       .own = kTake,
       .run = "v[4'd9] = 3; v[4'd1] = 5; $display(\"%0d %0d %0d %0d\", "
              "v.exists(4'd9), v.exists(4'd1), v.exists(4'd5), v.num());",
       .output = "1 1 0 2\n"},
      {.declared = "logic [3:0] r; typedef int t [type(r)];",
       .own = "logic [1:0] r; typedef p.t w; w v;",
       .run = "v[4'd9] = 3; v[4'd1] = 5; $display(\"%0d %0d %0d %0d\", "
              "v.exists(4'd9), v.exists(4'd1), v.exists(4'd5), v.num());",
       .output = "1 1 0 2\n"},
      {.declared = "logic [3:0] r; typedef int t [type(r + 1)];",
       .own = kTake,
       .run = "v[20] = 3; v[4] = 5; $display(\"%0d %0d %0d\", v.exists(20), "
              "v.exists(4), v.num());",
       .output = "1 1 2\n"},
      {.declared = "logic [3:0] r; typedef int t [type({r, r})];",
       .own = "logic r; typedef p.t w; w v;",
       .run = "v[8'd20] = 3; v[8'd4] = 5; $display(\"%0d %0d %0d\", "
              "v.exists(8'd20), v.exists(8'd4), v.num());",
       .output = "1 1 2\n"},
      {.declared =
           "typedef logic [3:0] n; typedef struct {int m [type(n)]; int k;} t;",
       .own = "typedef logic [1:0] n; typedef p.t w; w v;",
       .run = "v.m[4'd9] = 3; v.m[4'd1] = 5; v.k = 7; $display(\"%0d %0d\", "
              "v.m.num(), v.k);",
       .output = "2 7\n"},
      {.ahead = "class K #(type T = int); T x; endclass ",
       .declared = "typedef logic [6:0] u; typedef int t [K #(u)];",
       .own =
           "typedef logic [1:0] u; K #(logic [6:0]) a, b; typedef p.t w; w v;",
       .run = "a = new; b = new; v[a] = 3; v[b] = 5; $display(\"%0d %0d %0d\", "
              "v.num(), v[a], v[b]);",
       .output = "2 3 5\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, AnOperandNamesTheInterfacesValues) {
  constexpr TakenType kTypes[] = {
      {.declared = "logic [6:0] r; typedef type({r, r}) t;",
       .own = kTake,
       .run = kFill,
       .output = "16383 14\n"},
      {.declared = "logic [6:0] r; typedef type({r, r}) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "16383 14\n"},
      {.declared = "typedef logic [6:0] u; u r; typedef type({r, r}) t;",
       .own = "typedef logic [1:0] u; logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "16383 14\n"},
      {.declared = "logic [2:0][3:0] r; typedef type(r[0]) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "15 4\n"},
      {.declared = "logic [6:0] r [2]; typedef type(r[0]) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "logic [6:0] r [2][3]; typedef type(r[0]) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = "v[2] = '1; $display(\"%0d %0d\", v[2], $bits(w));",
       .output = "127 21\n"},
      {.declared =
           "struct packed {logic [6:0] a; logic b;} r; typedef type(r.a) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "logic [6:0] r; typedef struct {type({r}) m; int k;} t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = "v.m = '1; v.k = 5; $display(\"%0d %0d\", v.m, v.k);",
       .output = "127 5\n"},
      {.declared =
           "typedef enum logic [2:0] {A = 1, B = 6} e; typedef type(A) t;",
       .own = "localparam int A = 40; typedef p.t w; w v;",
       .run = "v = v.last(); $display(\"%s %0d\", v.name(), v);",
       .output = "B 6\n"},
      {.declared = "logic [6:0] r; var type(r) q; typedef type(q) t;",
       .own = "logic r; logic q; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "wire [6:0] r; typedef type(r) t;",
       .own = "wire r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "function logic [6:0] f(); return 0; endfunction typedef "
                   "type(f()) t;",
       .own = "function logic f(); return 0; endfunction typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared =
           "typedef logic [6:0] u; logic [3:0] r; typedef type(u'(r)) t;",
       .own = "typedef logic [1:0] u; logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "logic [3:0] r; typedef type(7'(r)) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared =
           "logic [6:0] r; logic [3:0] q; typedef type({type(r)'(q), r}) t;",
       .own = "logic r; logic q; typedef p.t w; w v;",
       .run = kFill,
       .output = "16383 14\n"},
      {.declared = "event e; typedef type(e.triggered) t;",
       .own = kTake,
       .run = kFill,
       .output = "1 1\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, AnOperandTakesEveryOperatorAndMethod) {
  constexpr TakenType kTypes[] = {
      {.declared =
           "union packed {logic [6:0] a; logic [6:0] b;} g; logic [6:0] r; "
           "logic [9:0] h; logic [1:0] k; logic b; typedef type(g.a) t0; "
           "typedef type(k[0] ? r : k) t1; typedef type(h[6:0]) t2; typedef "
           "type(h[k +: 7]) t3; typedef type({7{b}}) t4; typedef type(r << 1) "
           "t5; typedef type(&r) t6; typedef type($signed(r)) t7; typedef "
           "type(r inside {1, 2}) t8;",
       .own =
           "logic r; logic h; logic k; logic [1:0] b; typedef p.t0 w0; typedef "
           "p.t1 w1; typedef p.t2 w2; typedef p.t3 w3; typedef p.t4 w4; "
           "typedef p.t5 w5; typedef p.t6 w6; typedef p.t7 w7; typedef p.t8 "
           "w8; w0 v0; w1 v1; w2 v2; w3 v3; w4 v4; w5 v5; w6 v6; w7 v7; w8 v8;",
       .run =
           "v0 = '1; $display(\"%0d %0d\", v0, $bits(w0)); v1 = '1; "
           "$display(\"%0d %0d\", v1, $bits(w1)); v2 = '1; $display(\"%0d "
           "%0d\", v2, $bits(w2)); v3 = '1; $display(\"%0d %0d\", v3, "
           "$bits(w3)); v4 = '1; $display(\"%0d %0d\", v4, $bits(w4)); v5 = "
           "'1; $display(\"%0d %0d\", v5, $bits(w5)); v6 = '1; $display(\"%0d "
           "%0d\", v6, $bits(w6)); v7 = '1; $display(\"%0d %0d\", v7, "
           "$bits(w7)); v8 = '1; $display(\"%0d %0d\", v8, $bits(w8));",
       .output = "127 7\n127 7\n127 7\n127 7\n127 7\n127 7\n1 1\n-1 7\n1 1\n"},
      {.declared =
           "string g; typedef enum logic [2:0] {A, B = 6} en; en e; logic "
           "[6:0] a [2]; logic [3:0] c [2]; logic [6:0] k; typedef "
           "type(g.len()) t0; typedef type(e.num()) t1; typedef type(a.sum()) "
           "t2; typedef type(c.sum() with (item + k)) t3;",
       .own = "logic g; logic e; logic a; logic c; logic k; typedef p.t0 w0; "
              "typedef p.t1 w1; typedef p.t2 w2; typedef p.t3 w3; w0 v0; w1 "
              "v1; w2 v2; w3 v3;",
       .run = "v0 = '1; $display(\"%0d %0d\", v0, $bits(w0)); v1 = '1; "
              "$display(\"%0d %0d\", v1, $bits(w1)); v2 = '1; $display(\"%0d "
              "%0d\", v2, $bits(w2)); v3 = '1; $display(\"%0d %0d\", v3, "
              "$bits(w3));",
       .output = "-1 32\n-1 32\n127 7\n127 7\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, AnOperandNamesAPortOrAParameter) {
  constexpr TakenType kTypes[] = {
      {.header = "(input logic [6:0] r)",
       .declared = "typedef type(r) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .held = "logic [6:0] wire_in; i held(wire_in);",
       .output = "127 7\n"},
      {.header = "(input logic [3:0] r [2])",
       .declared = "typedef type(r) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = "v[1] = '1; $display(\"%0d %0d\", v[1], $bits(w));",
       .held = "logic [3:0] q [2]; i held(q);",
       .output = "15 8\n"},
      {.declared = "localparam logic [6:0] P = 5; typedef type(P) t;",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.header = " #(parameter logic [6:0] P = 5)",
       .declared = "typedef type(P) t;",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.header = " #(parameter logic [3:0] P [2] = '{1, 2})",
       .declared = "typedef type(P) t;",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = "v[1] = '1; $display(\"%0d %0d\", v[1], $bits(w));",
       .output = "15 8\n"},
      {.declared = "localparam P = 7'd5; typedef type(P) t;",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.header = " #(localparam P = 7'd5)",
       .declared = "typedef type(P) t;",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "localparam signed P = 7'd5; typedef type(P) t;",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = kFill,
       .output = "-1 7\n"},
      {.declared = "localparam P = 7'sd5; typedef type(P) t;",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = kFill,
       .output = "-1 7\n"},
      {.declared = "localparam P = 1.5; typedef type(P) t;",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = "v = 2.5; $display(\"%0.1f\", v);",
       .output = "2.5\n"},
      {.declared =
           "localparam logic [6:0] Q = 5; localparam P = Q; typedef type(P) t;",
       .own = "localparam logic P = 0; localparam logic Q = 0; typedef p.t w; "
              "w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "localparam [6:0] P = 5; typedef type(P) t;",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared =
           "logic [6:0] r; localparam type(r) P = 5; typedef type(P) t;",
       .own = "logic r; localparam logic P = 0; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, AnOverriddenParametersTypeIsTheOverrides) {
  constexpr TakenType kTypes[] = {
      {.header = " #(parameter P = 7'd5)",
       .declared = "typedef type(P) t;",
       .port = "interface p",
       .own = kTake,
       .run = kFill,
       .held = "i #(1'b1) held();",
       .output = "1 1\n"},
      {.header = " #(parameter P = 7'd5)",
       .declared = "localparam Q = P; typedef type(Q) t;",
       .port = "interface p",
       .own = kTake,
       .run = kFill,
       .held = "i #(1'b1) held();",
       .output = "1 1\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, AnOperandNamesTheUnitOrAPackage) {
  constexpr TakenType kTypes[] = {
      {.ahead = "logic [6:0] x; ",
       .declared = "typedef type({x, x}) t;",
       .own = "logic x; typedef p.t w; w v;",
       .run = kFill,
       .output = "16383 14\n"},
      {.ahead = "logic [6:0] x; ",
       .declared = "typedef type(x) t;",
       .own = "logic x; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.ahead = "logic [6:0] x; ",
       .declared = "logic r; typedef type({$unit::x, r}) t;",
       .own = "logic [2:0] r; logic x; typedef p.t w; w v;",
       .run = kFill,
       .output = "255 8\n"},
      {.ahead = "package pk; logic [6:0] y; endpackage ",
       .declared = "import pk::*; typedef type(y) t;",
       .own = "logic y; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.ahead = "package pk; typedef logic [6:0] u; endpackage ",
       .declared = "import pk::*; u r; typedef type({r, r}) t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "16383 14\n"},
      {.ahead = "package pk; logic [6:0] y; endpackage ",
       .declared = "logic r; typedef type({pk::y, r}) t;",
       .own = "logic [2:0] r; typedef p.t w; w v;",
       .run = kFill,
       .output = "255 8\n"},
      {.ahead = "package pk; function automatic logic [6:0] f(); return 0; "
                "endfunction endpackage ",
       .declared = "logic r; typedef type({pk::f(), r}) t;",
       .own = "logic [2:0] r; typedef p.t w; w v;",
       .run = kFill,
       .output = "255 8\n"},
      {.ahead = "package pk; typedef logic [6:0] u; endpackage ",
       .declared =
           "logic [6:0] r; logic [3:0] q; typedef type({pk::u'(q), r}) t;",
       .own = "logic r; logic q; typedef p.t w; w v;",
       .run = kFill,
       .output = "16383 14\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, AnOperandNamesAClassOrItsMembers) {
  constexpr TakenType kTypes[] = {
      {.declared = "typedef logic [6:0] u; u r; class C; typedef logic u; "
                   "typedef type(r) y; endclass typedef C::y t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "class C; static logic [6:0] r; typedef type(r) y; endclass "
                   "typedef C::y t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "class C; static logic [3:0] r [2]; typedef type(r) y; "
                   "endclass typedef C::y t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = "v[1] = '1; $display(\"%0d %0d\", v[1], $bits(w));",
       .output = "15 8\n"},
      {.declared = "class C; typedef logic [6:0] u; static logic [6:0] x; "
                   "static function logic [6:0] f(); return 0; endfunction "
                   "endclass logic r; typedef type({C::x, r}) t;",
       .own = "class C; typedef logic u; static logic x; static function logic "
              "f(); return 0; endfunction endclass logic [2:0] r; typedef p.t "
              "w; w v;",
       .run = kFill,
       .output = "255 8\n"},
      {.declared = "class C; typedef logic [6:0] u; static logic [6:0] x; "
                   "static function logic [6:0] f(); return 0; endfunction "
                   "endclass typedef type(C::x) t;",
       .own = "class C; typedef logic u; static logic x; static function logic "
              "f(); return 0; endfunction endclass typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "class C; typedef logic [6:0] u; static logic [6:0] x; "
                   "static function logic [6:0] f(); return 0; endfunction "
                   "endclass logic r; typedef type({C::f(), r}) t;",
       .own = "class C; typedef logic u; static logic x; static function logic "
              "f(); return 0; endfunction endclass logic [2:0] r; typedef p.t "
              "w; w v;",
       .run = kFill,
       .output = "255 8\n"},
      {.declared = "class C; typedef logic [6:0] u; static logic [6:0] x; "
                   "static function logic [6:0] f(); return 0; endfunction "
                   "endclass logic r; typedef type({C::u'(r), r}) t;",
       .own = "class C; typedef logic u; static logic x; static function logic "
              "f(); return 0; endfunction endclass logic [2:0] r; typedef p.t "
              "w; w v;",
       .run = kFill,
       .output = "255 8\n"},
      {.declared =
           "class C; typedef logic [6:0] u; static logic [6:0] x; static "
           "function logic [6:0] f(); return 0; endfunction endclass class D "
           "extends C; typedef type(x) y; endclass typedef D::y t;",
       .own = "logic x; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "class D; static function logic [6:0] r(); return 0; "
                   "endfunction typedef type(r()) y; endclass typedef D::y t;",
       .own = "logic r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "class C; logic [6:0] x; static logic [6:0] s; function "
                   "logic [6:0] f(); return 0; endfunction endclass C h; logic "
                   "r; typedef type({h.s, r}) t;",
       .own = "class C; logic x; static logic s; function logic f(); return 0; "
              "endfunction endclass C h; logic [2:0] r; typedef p.t w; w v;",
       .run = kFill,
       .output = "255 8\n"},
      {.ahead =
           "package pk; class C; static logic [6:0] s; endclass endpackage ",
       .declared = "pk::C h; logic r; typedef type({h.s, r}) t;",
       .own = "logic [2:0] r; typedef p.t w; w v;",
       .run = kFill,
       .output = "255 8\n"},
      {.declared =
           "class C; static function logic [6:0] f(); return 0; endfunction "
           "endclass C h; logic r; typedef type({h.f(), r}) t;",
       .own = "class C; static function logic f(); return 0; endfunction "
              "endclass C h; logic [2:0] r; typedef p.t w; w v;",
       .run = kFill,
       .output = "255 8\n"},
      {.declared =
           "class B; static function logic [6:0] f(); return 0; endfunction "
           "endclass class C extends B; endclass C h; typedef type(h.f()) t;",
       .own = "class C; static function logic f(); return 0; endfunction "
              "endclass C h; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, ANetOfANettypeHasTheNettypesDataType) {
  constexpr TakenType kTypes[] = {
      {.declared =
           "typedef logic [6:0] u; nettype u n; n r; typedef type(r) t;",
       .own = "wire r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared = "typedef logic [6:0] u; nettype u n; nettype n m; m r; "
                   "typedef type(r) t;",
       .own = "wire r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
      {.declared =
           "typedef logic [6:0] u; nettype u n; n r [2]; typedef type(r) t;",
       .own = "wire r; typedef p.t w; w v;",
       .run = "v[1] = '1; $display(\"%0d %0d\", v[1], $bits(w));",
       .output = "127 14\n"},
      {.ahead = "package pk; typedef logic [6:0] u; nettype u n; endpackage ",
       .declared = "import pk::n; n r; typedef type(r) t;",
       .own = "wire r; typedef p.t w; w v;",
       .run = kFill,
       .output = "127 7\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, DISABLED_AConstantInTheTypeIsTheInterfaces) {
  constexpr TakenType kTypes[] = {
      {.ahead = kPair,
       .declared =
           "typedef logic [6:0] u; localparam int N = 5; typedef K #(u, N) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 31\n"},
      {.ahead = "class K #(type T = int, int W = 3); T x; logic [W-1:0] y; "
                "endclass class C; endclass ",
       .declared =
           "typedef logic [6:0] u; localparam int C = 4; typedef K #(u, C) t;",
       .own = "typedef logic [1:0] u; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 15\n"},
      {.ahead = "class K #(type T = int, int W = 3); T x; logic [W-1:0] y; "
                "endclass localparam int N = 6; ",
       .declared = "typedef logic [6:0] u; typedef K #(u, N) t;",
       .own =
           "typedef logic [1:0] u; localparam int N = 2; typedef p.t w; w v;",
       .run = kFillObject,
       .output = "127 63\n"},
      {.ahead = "localparam int N = 6; ",
       .declared = "typedef logic [N-1:0] t;",
       .own = "localparam int N = 2; typedef p.t w; w v;",
       .run = kFill,
       .output = "63 6\n"},
      {.header = " #(parameter P = 7'd5)",
       .declared = "typedef type(P) t;",
       .port = "interface p",
       .own = "localparam logic P = 0; typedef p.t w; w v;",
       .run = kFill,
       .held = "i #(9'd3) held();",
       .output = "511 9\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, DISABLED_AnArrayMayBeTheIndexType) {
  constexpr TakenType kTypes[] = {
      {.declared = "typedef logic [3:0] d [2]; typedef int t [d];",
       .own = "typedef p.d e; e a, b; typedef p.t w; w v;",
       .run = "a[0] = 1; a[1] = 2; b[0] = 1; b[1] = 3; v[a] = 3; v[b] = 5; "
              "$display(\"%0d %0d %0d\", v.num(), v[a], v[b]);",
       .output = "2 3 5\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOperandSim, DISABLED_ATypeOfASpecializationMayBeAnArray) {
  constexpr TakenType kTypes[] = {
      {.ahead = "class H #(type T = int); typedef T y; endclass ",
       .declared =
           "typedef logic [3:0] n; typedef n d [2]; typedef H #(d)::y t;",
       .own = "typedef logic n; typedef p.t w; w v;",
       .run = "v[1] = 9; $display(\"%0d %0d\", v[1], $bits(w));",
       .output = "9 8\n"},
  };
  ExpectTaken(kTypes);
}

}  // namespace
