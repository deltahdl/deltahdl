#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "builders_ast.h"
#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

constexpr std::string_view kXzInRange =
    "packed dimension range shall not contain x or z";
constexpr std::string_view kNonConstantRange =
    "packed dimension range shall be a constant integer expression";

constexpr std::initializer_list<std::string_view> kNonIntegerBounds = {
    "v", "5.7", "$urandom", "nc()", "v + 1"};
constexpr std::initializer_list<std::string_view> kUnknownBounds = {
    "4'bx1", "4'b1z", "4'bx1 + 1"};

std::string WithBound(std::string_view design, std::string_view bound) {
  std::string src;
  for (const char kLetter : design) {
    if (kLetter == '~') {
      src += bound;
    } else {
      src += kLetter;
    }
  }
  return src;
}

void ExpectOnlyTheBoundsReported(std::string_view design,
                                 std::string_view bound,
                                 std::string_view message) {
  const std::string kSrc = WithBound(design, bound);
  SCOPED_TRACE(kSrc);
  ElabFixture f;
  Elaborate(kSrc, f, "m");
  const std::vector<uint32_t> kLines = LinesHolding(design, "~");
  for (const uint32_t kLine : kLines) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, kLine, "7.4.1"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), kLines.size())
      << ErrorsOf(f.diag.Diagnostics());
}

constexpr std::string_view kNames =
    "int v;\n"
    "localparam int k = 3;\n"
    "function int nc(); return v; endfunction\n";

void ExpectEachBoundJudged(std::string_view design) {
  for (const std::string_view kBound : kNonIntegerBounds) {
    ExpectOnlyTheBoundsReported(design, kBound, kNonConstantRange);
  }
  for (const std::string_view kBound : kUnknownBounds) {
    ExpectOnlyTheBoundsReported(design, kBound, kXzInRange);
  }
  for (const std::string_view kBound : {"5", "k", "-2", "k + 1"}) {
    const std::string kSrc = WithBound(design, kBound);
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    Elaborate(kSrc, f, "m");
    EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
  }
}

TEST(PackedBoundPlaces, EachBoundOfAModulesDeclarationsIsJudged) {
  ExpectEachBoundJudged(
      "int v;\n"
      "typedef bit bt;\n"
      "localparam int k = 3;\n"
      "function int nc(); return v; endfunction\n"
      "module m(input logic [~:0] pa,\n"
      "         input logic [0:~] pb);\n"
      "  logic [~:0] a;\n"
      "  logic [0:~] b;\n"
      "  logic [1:0][~:0] c;\n"
      "  wire [~:0] w;\n"
      "  typedef logic [~:0] t;\n"
      "  struct packed {\n"
      "    logic [~:0] f;\n"
      "  } s;\n"
      "  struct {\n"
      "    struct packed {\n"
      "      logic [~:0] g;\n"
      "    } h;\n"
      "  } u;\n"
      "  nettype logic [~:0] nt;\n"
      "  enum logic [~:0] { E } e;\n"
      "  typedef enum bit [0:~] { G } et;\n"
      "  initial begin\n"
      "    logic [~:0] l;\n"
      "  end\n"
      "  initial $display(\"%0d\",\n"
      "                   $bits(logic [~:0]));\n"
      "  initial $display(\"%0d\",\n"
      "                   $bits(bt [~:0]));\n"
      "endmodule\n");
}

TEST(PackedBoundPlaces, EachBoundOfANonAnsiPortIsJudged) {
  ExpectEachBoundJudged(
      "int v;\n"
      "localparam int k = 3;\n"
      "function int nc(); return v; endfunction\n"
      "module m(a, b);\n"
      "  input [~:0] a;\n"
      "  output logic [~:0] b;\n"
      "endmodule\n");
}

TEST(PackedBoundPlaces, EachBoundOfASubroutineIsJudged) {
  for (const std::string_view kScope : {"package", "unit", "module"}) {
    const bool kInModule = kScope == "module";
    std::string design;
    if (kScope == "package") design += "package q;\n";
    if (kInModule) design += "module m;\n";
    design += kNames;
    design +=
        "function automatic logic [~:0] f1();\n"
        "  return 0;\n"
        "endfunction\n"
        "function automatic void f2(int a,\n"
        "                           logic [~:0] b);\n"
        "  logic [~:0] l;\n"
        "endfunction\n"
        "task automatic t1(input logic [~:0] a);\n"
        "endtask\n"
        "task automatic t2;\n"
        "  input [~:0] a;\n"
        "  begin\n"
        "    logic [~:0] l;\n"
        "  end\n"
        "endtask\n";
    if (kScope == "package") design += "endpackage\n";
    if (!kInModule) design += "module m;\n";
    design += "endmodule\n";
    ExpectEachBoundJudged(design);
  }
}

TEST(PackedBoundPlaces, EachBoundOfAParametersOwnRangeIsJudged) {
  ExpectEachBoundJudged(
      "int v;\n"
      "localparam int k = 3;\n"
      "function int nc(); return v; endfunction\n"
      "localparam logic [~:0] u1 = 1;\n"
      "parameter [~:0] u2 = 1;\n"
      "package q;\n"
      "  int v;\n"
      "  localparam int k = 3;\n"
      "  function int nc(); return v; endfunction\n"
      "  localparam logic [~:0] q1 = 1;\n"
      "  parameter [~:0] q2 = 1;\n"
      "endpackage\n"
      "interface i #(parameter logic [~:0] P = 1);\n"
      "  localparam logic [~:0] i1 = 1;\n"
      "endinterface\n"
      "program p #(parameter logic [~:0] P = 1);\n"
      "  localparam logic [~:0] p1 = 1;\n"
      "endprogram\n"
      "module m #(parameter logic [~:0] P1 = 1,\n"
      "           parameter [~:0] P2 = 1,\n"
      "           parameter type T = logic [~:0]);\n"
      "  localparam logic [~:0] m1 = 1;\n"
      "  parameter [~:0] m2 = 1;\n"
      "  localparam type m3 = logic [~:0];\n"
      "  if (1) begin : g\n"
      "    localparam logic [~:0] g1 = 1;\n"
      "  end\n"
      "  i u();\n"
      "  p w();\n"
      "endmodule\n");
}

TEST(PackedBoundPlaces, EachBoundOfAClassIsJudgedWhereverTheClassStands) {
  constexpr std::string_view kClass =
      "class C #(parameter logic [~:0] P = 1);\n"
      "  localparam logic [~:0] K = 1;\n"
      "  logic [~:0] a;\n"
      "  static bit [~:0] s;\n"
      "  typedef logic [~:0] t;\n"
      "  function logic [~:0] f1();\n"
      "    return 0;\n"
      "  endfunction\n"
      "  function void f2(logic [~:0] b);\n"
      "    logic [~:0] l;\n"
      "  endfunction\n"
      "  task t1(input logic [~:0] b);\n"
      "  endtask\n"
      "  class D;\n"
      "    logic [~:0] d;\n"
      "  endclass\n"
      "endclass\n"
      "virtual class V;\n"
      "  pure virtual function void pf(logic [~:0] b);\n"
      "endclass\n";
  struct Place {
    std::string_view before;
    std::string_view after;
    bool names_stand_outside = false;
  };
  for (const Place& place : std::initializer_list<Place>{
           {.before = "", .after = "module m;\nendmodule\n"},
           {.before = "package q;\n",
            .after = "endpackage\nmodule m;\nendmodule\n"},
           {.before = "module m;\n", .after = "endmodule\n"},
           {.before = "module m;\nif (1) begin : g\n",
            .after = "end\nendmodule\n",
            .names_stand_outside = true},
           {.before = "interface i;\n",
            .after = "endinterface\nmodule m;\n  i u();\nendmodule\n"},
           {.before = "program p;\n",
            .after = "endprogram\nmodule m;\n  p u();\nendmodule\n"}}) {
    std::string design(place.before);
    if (!place.names_stand_outside) design += kNames;
    design += kClass;
    if (place.names_stand_outside) design.insert(0, kNames);
    design += place.after;
    ExpectEachBoundJudged(design);
  }
}

TEST(PackedBoundPlaces, EachBoundOfAnInterfaceAProgramAndAPackageIsJudged) {
  ExpectEachBoundJudged(
      "int v;\n"
      "localparam int k = 3;\n"
      "function int nc(); return v; endfunction\n"
      "logic [~:0] u1;\n"
      "typedef logic [~:0] u2;\n"
      "package q;\n"
      "  int v;\n"
      "  localparam int k = 3;\n"
      "  function int nc(); return v; endfunction\n"
      "  logic [~:0] a;\n"
      "  typedef logic [~:0] t;\n"
      "endpackage\n"
      "interface i(input logic [~:0] p);\n"
      "  logic [~:0] a;\n"
      "  function void f(logic [~:0] n); endfunction\n"
      "  modport mp(import function void f(\n"
      "      logic [~:0] n));\n"
      "endinterface\n"
      "program p;\n"
      "  logic [~:0] a;\n"
      "endprogram\n"
      "module c #(parameter type T = int);\n"
      "endmodule\n"
      "module m;\n"
      "  i u(0);\n"
      "  p w();\n"
      "  c #(logic [~:0]) x();\n"
      "endmodule\n");
}

TEST(PackedBoundPlaces, AnUnknownBoundOfAClasssTypeArgumentIsReported) {
  constexpr std::string_view kDesign =
      "localparam int k = 3;\n"
      "class C #(parameter type T = int);\n"
      "  static function int w();\n"
      "    return $bits(T);\n"
      "  endfunction\n"
      "endclass\n"
      "class D extends C #(logic [~:0]);\n"
      "endclass\n"
      "module m;\n"
      "  typedef C #(logic [~:0]) t;\n"
      "  C #(logic [~:0]) h;\n"
      "  initial $display(\"%0d\",\n"
      "                   C #(logic [~:0])::w());\n"
      "endmodule\n";
  for (const std::string_view kBound : kUnknownBounds) {
    const std::string kSrc = WithBound(kDesign, kBound);
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    Elaborate(kSrc, f, "m");
    for (const uint32_t kLine : LinesHolding(kDesign, "~")) {
      EXPECT_TRUE(
          ReportedError(f.diag.Diagnostics(), kXzInRange, kLine, "7.4.1"));
    }
  }
  ElabFixture f;
  Elaborate(WithBound(kDesign, "k"), f, "m");
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(PackedBoundPlaces, EachBoundOfASampledConstructIsJudged) {
  ExpectEachBoundJudged(
      "int v;\n"
      "localparam int k = 3;\n"
      "function int nc(); return v; endfunction\n"
      "module m;\n"
      "  bit clk;\n"
      "  covergroup c1(logic [~:0] n);\n"
      "  endgroup\n"
      "  covergroup c2 with function sample(\n"
      "      logic [~:0] n);\n"
      "  endgroup\n"
      "  property p1(logic [~:0] x);\n"
      "    @(posedge clk) x;\n"
      "  endproperty\n"
      "endmodule\n");
}

TEST(PackedBoundPlaces, EachBoundOfASpecparamIsJudged) {
  constexpr std::string_view kDesign =
      "int v;\n"
      "module m;\n"
      "  specify\n"
      "    specparam [~:0] sp = 1;\n"
      "  endspecify\n"
      "  specparam [~:0] sq = 1;\n"
      "endmodule\n";
  ExpectOnlyTheBoundsReported(kDesign, "v", kNonConstantRange);
  ExpectOnlyTheBoundsReported(kDesign, "5.7", kNonConstantRange);
  ExpectOnlyTheBoundsReported(kDesign, "4'bx1", kXzInRange);
  ElabFixture f;
  Elaborate(WithBound(kDesign, "5"), f);
  EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
}

TEST(PackedBoundPlaces, AnAcceptedBoundGivesItsWidth) {
  ElabFixture f;
  auto* design = Elaborate(
      "module m;\n"
      "  localparam int k = 3;\n"
      "  logic [5:0] a;\n"
      "  logic [k:0] b;\n"
      "  logic [-2:1] c;\n"
      "  logic [k + 1:0] d;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto& variables = design->top_modules[0]->variables;
  ASSERT_EQ(variables.size(), 4U);
  std::size_t i = 0;
  for (const uint32_t kWidth : {6U, 4U, 4U, 5U}) {
    EXPECT_EQ(variables[i].width, kWidth) << variables[i].name;
    ++i;
  }
}

struct FunctionBound {
  std::string_view declarations;
  std::string_view call;
};

std::string BoundedByACall(const FunctionBound& bound) {
  constexpr std::string_view kScopes =
      "int v = 3;\n"
      "int vq[$];\n"
      "typedef struct { int a; int b; } s_t;\n"
      "s_t vs;\n"
      "s_t va[2];\n"
      "package p;\n"
      "  int pv;\n"
      "  function int good(int x); return x; endfunction\n"
      "  function int bad(int x); return x + pv; endfunction\n"
      "endpackage\n"
      "class K;\n"
      "  static int sv;\n"
      "  static function int good(int x); return x; endfunction\n"
      "  static function int bad(int x); return x + sv; endfunction\n"
      "endclass\n"
      "module sub;\n"
      "  int n;\n"
      "  function int h(int x); return x; endfunction\n"
      "endmodule\n";
  return std::format(
      "{}module m;\n"
      "  sub u();\n"
      "  sub ua[2]();\n"
      "  {}\n"
      "  logic [{}:0] bounded;\n"
      "endmodule\n",
      kScopes, bound.declarations, bound.call);
}

TEST(PackedBoundFunctions, ACallOfAConstantFunctionIsAccepted) {
  for (const FunctionBound& bound : std::initializer_list<FunctionBound>{
           {.declarations = "function int f(int x); return x; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x = 3); return x; endfunction\n",
            .call = "f()"},
           {.declarations = "function int f(int x); int s; s = 0;\n"
                            "  for (int i = 0; i < x; i++) s += i;\n"
                            "  return s; endfunction\n",
            .call = "f(3)"},
           {.declarations = "function int f(int x); int l[3]; int s; s = 0;\n"
                            "  foreach (l[i]) s += i;\n"
                            "  return s; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); int l[string]; l[\"abc\"] = x;\n"
                "  foreach (l[k]) x = k.len();\n"
                "  return x; endfunction\n",
            .call = "f(9)"},
           {.declarations = "function int f(int x); s_t s; s.a = x; return "
                            "s.a; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); s_t s[2]; s[1].a = x; return s[1].a;\n"
                "  endfunction\n",
            .call = "f(3)"},
           {.declarations = "function int f(int x); s_t s; s = '{a: x, b: 1};\n"
                            "  return s.a; endfunction\n",
            .call = "f(3)"},
           {.declarations = "function int f(int x); int q[$]; q.push_back(x);\n"
                            "  return q.size(); endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); int q[$]; q.push_back(x);\n"
                "  return q.sum() with (item + item.index); endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); int q[$]; int r[$]; q.push_back(x);\n"
                "  r = q.find(v) with (v > 2); return r.size(); endfunction\n",
            .call = "f(3)"},
           {.declarations = "function int f(int x); $display(\"%0d\", x); "
                            "return x; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return $clog2(x); endfunction\n",
            .call = "f(8)"},
           {.declarations =
                "function int f(int x); return p::good(x) + K::good(x);\n"
                "  endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "localparam s_t P = '{a: 3, b: 1};\n"
                "  function int f(int x); return P.a; endfunction\n",
            .call = "f(3)"},
           {.declarations = "function automatic int f(int x);\n"
                            "  if (x < 1) return 0;\n"
                            "  return 1 + f(x - 1); endfunction\n",
            .call = "f(3)"},
           {.declarations = "typedef enum { EA, EB } e_t;\n"
                            "  localparam e_t EP = EB;\n",
            .call = "EP.num()"},
           {.declarations = "function int h(input int x); return 3; "
                            "endfunction\n  function int f(); int l; "
                            "return h(l); endfunction\n",
            .call = "f()"},
           {.declarations =
                "class KS; localparam s_t SP = '{a: 3, b: 1}; endclass\n"
                "  function int f(); return KS::SP.a; endfunction\n",
            .call = "f()"},
           {.declarations = "let lt(x) = x + 1;\n", .call = "lt(3)"},
           {.declarations = {}, .call = "p::good(3)"},
           {.declarations = {}, .call = "K::good(3)"}}) {
    const std::string kSrc = BoundedByACall(bound);
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    Elaborate(kSrc, f, "m");
    EXPECT_FALSE(f.has_errors) << ErrorsOf(f.diag.Diagnostics());
  }
}

TEST(PackedBoundFunctions, ACallOfAFunctionThatIsNotConstantIsReported) {
  for (const FunctionBound& bound : std::initializer_list<FunctionBound>{
           {.declarations =
                "function int f(output int x); x = 1; return 3; endfunction\n",
            .call = "f(v)"},
           {.declarations =
                "function int f(inout int x); x = 1; return 3; endfunction\n",
            .call = "f(v)"},
           {.declarations =
                "function automatic int f(ref int x); return 3; endfunction\n",
            .call = "f(v)"},
           {.declarations = "import \"DPI-C\" function int f(int x);\n",
            .call = "f(3)"},
           {.declarations = "import \"DPI-C\" task f(int x);\n",
            .call = "f(3)"},
           {.declarations = "function int f(int x); fork $display; join_none\n"
                            "  return x; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); v <= 1; return x; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "event e;\n"
                "  function int f(int x); ->>#1 e; return x; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); localparam int L = p::good(2);\n"
                "  return x; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "int mv;\n"
                "  function int f(int x = mv); return 3; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return x + v; endfunction\n",
            .call = "f(3)"},
           {.declarations = "function int f(int x);\n"
                            "  for (int i = 0; i < 1; i++) x = v;\n"
                            "  return x; endfunction\n",
            .call = "f(3)"},
           {.declarations = "function int f(int x);\n"
                            "  begin x = v; x = 1; end\n"
                            "  return x; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); int l[4]; l[v] = x; return x;\n"
                "  endfunction\n",
            .call = "f(3)"},
           {.declarations = "function int f(int x); $display(\"%0d\", v); "
                            "return x; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return $urandom; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return p::good(v); endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return p::bad(x); endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return K::bad(x); endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return x + p::pv; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return x + vs.a; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return x + va[0].a; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return vq.size(); endfunction\n",
            .call = "f(3)"},
           {.declarations = "function int f(int x); int q[$]; q.push_back(x);\n"
                            "  return q.sum() with (item * v); endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return x + u.n; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return x + ua[0].n; endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return u.h(x); endfunction\n",
            .call = "f(3)"},
           {.declarations =
                "function int f(int x); return ua[0].h(x); endfunction\n",
            .call = "f(3)"},
           {.declarations = "function int h(output int x); return 3; "
                            "endfunction\n  function int f(); int l; "
                            "return h(l); endfunction\n",
            .call = "f()"},
           {.declarations = "function int h(inout int x); return 3; "
                            "endfunction\n  function int f(); int l; "
                            "return h(l); endfunction\n",
            .call = "f()"},
           {.declarations = "function automatic int h(ref int x); return 3; "
                            "endfunction\n  function automatic int f(); int l; "
                            "return h(l); endfunction\n",
            .call = "f()"},
           {.declarations = {}, .call = "p::bad(3)"},
           {.declarations = {}, .call = "K::bad(3)"}}) {
    const std::string kSrc = BoundedByACall(bound);
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    Elaborate(kSrc, f, "m");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNonConstantRange,
                              LineHolding(kSrc, "] bounded;"), "7.4.1"));
    EXPECT_EQ(f.diag.ErrorCount(), 1U) << ErrorsOf(f.diag.Diagnostics());
  }
}

TEST(PackedBoundFunctions, AFunctionOfAGenerateBlockIsNotConstant) {
  ElabFixture f;
  Elaborate(
      "module m;\n"
      "  if (1) begin : g\n"
      "    function int f(int x); return x; endfunction\n"
      "    logic [f(3):0] a;\n"
      "  end\n"
      "endmodule\n",
      f, "m");
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kNonConstantRange, 4, "7.4.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U) << ErrorsOf(f.diag.Diagnostics());
}

void SetRange(DataType& type, Expr* left, Expr* right) {
  type.packed_dim_left = left;
  type.packed_dim_right = right;
}

TEST(PackedBoundFolding, ADimensionWithABoundThatIsNotConstantAddsNoWidth) {
  Arena arena;
  DataType vec;
  vec.kind = DataTypeKind::kBit;
  vec.is_signed = true;
  SetRange(vec, MakeInt(arena, 7), MakeId(arena, "v"));
  EXPECT_FALSE(FoldPackedDims(vec, ScopeMap{}, arena));
  EXPECT_EQ(EvalTypeWidth(vec), 1U);
  EXPECT_EQ(EvalTypeWidth(vec, TypedefMap{}, ScopeMap{}), 1U);

  DataType byte_type;
  byte_type.kind = DataTypeKind::kByte;
  byte_type.is_signed = true;
  EXPECT_FALSE(TypesMatch(vec, byte_type));
  SetRange(vec, MakeInt(arena, 7), MakeInt(arena, 0));
  EXPECT_TRUE(TypesMatch(vec, byte_type));
}

TEST(PackedBoundFolding, ANamedElementKeepsItsWidthBesideSuchADimension) {
  Arena arena;
  DataType nib;
  nib.kind = DataTypeKind::kLogic;
  SetRange(nib, MakeInt(arena, 1), MakeInt(arena, 0));
  DataType outer;
  outer.kind = DataTypeKind::kNamed;
  outer.type_name = "nib";
  SetRange(outer, MakeInt(arena, 3), MakeId(arena, "v"));
  EXPECT_FALSE(FoldPackedDims(outer, ScopeMap{}, arena));
  EXPECT_EQ(EvalTypeWidth(outer, TypedefMap{{"nib", nib}}), 2U);
}

TEST(PackedBoundFolding, AMembersInnerDimensionOfThatKindAddsNoWidth) {
  Arena arena;
  StructMember member;
  member.type_kind = DataTypeKind::kLogic;
  member.packed_dim_left = MakeInt(arena, 1);
  member.packed_dim_right = MakeInt(arena, 0);
  member.extra_packed_dims.emplace_back(MakeInt(arena, 3), MakeId(arena, "W"));
  EXPECT_EQ(EvalStructMemberWidth(member), 1U);
  member.extra_packed_dims[0].second = MakeInt(arena, 1);
  EXPECT_EQ(EvalStructMemberWidth(member), 6U);
}

TEST(PackedBoundFolding, AnInfiniteRealIsNoBound) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  function automatic real top();\n"
      "    return -$ln(0.0);\n"
      "  endfunction\n"
      "  logic [top():0] v;\n"
      "  logic [1:0] w;\n"
      "endmodule\n",
      f, "t");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "packed dimension range shall be a constant integer expression", 5,
      "7.4.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
}

TEST(PackedBoundFolding, AVariableBoundReachedThroughASpecialization) {
  ElabFixture f;
  ElaborateSrc(
      "int x;\n"
      "class C #(int N = 2);\n"
      "  typedef logic [1:0][x:0] l;\n"
      "  typedef logic [1:0][0:x] r;\n"
      "  typedef logic [1:0][N:0] ok;\n"
      "endclass\n"
      "module m;\n"
      "  C#(5)::l v;\n"
      "  C#(5)::r w;\n"
      "  C#(5)::ok z;\n"
      "endmodule\n",
      f);
  for (const int kLine : {3, 4}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "packed dimension range shall be a constant integer expression", kLine,
        "7.4.1"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(MemberOfAPackedArray, IsReportedWhereNoElementIsNamed) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed { logic a; logic b; } two;
typedef two [1:0] pair;
module low;
  two [1:0] v;
endmodule
module t;
  class C;
    two [1:0] c;
    function void f(); c.a = 1; endfunction
  endclass
  typedef struct { pair m; } holder;
  two [1:0] w;
  struct packed { logic a; } [1:0] n;
  pair p;
  pair q[2];
  holder h;
  C o;
  logic l;
  logic k;
  low i();
  if (1) begin : g
    pair z;
    initial begin
      z.a = 1;
    end
    assign k = p.b;
  end
  initial begin
    n.a = 1;
    w.a = 1;
    p.b = 1;
    q[1].a = 1;
    h.m.a = 1;
    o.c.a = 1;
    i.v.a = 1;
    l = w.b;
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'c' has no member named 'a'", 9,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'z' has no member named 'a'", 24,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'p' has no member named 'b'", 26,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'n' has no member named 'a'", 29,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'w' has no member named 'a'", 30,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'p' has no member named 'b'", 31,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'q' has no member named 'a'", 32,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'm' has no member named 'a'", 33,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'c' has no member named 'a'", 34,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'v' has no member named 'a'", 35,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the packed array 'w' has no member named 'b'", 36,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 11u);
}

TEST(MemberOfAPackedArray, IsReportedWhereTheElementLacksIt) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  struct packed { logic a; } [1:0] n;
  typedef struct packed { logic a; } [1:0] arr;
  union packed { logic a; logic b; } [1:0] w;
  arr k;
  arr q[2];
  initial begin
    n[1].nosuch = 1;
    k[1].nosuch = 1;
    q[1][0].nosuch = 1;
    w[0].nosuch = 1;
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the structure of 'n' has no member named 'nosuch'",
                            8, "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'arr' has no member named 'nosuch'", 9,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'arr' has no member named 'nosuch'", 10,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the union of 'w' has no member named 'nosuch'", 11,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

}  // namespace
