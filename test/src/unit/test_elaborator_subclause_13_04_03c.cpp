#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct ParamValue {
  std::string_view name;
  int64_t value;
};

struct MarkedReport {
  std::string_view marker;
  std::string_view message;
};

int64_t ResolvedParam(RtlirDesign* design, std::string_view name) {
  if (!design || design->top_modules.empty()) return -1;
  for (const auto& p : design->top_modules[0]->params) {
    if (p.name == name) return p.is_resolved ? p.resolved_value : -1;
  }
  return -1;
}

void ExpectFolded(const std::string& src,
                  std::initializer_list<ParamValue> want) {
  ElabFixture f;
  auto* design = ElaborateSrc(src, f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  for (const auto& w : want) {
    EXPECT_EQ(ResolvedParam(design, w.name), w.value) << w.name;
  }
}

void ExpectReported(const std::string& src,
                    std::initializer_list<MarkedReport> want) {
  ElabFixture f;
  ElaborateSrc(src, f, "m");
  for (const auto& w : want) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), w.message,
                              LineHolding(src, w.marker), "13.4.3"));
  }
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AStaticClassMethodCallFoldsAsAConstantFunctionCall) {
  ExpectFolded(
      "class C;\n"
      "  static function int f(int a); return a * 2; endfunction\n"
      "endclass\n"
      "package pk;\n"
      "  class E;\n"
      "    static function int f(int a); return a + 10; endfunction\n"
      "  endclass\n"
      "endpackage\n"
      "class D #(parameter int W = 2);\n"
      "  static function int g(); return W + 1; endfunction\n"
      "endclass\n"
      "module m #(parameter int Q = C::f(4));\n"
      "  import pk::*;\n"
      "  class L;\n"
      "    static function int h(int a); return a * 5; endfunction\n"
      "  endclass\n"
      "  function int twice(int a); return a * 2; endfunction\n"
      "  localparam int P = C::f(3);\n"
      "  localparam int A = pk::E::f(1);\n"
      "  localparam int B = E::f(2);\n"
      "  localparam int H = L::h(2);\n"
      "  localparam int G1 = D#(5)::g();\n"
      "  localparam int G2 = D#()::g();\n"
      "  localparam int N = C::f(P + C::f(1));\n"
      "  localparam int T = C::f(twice(3));\n"
      "endmodule\n",
      {{"Q", 8},
       {"P", 6},
       {"A", 11},
       {"B", 12},
       {"H", 10},
       {"G1", 6},
       {"G2", 3},
       {"N", 16},
       {"T", 12}});
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AStaticClassMethodBreakingAConstraintIsReported) {
  ExpectReported(
      "class C;\n"
      "  static int s = 4;\n"
      "  static task t(); endtask\n"
      "  static function int r(); return s; endfunction\n"
      "  static function int o(int a, output int b); b = a; return a;\n"
      "  endfunction\n"
      "  static function int fk(int a); fork join_none return a; "
      "endfunction\n"
      "  static function int nc(int a); t(); return a; endfunction\n"
      "  static function int ok(int a); return a; endfunction\n"
      "  function int nf(); return 3; endfunction\n"
      "endclass\n"
      "module m;\n"
      "  int v, w;\n"
      "  localparam int R = C::r();\n"
      "  localparam int O = C::o(1, w);\n"
      "  localparam int F = C::fk(1);\n"
      "  localparam int N = C::nc(1);\n"
      "  localparam int A = C::ok(v);\n"
      "  localparam int NF = C::nf();\n"
      "endmodule\n",
      {{"int R =",
        "constant function 'r' references identifier 's' that is not a "
        "parameter, function name, or local declaration"},
       {"int O =",
        "constant function 'o' declares an argument of direction output, "
        "which constant functions are barred from"},
       {"int F =",
        "constant function 'fk' uses fork, which constant functions are "
        "barred from"},
       {"int N =",
        "constant function 'nc' invokes 't' which is not a constant "
        "function"},
       {"int A =", "constant function call 'ok' has a non-constant argument"},
       {"int NF =",
        "call of 'nf' is not a constant function call, since 'nf' is not a "
        "static method"}});
}

TEST(ConstantFunctionCallElaboration,
     AStaticClassMethodMeetingTheConstraintsIsNotReported) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  static function int ok(int a); return a; endfunction\n"
      "endclass\n"
      "module m;\n"
      "  localparam int K = C::ok(3);\n"
      "endmodule\n",
      f, "m");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_APackageOrUnitParameterIsReadByAConstantFunction) {
  ExpectFolded(
      "package pk;\n"
      "  parameter int P = 5;\n"
      "  localparam int LP = 6;\n"
      "  parameter real R2 = 5.0;\n"
      "  parameter shortreal SR = 1.5;\n"
      "  parameter string S = \"abcd\";\n"
      "endpackage\n"
      "package pk2;\n"
      "  parameter int Q = 40;\n"
      "endpackage\n"
      "parameter int CU = 9;\n"
      "module m;\n"
      "  import pk::*;\n"
      "  import pk2::Q;\n"
      "  function automatic int f1(int x); return x + pk::P; endfunction\n"
      "  function automatic int f2(int x); return x + P; endfunction\n"
      "  function automatic int f3(int x); return x + $unit::CU; "
      "endfunction\n"
      "  function automatic int f4(int x); return x + CU; endfunction\n"
      "  function automatic int f5(int x); return x + LP; endfunction\n"
      "  function automatic int f6(int x); return x + Q; endfunction\n"
      "  function automatic int f7(int x);\n"
      "    return S.len() + (S == \"abcd\") * 10;\n"
      "  endfunction\n"
      "  function automatic int f8(int x);\n"
      "    return $rtoi(pk::R2 * 2) + $rtoi(pk::SR * 2) * 100;\n"
      "  endfunction\n"
      "  localparam int A1 = f1(1);\n"
      "  localparam int A2 = f2(2);\n"
      "  localparam int A3 = f3(1);\n"
      "  localparam int A4 = f4(2);\n"
      "  localparam int A5 = f5(1);\n"
      "  localparam int A6 = f6(1);\n"
      "  localparam int A7 = f7(1);\n"
      "  localparam int A8 = f8(1);\n"
      "endmodule\n",
      {{"A1", 6},
       {"A2", 7},
       {"A3", 10},
       {"A4", 11},
       {"A5", 7},
       {"A6", 41},
       {"A7", 14},
       {"A8", 310}});
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_APackageParameterIsComputedInItsOwnScope) {
  ExpectFolded(
      "package pk;\n"
      "  parameter real R = 2.5;\n"
      "  parameter real R2 = R * 2;\n"
      "endpackage\n"
      "module m;\n"
      "  function automatic int f(real R); return $rtoi(pk::R2); "
      "endfunction\n"
      "  localparam int A = f(4.0);\n"
      "endmodule\n",
      {{"A", 5}});
}

TEST(ConstantFunctionCallElaboration,
     AnArgumentNamedLikeAnImportedParameterHidesIt) {
  ExpectFolded(
      "package pk;\n"
      "  parameter int P = 5;\n"
      "endpackage\n"
      "module m;\n"
      "  import pk::*;\n"
      "  function automatic int f(int P); return P * 3; endfunction\n"
      "  localparam int A = f(4);\n"
      "endmodule\n",
      {{"A", 12}});
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_APackageOrUnitVariableInAConstantFunctionIsReported) {
  ExpectReported(
      "package pk;\n"
      "  int v;\n"
      "endpackage\n"
      "int cuv;\n"
      "module m;\n"
      "  int x;\n"
      "  function automatic int f1(int n); return n + pk::v; endfunction\n"
      "  function automatic int f2(int n); return n + cuv; endfunction\n"
      "  function automatic int f3(int n); return n + m.x; endfunction\n"
      "  localparam int A1 = f1(1);\n"
      "  localparam int A2 = f2(1);\n"
      "  localparam int A3 = f3(1);\n"
      "endmodule\n",
      {{"int A1 =",
        "constant function 'f1' references identifier 'v' that is not a "
        "parameter, function name, or local declaration"},
       {"int A2 =",
        "constant function 'f2' references identifier 'cuv' that is not a "
        "parameter, function name, or local declaration"},
       {"int A3 =",
        "constant function 'f3' uses a hierarchical reference, which "
        "constant functions are barred from"}});
}

TEST(ConstantFunctionCallElaboration,
     AMemberOfALocalIsNoHierarchicalReferenceAndOneOfAModuleVariableIs) {
  for (const std::string_view kVariable : {"s", "v"}) {
    const std::string kSource = std::format(
        "module m;\n"
        "  typedef struct {{ int x; }} t;\n"
        "  t v;\n"
        "  function automatic int f(int x);\n"
        "    t s;\n"
        "    s.x = x;\n"
        "    return {}.x;\n"
        "  endfunction\n"
        "  localparam int K = f(3);\n"
        "endmodule\n",
        kVariable);
    ElabFixture f;
    ElaborateSrc(kSource, f, "m");
    EXPECT_EQ(ReportedError(f.diag.Diagnostics(),
                            "constant function 'f' uses a hierarchical "
                            "reference, which constant functions are barred "
                            "from",
                            9, "13.4.3"),
              kVariable == "v");
    EXPECT_EQ(f.diag.ErrorCount(), kVariable == "v" ? 1U : 0U);
  }
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AStringMethodOnAnArgumentOrLocalFolds) {
  ExpectFolded(
      "module m;\n"
      "  function automatic int ma(string s);\n"
      "    return s.len() * 1000 + s.getc(1)\n"
      "        + (s.substr(1, 2) == \"bc\") * 100000;\n"
      "  endfunction\n"
      "  function automatic int ml(string s);\n"
      "    string t;\n"
      "    t = s;\n"
      "    return t.compare(\"abc\") + 10 * t.icompare(\"ABC\")\n"
      "        + 100 * (t.toupper() == \"ABC\")\n"
      "        + 1000 * (t.tolower() == \"abc\");\n"
      "  endfunction\n"
      "  function automatic int mn(string s);\n"
      "    string t;\n"
      "    t = s;\n"
      "    return t.atoi() + s.atohex() * 1000;\n"
      "  endfunction\n"
      "  localparam int A = ma(\"abc\");\n"
      "  localparam int B = ml(\"abc\");\n"
      "  localparam int C = mn(\"12\");\n"
      "endmodule\n",
      {{"A", 103098}, {"B", 1100}, {"C", 18012}});
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AStringOperatorOnAnArgumentOrLocalFolds) {
  ExpectFolded(
      "module m;\n"
      "  function automatic int ops(string s, string u);\n"
      "    string t;\n"
      "    t = {s, u, {2{u}}};\n"
      "    if (s == \"ab\")\n"
      "      return 1000 + (s != u) + 10 * (s < u) + 100 * (u > s)\n"
      "          + t.len() * 10000;\n"
      "    return 7;\n"
      "  endfunction\n"
      "  localparam int D = ops(\"ab\", \"cd\");\n"
      "  localparam int E = ops(\"zz\", \"cd\");\n"
      "endmodule\n",
      {{"D", 81111}, {"E", 7}});
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AStringBuiltInALoopOrDefaultedFolds) {
  ExpectFolded(
      "module m;\n"
      "  localparam string SP = \"Hey\";\n"
      "  function automatic int loop(int n);\n"
      "    string t;\n"
      "    t = \"\";\n"
      "    for (int i = 0; i < n; i++) t = {t, \"x\"};\n"
      "    return t.len();\n"
      "  endfunction\n"
      "  function automatic int dflt(string s = \"abcd\"); return s.len();\n"
      "  endfunction\n"
      "  localparam int E = loop(5);\n"
      "  localparam int F = dflt();\n"
      "  localparam int G = dflt(SP);\n"
      "endmodule\n",
      {{"E", 5}, {"F", 4}, {"G", 3}});
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AStringMethodOnAModuleVariableIsReportedBesideAnArgument) {
  std::string src =
      "module m;\n"
      "  string mv;\n"
      "  function automatic int g(); return mv.len(); endfunction\n"
      "  function automatic int g2(string s); return s.len(); endfunction\n"
      "  localparam int B = g();\n"
      "  localparam int B2 = g2(\"abc\");\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(src, f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "constant function 'g' references identifier 'mv' "
                            "that is not a parameter, function name, or local "
                            "declaration",
                            LineHolding(src, "int B ="), "13.4.3"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), LineHolding(src, "int B2")));
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AQueueAssociativeOrDynamicArrayLocalFolds) {
  ExpectFolded(
      "module m;\n"
      "  function automatic int qf(int n);\n"
      "    int q[$];\n"
      "    for (int i = 0; i < n; i++) q.push_back(i);\n"
      "    return q.size() * 100 + q.sum();\n"
      "  endfunction\n"
      "  function automatic int af(int n);\n"
      "    int aa[int];\n"
      "    for (int i = 0; i < n; i++) aa[i * 3] = i;\n"
      "    return aa.num() + aa.exists(3) * 1000;\n"
      "  endfunction\n"
      "  function automatic int df(int n);\n"
      "    int d[];\n"
      "    d = new[n];\n"
      "    foreach (d[i]) d[i] = i;\n"
      "    return d.size() * 100 + d.sum();\n"
      "  endfunction\n"
      "  localparam int Q = qf(4);\n"
      "  localparam int A = af(4);\n"
      "  localparam int D = df(4);\n"
      "endmodule\n",
      {{"Q", 406}, {"A", 1004}, {"D", 406}});
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AConstantCallSizingALocalOfAConstantFunctionIsReported) {
  ExpectReported(
      "module m;\n"
      "  function automatic int g(int n); return n * 2; endfunction\n"
      "  function automatic int f3(int n);\n"
      "    logic [g(2)-1:0] v;\n"
      "    v = '1;\n"
      "    return v;\n"
      "  endfunction\n"
      "  function automatic int f5(int n);\n"
      "    int a [g(1)];\n"
      "    return $size(a);\n"
      "  endfunction\n"
      "  localparam int A3 = f3(1);\n"
      "  localparam int A5 = f5(1);\n"
      "endmodule\n",
      {{"int A3 =",
        "constant function 'f3' calls a function in a local declaration's "
        "dimension"},
       {"int A5 =",
        "constant function 'f5' calls a function in a local declaration's "
        "dimension"}});
}

TEST(ConstantFunctionCallElaboration,
     ALocalSizedByAParameterIsAcceptedInAConstantFunction) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  parameter int W = 3;\n"
      "  function automatic int f4(int n);\n"
      "    logic [W-1:0] v;\n"
      "    int a [W];\n"
      "    v = '1;\n"
      "    return v + $size(a);\n"
      "  endfunction\n"
      "  localparam int A4 = f4(1);\n"
      "endmodule\n",
      f, "m");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AParameterDeclaredAfterTheInvokingCallIsReported) {
  ExpectReported(
      "module m;\n"
      "  localparam int A = f(1);\n"
      "  localparam int AT = ft(1);\n"
      "  parameter int P = 4;\n"
      "  parameter type T = logic [3:0];\n"
      "  function automatic int f(int n); return n + P; endfunction\n"
      "  function automatic int ft(int n); return n + $bits(T); "
      "endfunction\n"
      "endmodule\n",
      {{"int A =",
        "constant function call 'f' uses parameter 'P', which is declared "
        "after the call"},
       {"int AT =",
        "constant function call 'ft' uses parameter 'T', which is declared "
        "after the call"}});
}

TEST(ConstantFunctionCallElaboration,
     AParameterDeclaredBeforeTheInvokingCallFolds) {
  ExpectFolded(
      "module m;\n"
      "  parameter int P = 4;\n"
      "  parameter type T = logic [3:0];\n"
      "  function automatic int f(int n); return n + P; endfunction\n"
      "  localparam int B = f(1);\n"
      "  localparam int BT = ft(2);\n"
      "  function automatic int ft(int n); return n + $bits(T); "
      "endfunction\n"
      "endmodule\n",
      {{"B", 5}, {"BT", 6}});
}

TEST(ConstantFunctionCallElaboration,
     AUnitFunctionCallFoldsAsAConstantFunctionCall) {
  ExpectFolded(
      "function automatic int uf(int n); return n * 7; endfunction\n"
      "module m;\n"
      "  function automatic int mf(int n); return uf(n) + 1; endfunction\n"
      "  localparam int U = uf(2);\n"
      "  localparam int U2 = $unit::uf(3);\n"
      "  localparam int M = mf(2);\n"
      "endmodule\n",
      {{"U", 14}, {"U2", 21}, {"M", 15}});
  ExpectFolded(
      "function automatic int uf(int n); return n * 7; endfunction\n"
      "module m;\n"
      "  function automatic int uf(int n); return n * 2; endfunction\n"
      "  localparam int L = uf(5);\n"
      "  localparam int U = $unit::uf(5);\n"
      "endmodule\n",
      {{"L", 10}, {"U", 35}});
}

TEST(ConstantFunctionCallElaboration, AUnitFunctionIsHeldToTheConstantRules) {
  const std::string kUnit =
      "function automatic int ubad(output int n); n = 0; return 1; "
      "endfunction\n";
  constexpr std::string_view kMessage =
      "constant function 'ubad' declares an argument of direction output, "
      "which constant functions are barred from";
  ExpectReported(kUnit +
                     "module m;\n"
                     "  int t;\n"
                     "  localparam int A = ubad(t);\n"
                     "endmodule\n",
                 {{"int A =", kMessage}});
  ExpectReported(kUnit +
                     "module m;\n"
                     "  int t;\n"
                     "  localparam int B = $unit::ubad(t);\n"
                     "endmodule\n",
                 {{"int B =", kMessage}});
  ExpectReported(kUnit +
                     "module m;\n"
                     "  function automatic int mf(int n);\n"
                     "    int t;\n"
                     "    return ubad(t) + n;\n"
                     "  endfunction\n"
                     "  localparam int C = mf(1);\n"
                     "endmodule\n",
                 {{"int C =", kMessage}});
}

TEST(ConstantFunctionCallElaboration,
     AFunctionOfAnotherDesignElementIsNoConstantFunctionCall) {
  const std::string kOther =
      "module other;\n"
      "  function automatic int of(int n); return n * 3; endfunction\n"
      "endmodule\n"
      "interface bus;\n"
      "  function automatic int bf(int n); return n * 5; endfunction\n"
      "endinterface\n";
  constexpr std::string_view kSince =
      "is not a constant function call, since its function is declared in "
      "another design element";
  ExpectReported(kOther +
                     "module m;\n"
                     "  other o();\n"
                     "  localparam int A = o.of(2);\n"
                     "  parameter int B = o.of(2) + 1;\n"
                     "endmodule\n",
                 {{"int A =", std::format("call of 'o.of' {}", kSince)},
                  {"int B =", std::format("call of 'o.of' {}", kSince)}});
  ExpectReported(kOther +
                     "module m #(parameter int P = o.of(1));\n"
                     "  other o();\n"
                     "endmodule\n",
                 {{"module m #(", std::format("call of 'o.of' {}", kSince)}});
  ExpectReported(kOther +
                     "module m;\n"
                     "  other oa [2] ();\n"
                     "  bus b ();\n"
                     "  localparam int C = oa[1].of(2);\n"
                     "  localparam int D = b.bf(2);\n"
                     "endmodule\n",
                 {{"int C =", std::format("call of 'oa[1].of' {}", kSince)},
                  {"int D =", std::format("call of 'b.bf' {}", kSince)}});
  ExpectReported(kOther +
                     "module m;\n"
                     "  other o();\n"
                     "  if (o.of(1) == 3) begin : g\n"
                     "  end\n"
                     "endmodule\n",
                 {{"if (o.of", std::format("call of 'o.of' {}", kSince)}});
}

TEST(ConstantFunctionCallElaboration,
     DISABLED_AConstantFunctionsLocalKeepsItsDeclaredType) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m #(parameter type T = logic [4:0]);\n"
      "  parameter int W = 3;\n"
      "  function automatic int a1(); logic [2:0] v; v = '1; return v; "
      "endfunction\n"
      "  function automatic int a4(); logic [W-1:0] v; v = 15; return v; "
      "endfunction\n"
      "  function automatic int a5(); int a [3]; return $size(a); "
      "endfunction\n"
      "  function automatic int a6(); logic [W-1:0] v; return $bits(v); "
      "endfunction\n"
      "  function automatic int tv(); T v; v = '1; return v; endfunction\n"
      "  localparam int A1 = a1();\n"
      "  localparam int A4 = a4();\n"
      "  localparam int A5 = a5();\n"
      "  localparam int A6 = a6();\n"
      "  localparam int TV = tv();\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ResolvedParam(design, "A1"), 7);
  EXPECT_EQ(ResolvedParam(design, "A4"), 7);
  EXPECT_EQ(ResolvedParam(design, "A5"), 3);
  EXPECT_EQ(ResolvedParam(design, "A6"), 3);
  EXPECT_EQ(ResolvedParam(design, "TV"), 31);
}

TEST(ConstantFunctionCallElaboration,
     AConstantFunctionReadsTheEnumerationConstantsItDeclares) {
  ExpectFolded(
      "module m;\n"
      "  typedef enum { WA = 9, WB } w_t;\n"
      "  function automatic int f1();\n"
      "    typedef enum { LA, LB, LC, LD } l_t;\n"
      "    l_t v;\n"
      "    v = LD;\n"
      "    return v;\n"
      "  endfunction\n"
      "  function automatic int f2();\n"
      "    enum { N[4] } v;\n"
      "    v = N2;\n"
      "    return v;\n"
      "  endfunction\n"
      "  function automatic int f3();\n"
      "    enum logic [3:0] { A = 5, B } v;\n"
      "    v = B;\n"
      "    return v;\n"
      "  endfunction\n"
      "  function automatic int f4();\n"
      "    enum { WA = 1, WB } v;\n"
      "    v = WB;\n"
      "    return v;\n"
      "  endfunction\n"
      "  function automatic int f5(int s);\n"
      "    begin\n"
      "      typedef enum { IDLE = 4, BUSY = 7 } s_t;\n"
      "      s_t state;\n"
      "      state = s > 0 ? BUSY : IDLE;\n"
      "      return state;\n"
      "    end\n"
      "  endfunction\n"
      "  localparam int P1 = f1();\n"
      "  localparam int P2 = f2();\n"
      "  localparam int P3 = f3();\n"
      "  localparam int P4 = f4();\n"
      "  localparam int P5 = f5(1);\n"
      "  localparam int P6 = f5(0);\n"
      "endmodule\n",
      {{"P1", 3}, {"P2", 2}, {"P3", 6}, {"P4", 2}, {"P5", 7}, {"P6", 4}});
}

TEST(ConstantFunctionCallElaboration,
     AConstantFunctionReadingItsOwnEnumerationConstantSizesARange) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  function automatic int last();\n"
      "    typedef enum { LA, LB, LC, LD } l_t;\n"
      "    return LD;\n"
      "  endfunction\n"
      "  function automatic int ranged();\n"
      "    enum { N[4] } v;\n"
      "    v = N2;\n"
      "    return v;\n"
      "  endfunction\n"
      "  function automatic int valued();\n"
      "    enum logic [3:0] { A = 5, B } v;\n"
      "    v = B;\n"
      "    return v;\n"
      "  endfunction\n"
      "  function automatic int nested();\n"
      "    begin\n"
      "      typedef enum { IDLE = 4, BUSY = 7 } s_t;\n"
      "      return BUSY;\n"
      "    end\n"
      "  endfunction\n"
      "  logic [last():0] a;\n"
      "  logic [ranged():0] b;\n"
      "  logic [valued():0] c;\n"
      "  logic [nested():0] d;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  std::vector<uint32_t> widths;
  for (const auto& variable : design->top_modules[0]->variables)
    widths.push_back(variable.width);
  EXPECT_EQ(widths, (std::vector<uint32_t>{4, 3, 7, 8}));
}

TEST(ConstantFunctionCallElaboration,
     AUnitFunctionIsToldFromAMethodBodyOfItsName) {
  ExpectFolded(
      "class C;\n"
      "  extern static function int f(int n);\n"
      "endclass\n"
      "function int C::f(int n); return n * 7; endfunction\n"
      "function automatic int f(int n); return n + 1; endfunction\n"
      "module m;\n"
      "  localparam int P = f(3);\n"
      "  localparam int Q = $unit::f(4);\n"
      "endmodule\n",
      {{"P", 4}, {"Q", 5}});
}

TEST(ConstantFunctionCallElaboration, AUnitFunctionCallingItselfFolds) {
  ExpectFolded(
      "function automatic int fact(int n);\n"
      "  if (n <= 1) return 1;\n"
      "  return n * fact(n - 1);\n"
      "endfunction\n"
      "module m;\n"
      "  localparam int P = fact(5);\n"
      "endmodule\n",
      {{"P", 120}});
}

TEST(ConstantFunctionCallElaboration, AUnitConstantCallsTheUnitsFunction) {
  ExpectFolded(
      "function automatic int f(int x); return x * 2 + 1; endfunction\n"
      "localparam int A0 = 5;\n"
      "localparam int A1 = f(A0);\n"
      "localparam int A2 = f(A1);\n"
      "class N;\n"
      "  localparam int L = f(4);\n"
      "endclass\n"
      "class F #(parameter int B = 6, parameter int A = f(B));\n"
      "  localparam int L = f(9);\n"
      "endclass\n"
      "module m;\n"
      "  function automatic int f(int x); return x - 1; endfunction\n"
      "  logic [A1:0] v;\n"
      "  localparam int R1 = A1;\n"
      "  localparam int R2 = A2;\n"
      "  localparam int R3 = N::L;\n"
      "  localparam int R4 = F#()::A;\n"
      "  localparam int R5 = F#()::L;\n"
      "  localparam int R6 = F#(2)::A;\n"
      "  localparam int R7 = $bits(v);\n"
      "  localparam int R8 = f(A0);\n"
      "endmodule\n",
      {{"R1", 11},
       {"R2", 23},
       {"R3", 9},
       {"R4", 13},
       {"R5", 19},
       {"R6", 5},
       {"R7", 12},
       {"R8", 4}});
}

TEST(ConstantFunctionCallElaboration,
     AUnitScopedCallNeverReachesTheModulesFunction) {
  const std::string kSrc =
      "module m;\n"
      "  function automatic int g(int n); return n; endfunction\n"
      "  function automatic int f(int n); return $unit::g(n) + 1; "
      "endfunction\n"
      "  localparam int P = f(2);\n"
      "endmodule\n";
  ElabFixture f;
  auto* design = ElaborateSrc(kSrc, f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "undeclared identifier '$unit::g'",
                            LineHolding(kSrc, "$unit::g"), "3.12.1"));
  EXPECT_NE(ResolvedParam(design, "P"), 3);
}

TEST(ConstantFunctionCallElaboration,
     AnArgumentNamesAConstantDeclaredOutsideTheModule) {
  ExpectFolded(
      "package p;\n"
      "  localparam int P = 3;\n"
      "  typedef enum {PA = 6} pe;\n"
      "endpackage\n"
      "package q;\n"
      "  localparam int Q = 4;\n"
      "endpackage\n"
      "localparam int A0 = 5;\n"
      "typedef enum {UA = 7} ue;\n"
      "module m;\n"
      "  import p::PA;\n"
      "  import q::*;\n"
      "  typedef enum {MA = 9} me;\n"
      "  function automatic int f(int x); return x * 10 + 1; endfunction\n"
      "  localparam int R1 = f(A0);\n"
      "  localparam int R2 = f(p::P);\n"
      "  localparam int R3 = f(PA);\n"
      "  localparam int R4 = f(Q);\n"
      "  localparam int R5 = f(UA);\n"
      "  localparam int R6 = f(MA);\n"
      "  localparam int R7 = f(p::PA);\n"
      "  localparam int R8 = f(A0 + Q);\n"
      "  logic [f(A0):0] v;\n"
      "  localparam int R9 = $bits(v);\n"
      "  if (f(A0) == 51) begin : g\n"
      "    localparam int R10 = f(Q);\n"
      "  end\n"
      "endmodule\n",
      {{"R1", 51},
       {"R2", 31},
       {"R3", 61},
       {"R4", 41},
       {"R5", 71},
       {"R6", 91},
       {"R7", 61},
       {"R8", 91},
       {"R9", 52},
       {"R10", 41}});
}

TEST(ConstantFunctionCallElaboration,
     AnArgumentNamesAConstantOrGenvarOfItsGenerateBlock) {
  ExpectFolded(
      "module m;\n"
      "  function automatic int f(int x); return x * 10 + 1; endfunction\n"
      "  if (1) begin : a\n"
      "    localparam int LA = 2;\n"
      "    typedef enum {EA = 3} e;\n"
      "    localparam int R1 = f(LA);\n"
      "    localparam int R2 = f(EA);\n"
      "    if (f(LA) == 21) begin : b\n"
      "      localparam int R3 = f(LA + 1);\n"
      "      localparam int R4 = f(EA + 1);\n"
      "    end\n"
      "  end\n"
      "  for (genvar i = 4; i < 5; i = i + 1) begin : l\n"
      "    localparam int R5 = f(i);\n"
      "  end\n"
      "  for (genvar k = 0; f(k) < 11; k = k + 1) begin : n\n"
      "    localparam int R6 = f(k + 1);\n"
      "  end\n"
      "endmodule\n",
      {{"R1", 21}, {"R2", 31}, {"R3", 31}, {"R4", 41}, {"R5", 41}, {"R6", 11}});
}

TEST(ConstantFunctionCallElaboration,
     AnArgumentNamingWhatHidesAUnitConstantIsReported) {
  constexpr std::string_view kNotConstant =
      "constant function call 'f' has a non-constant argument";
  ExpectReported(
      "localparam int A0 = 5;\n"
      "localparam int A1 = 5;\n"
      "localparam int A2 = 5;\n"
      "localparam int A3 = 5;\n"
      "module m(input int A2);\n"
      "  int A0;\n"
      "  wire [3:0] A1;\n"
      "  function automatic int f(int x); return x; endfunction\n"
      "  localparam int VR = f(A0);\n"
      "  localparam int NT = f(A1);\n"
      "  localparam int PT = f(A2);\n"
      "  if (1) begin : g\n"
      "    logic [3:0] A3;\n"
      "    localparam int GR = f(A3);\n"
      "  end\n"
      "endmodule\n",
      {{"int VR =", kNotConstant},
       {"int NT =", kNotConstant},
       {"int PT =", kNotConstant},
       {"int GR =", kNotConstant}});
}

TEST(ConstantFunctionCallElaboration,
     ACallInAnyExpressionOfAGenerateSchemeIsJudged) {
  constexpr std::string_view kBreaksALimit =
      "constant function 'r' references identifier 's' that is not a "
      "parameter, function name, or local declaration";
  constexpr std::string_view kNotConstant =
      "constant function call 'f' has a non-constant argument";
  ExpectReported(
      "module m;\n"
      "  int s;\n"
      "  function automatic int r(int n); return n + s; endfunction\n"
      "  function automatic int f(int n); return n + 1; endfunction\n"
      "  if (0) begin : a1\n"
      "  end else if (r(1) == 0) begin : a2\n"
      "  end else if (f(s) == 0) begin : a3\n"
      "  end\n"
      "  case (3)\n"
      "    r(2): begin : b1\n"
      "    end\n"
      "    1, f(s): begin : b2\n"
      "    end\n"
      "    default: begin : b3\n"
      "    end\n"
      "  endcase\n"
      "  for (genvar i = r(3); i < 2; i = i + 1) begin : c1\n"
      "  end\n"
      "  for (genvar j = 0; j < 2; j = j + r(4)) begin : c2\n"
      "  end\n"
      "endmodule\n",
      {{"r(1)", kBreaksALimit},
       {"f(s) == 0", kNotConstant},
       {"r(2)", kBreaksALimit},
       {"1, f(s)", kNotConstant},
       {"r(3)", kBreaksALimit},
       {"r(4)", kBreaksALimit}});
}

TEST(ConstantFunctionCallElaboration, ACallInABlockAfterAnElseIfIsJudged) {
  constexpr std::string_view kBreaksALimit =
      "constant function 'r' references identifier 's' that is not a "
      "parameter, function name, or local declaration";
  ExpectReported(
      "module m;\n"
      "  int s;\n"
      "  function automatic int r(int n); return n + s; endfunction\n"
      "  if (0) begin : a1\n"
      "  end else if (0) begin : a2\n"
      "    localparam int R1 = r(1);\n"
      "  end else begin : a3\n"
      "    localparam int R2 = r(2);\n"
      "  end\n"
      "  if (0) begin : b1\n"
      "  end else if (0) begin : b2\n"
      "  end else if (1) begin : b3\n"
      "    localparam int R3 = r(3);\n"
      "  end\n"
      "endmodule\n",
      {{"int R1 =", kBreaksALimit},
       {"int R2 =", kBreaksALimit},
       {"int R3 =", kBreaksALimit}});
}

TEST(ConstantFunctionCallElaboration,
     ACallInASelectOrAReplicationCountIsJudged) {
  constexpr std::string_view kBreaksALimit =
      "constant function 'r' references identifier 's' that is not a "
      "parameter, function name, or local declaration";
  constexpr std::string_view kNotConstant =
      "constant function call 'f' has a non-constant argument";
  ExpectReported(
      "module m;\n"
      "  int s;\n"
      "  localparam logic [7:0] P = 8'hA5;\n"
      "  function automatic int r(int n); return n + s; endfunction\n"
      "  function automatic int f(int n); return n + 1; endfunction\n"
      "  localparam logic R1 = P[r(1)];\n"
      "  localparam logic [1:0] R2 = P[r(2)+:2];\n"
      "  localparam logic [3:0] R3 = P[f(s):0];\n"
      "  localparam logic [3:0] R4 = {r(4){1'b1}};\n"
      "endmodule\n",
      {{"logic R1 =", kBreaksALimit},
       {"R2 =", kBreaksALimit},
       {"R3 =", kNotConstant},
       {"R4 =", kBreaksALimit}});
}

TEST(ConstantFunctionCallElaboration,
     ACallWithinTheLimitsIsAcceptedInEachOfThosePlaces) {
  ExpectFolded(
      "module m;\n"
      "  localparam logic [7:0] P = 8'h20;\n"
      "  function automatic int f(int n); return n * 10 + 1; endfunction\n"
      "  function automatic int h(int n); return n + 1; endfunction\n"
      "  if (f(1) == 0) begin : a1\n"
      "  end else if (f(1) == 2) begin : a2\n"
      "  end else if (f(1) == 11) begin : a3\n"
      "    localparam int R1 = f(2);\n"
      "  end\n"
      "  if (0) begin : b1\n"
      "  end else if (f(0) == 0) begin : b2\n"
      "  end else begin : b3\n"
      "    localparam int R2 = f(3);\n"
      "  end\n"
      "  case (41)\n"
      "    f(1), f(4): begin : c1\n"
      "      localparam int R3 = f(5);\n"
      "    end\n"
      "    default: begin : c2\n"
      "      localparam int R4 = f(6);\n"
      "    end\n"
      "  endcase\n"
      "  for (genvar i = f(0); i < 20; i = i + f(1)) begin : d1\n"
      "    if (i == 12) begin : d2\n"
      "      localparam int R5 = f(i);\n"
      "    end\n"
      "  end\n"
      "  localparam int R6 = P[h(4)];\n"
      "  localparam int R7 = {h(1){2'b01}};\n"
      "endmodule\n",
      {{"R1", 21},
       {"R2", 31},
       {"R3", 51},
       {"R4", -1},
       {"R5", 121},
       {"R6", 1},
       {"R7", 5}});
}

}  // namespace
