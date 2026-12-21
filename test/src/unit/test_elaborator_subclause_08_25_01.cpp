#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string_view>
#include <utility>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_literal_dims.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"

using namespace delta;

namespace {

TEST(ParameterizedScopeResolutionElaboration,
     SpecificSpecializationAccessesTypeParamOk) {
  EXPECT_TRUE(
      ElabOk("class C #(type T = int);\n"
             "endclass\n"
             "module m;\n"
             "  C#(integer)::T x;\n"
             "endmodule\n"));
}

TEST(ParameterizedScopeResolutionElaboration,
     BothClassAndLocalParamsAccessibleOk) {
  EXPECT_TRUE(
      ElabOk("class C #(int p = 1);\n"
             "  parameter int q = 5;\n"
             "endclass\n"
             "module m;\n"
             "  int a, b;\n"
             "  initial begin\n"
             "    a = C#()::p;\n"
             "    b = C#()::q;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ParameterizedScopeResolutionElaboration,
     OutOfBlockMethodForParameterizedClassOk) {
  EXPECT_TRUE(
      ElabOk("class C #(int p = 1);\n"
             "  extern static function int f();\n"
             "endclass\n"
             "function int C::f();\n"
             "  return p;\n"
             "endfunction\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(ParameterizedScopeResolutionElaboration, MultipleSpecializationsAccessOk) {
  EXPECT_TRUE(
      ElabOk("class C #(int p = 1);\n"
             "  parameter int q = 5;\n"
             "endclass\n"
             "module m;\n"
             "  int a, b;\n"
             "  initial begin\n"
             "    a = C#(3)::p;\n"
             "    b = C#(7)::p;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ParameterizedScopeResolutionElaboration, UnadornedScopeOutsideIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  initial result = C::q;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 6, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedScopeInContAssignIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  assign result = C::q;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 6, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedScopeInNestedExprIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  initial result = 1 + C::q;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 6, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedScopeInAlwaysCombIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  always_comb result = C::q;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 6, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration, UnadornedScopeInsideClassOk) {
  EXPECT_TRUE(
      ElabOk("class C #(int p = 1);\n"
             "  parameter int q = 5;\n"
             "  static function int g();\n"
             "    return C::q;\n"
             "  endfunction\n"
             "endclass\n"
             "module m;\n"
             "endmodule\n"));
}

TEST(ParameterizedScopeResolutionElaboration,
     SpecializationParameterFoldsInsideAGenerateBlock) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C #(parameter int p = 1);\n"
      "endclass\n"
      "module m;\n"
      "  generate\n"
      "    if (1) begin : a\n"
      "      localparam int W = C#(4)::p;\n"
      "    end\n"
      "  endgenerate\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  const auto* w = FindParam(design, "m", "W");
  ASSERT_NE(w, nullptr);
  EXPECT_TRUE(w->is_resolved);
  EXPECT_EQ(w->resolved_value, 4);
}

TEST(ParameterizedScopeResolutionElaboration, UnadornedScopeInForkArmIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  initial fork\n"
      "    result = C::q;\n"
      "  join\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 7, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedScopeInForInitializationIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  int i;\n"
      "  initial for (result = C::q; i < 2; i = i + 1) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 7, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration, UnadornedScopeInForStepIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  int i;\n"
      "  initial for (i = 0; i < 2; result = C::q) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 7, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedScopeInAssertionPassStmtIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  initial assert (1) result = C::q;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 6, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedScopeInAssertionFailStmtIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  initial assert (1) else result = C::q;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 6, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedScopeInRandcaseItemIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  initial begin\n"
      "    randcase\n"
      "      1 : result = C::q;\n"
      "    endcase\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 8, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedScopeInRandsequenceCodeBlockIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module m;\n"
      "  int result;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { result = C::q; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 8, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedScopeInAVariableDeclarationInitializerIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "endclass\n"
      "module m;\n"
      "  int x = C::p;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "used as scope resolution prefix for parameterized class", 4, "8.25.1"));
}

TEST(ParameterizedScopeResolutionElaboration,
     ExplicitDefaultSpecializationInAVariableDeclarationInitializerOk) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "endclass\n"
      "module m;\n"
      "  int x = C#()::p;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ParameterizedScopeResolutionElaboration,
     UnadornedPrefixOutsideTheClassIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  static function int f(); return p; endfunction\n"
      "endclass\n"
      "package q;\n"
      "  int a = C::p;\n"
      "  task t(output int o); o = C::p; endtask endpackage\n"
      "class D;\n"
      "  function int g(); return C::f(); endfunction\n"
      "  class N; function int n(); return C::p; endfunction endclass\n"
      "endclass\n"
      "class E #(int r = 2);\n"
      "  function int own(); return E::r; endfunction\n"
      "  class I; function int i(); return E::r; endfunction endclass\n"
      "endclass\n"
      "module m;\n"
      "  function int h(); return C::p; endfunction\n"
      "  int ok = C#()::p;\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {5, 6, 8, 9, 16}) {
    EXPECT_TRUE(ReportedError(diags,
                              "unadorned name 'C' used as scope resolution "
                              "prefix for parameterized class",
                              kLine, "8.25.1"))
        << kLine;
  }
  for (const int kLine : {12, 13, 17}) {
    EXPECT_FALSE(ReportedError(diags, "unadorned name", kLine, "8.25.1"))
        << kLine;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     ATypeBehindAnUnadornedPrefixOutsideTheClassIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  typedef int T;\n"
      "  C::T own;\n"
      "  class N; C::T n; endclass\n"
      "  extern function C::T f(C::T a);\n"
      "endclass\n"
      "function C::T C::f(C::T a); return a; endfunction\n"
      "package q; typedef C::T qt; endpackage\n"
      "class D;\n"
      "  C::T d;\n"
      "  function void g(C::T a); endfunction\n"
      "endclass\n"
      "module m;\n"
      "  C::T x;\n"
      "  C#()::T y;\n"
      "  C#(3)::T z;\n"
      "  initial begin C::T b; end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const char* const kMessage =
      "unadorned name 'C' used as scope resolution prefix for parameterized "
      "class";
  for (const int kLine : {8, 10, 11, 14, 17}) {
    EXPECT_TRUE(ReportedError(diags, kMessage, kLine, "8.25.1")) << kLine;
  }
  for (const int kLine : {3, 4, 5, 7, 15, 16}) {
    EXPECT_FALSE(ReportedError(diags, kMessage, kLine, "8.25.1")) << kLine;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     SubroutineDeclarationsTakeTheSpecializationsDimensions) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "class C #(int p = 1);\n"
      "  typedef int t [p];\n"
      "  typedef logic [p-1:0] w;\n"
      "endclass\n"
      "module m;\n"
      "  localparam int p = 9;\n"
      "  function automatic C#(5)::t g(C#(4)::t a, C#(4)::w b);\n"
      "    C#(3)::t v;\n"
      "    v[0] = a[0] + b;\n"
      "    return '{default: v[0]};\n"
      "  endfunction\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  ASSERT_EQ(design->top_modules[0]->function_decls.size(), 1u);
  const ModuleItem* g = design->top_modules[0]->function_decls[0];
  ASSERT_EQ(g->func_args.size(), 2u);
  ASSERT_FALSE(g->func_body_stmts.empty());
  EXPECT_EQ(LiteralElementCount(g->return_array_dims), 5u);
  EXPECT_EQ(LiteralElementCount(g->func_args[0].unpacked_dims), 4u);
  EXPECT_TRUE(g->func_args[1].unpacked_dims.empty());
  EXPECT_EQ(LiteralElementCount(g->func_body_stmts[0]->var_unpacked_dims), 3u);
}

TEST(ParameterizedScopeResolutionElaboration,
     OrderedValuesPassOverALocalParameterOfTheHeader) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "class C #(int A = 1, localparam int B = 2, parameter int D = 3);\n"
      "endclass\n"
      "class E #(int A = 1, localparam int B = 2, parameter type T = int,\n"
      "          parameter logic [3:0] D = 3);\n"
      "endclass\n"
      "module m;\n"
      "  localparam int QA = C#(5, 6)::A;\n"
      "  localparam int QB = C#(5, 6)::B;\n"
      "  localparam int QD = C#(5, 6)::D;\n"
      "  localparam int RD = E#(5, byte, 7)::D;\n"
      "  logic [E#(5, byte, 1'bx)::D:0] v;\n"
      "  logic [E#(5, byte, 2)::D:0] w;\n"
      "  localparam int QX = C#(5, 6, 7)::A;\n"
      "  E#(5, byte, 7) h;\n"
      "endmodule\n"
      "class F extends E#(5, byte, 7);\n"
      "endclass\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "QA"), 5);
  EXPECT_EQ(ParamValue(design, "QB"), 2);
  EXPECT_EQ(ParamValue(design, "QD"), 6);
  EXPECT_EQ(ParamValue(design, "RD"), 7);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "packed dimension range shall not contain x or z",
                            11, "7.4.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "too many positional parameter overrides for "
                            "class 'C': 3 provided, 2 allowed",
                            13, "23.10.2.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(ParameterizedScopeResolutionElaboration,
     AParameterThroughASpecializationTakesItsDeclaredType) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "typedef bit [7:0] T;\n"
      "typedef logic [3:0] nib_t;\n"
      "class O #(type T = logic [3:0], int W = 4, type U = logic [W-1:0],\n"
      "          type V = T);\n"
      "  localparam T OT = 100;\n"
      "  localparam T [1:0] OD = 1000;\n"
      "  localparam U OU = 100;\n"
      "  localparam V OV = 100;\n"
      "  typedef T [1:0] pair_t;\n"
      "  localparam pair_t OP = 1000;\n"
      "  class I;\n"
      "    localparam T IT = 100;\n"
      "  endclass\n"
      "endclass\n"
      "class P #(type X = T, type T = logic [3:0]);\n"
      "  localparam X PX = 300;\n"
      "endclass\n"
      "class Q #(type T = nib_t);\n"
      "  localparam T [1:0] QD = 300;\n"
      "endclass\n"
      "class E #(type T = logic [3:0], T V = 100);\n"
      "endclass\n"
      "class D #(logic [3:0] DL = 4'd0);\n"
      "  localparam int BL = DL + 1;\n"
      "endclass\n"
      "class N #(type T);\n"
      "  localparam T X = 5;\n"
      "endclass\n"
      "module m;\n"
      "  localparam int K = 5;\n"
      "  localparam int A1 = O#()::OT;\n"
      "  localparam int A2 = O#(bit [5:0])::OT;\n"
      "  localparam int A3 = O#(byte)::OT;\n"
      "  localparam int A4 = O#(.T(bit [2:0]))::OT;\n"
      "  localparam int A5 = O#()::OD;\n"
      "  localparam int A6 = O#(bit [2:0])::OD;\n"
      "  localparam int A7 = O#(logic [3:0], 6)::OU;\n"
      "  localparam int A8 = O#()::OU;\n"
      "  localparam int A9 = O#()::I::IT;\n"
      "  localparam int A10 = O#(logic [K:0])::OT;\n"
      "  localparam int A11 = O#()::OV;\n"
      "  localparam int A12 = O#(bit [5:0])::OV;\n"
      "  localparam int A13 = O#()::OP;\n"
      "  localparam int A14 = O#(bit [2:0])::OP;\n"
      "  localparam int P1 = P#()::PX;\n"
      "  localparam int P2 = P#(.T(bit [1:0]))::PX;\n"
      "  localparam int Q1 = Q#()::QD;\n"
      "  localparam int B1 = E#()::V;\n"
      "  localparam int B2 = E#(bit [5:0])::V;\n"
      "  localparam int B3 = E#(bit [5:0], 200)::V;\n"
      "  localparam int B4 = E#(byte, 200)::V;\n"
      "  localparam int B5 = E#(logic [K:0], 200)::V;\n"
      "  localparam int B6 = E#(bit [K:0])::V;\n"
      "  localparam int C1 = D#(100)::DL;\n"
      "  localparam int C2 = D#(100)::BL;\n"
      "  localparam int N1 = N#(bit [1:0])::X;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{
           {"A1", 4},   {"A2", 36},  {"A3", 100},  {"A4", 4},   {"A5", 232},
           {"A6", 40},  {"A7", 36},  {"A8", 4},    {"A9", 4},   {"A10", 36},
           {"A11", 4},  {"A12", 36}, {"A13", 232}, {"A14", 40}, {"P1", 44},
           {"P2", 44},  {"Q1", 44},  {"B1", 4},    {"B2", 36},  {"B3", 8},
           {"B4", -56}, {"B5", 8},   {"B6", 36},   {"C1", 4},   {"C2", 5},
           {"N1", 1}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     AParameterTypedThroughItsOwnClassNameTakesTheSpecializationsType) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "package q;\n"
      "  typedef logic [2:0] w_t;\n"
      "endpackage\n"
      "class C #(type T = logic [7:0]);\n"
      "  typedef logic [1:0] v;\n"
      "  typedef logic [5:0] u;\n"
      "  localparam C::T R = 300;\n"
      "  localparam C::u S = 100;\n"
      "  localparam T U = 300;\n"
      "  localparam q::w_t W = 13;\n"
      "endclass\n"
      "class O;\n"
      "  class N #(type T = logic [7:0]);\n"
      "    localparam N::T R = 300;\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  class D #(type T = logic [7:0]);\n"
      "    localparam D::T R = 300;\n"
      "  endclass\n"
      "  localparam int Z1 = C#(logic [3:0])::R;\n"
      "  localparam int Z2 = C#()::R;\n"
      "  localparam int Z3 = C#(logic [3:0])::S;\n"
      "  localparam int Z4 = C#(logic [3:0])::U;\n"
      "  localparam int Z5 = C#()::W;\n"
      "  localparam int Z6 = O::N#()::R;\n"
      "  localparam int Z7 = D#()::R;\n"
      "  localparam int Z8 = C#(logic [3:0])::W;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{{"Z1", 12},
                                                                   {"Z2", 44},
                                                                   {"Z3", 36},
                                                                   {"Z4", 12},
                                                                   {"Z5", 5},
                                                                   {"Z6", 44},
                                                                   {"Z7", 44},
                                                                   {"Z8", 5}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     NestedClassThroughASpecializationTakesItsArguments) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "class O #(int K = 1, type T = logic [3:0]);\n"
      "  localparam int OK = K * 2;\n"
      "  class C #(int P = K + 10);\n"
      "    localparam int Q = P + OK;\n"
      "  endclass\n"
      "  class I;\n"
      "    localparam int X = K + 10;\n"
      "    localparam T IT = 100;\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  localparam int N1 = O#(5)::C#(2)::P;\n"
      "  localparam int N2 = O#(5)::C#()::P;\n"
      "  localparam int N3 = O#(5)::C#(2)::Q;\n"
      "  localparam int N4 = O#(5)::I::X;\n"
      "  localparam int N5 = O#(.T(bit [5:0]))::I::IT;\n"
      "  localparam int N6 = O#()::C#()::P;\n"
      "  localparam int N7 = O#()::C#(3)::Q;\n"
      "  localparam int N8 = O#(5)::C#(.P(4))::Q;\n"
      "  localparam int N9 = O#(5)::C#()::Q;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{
           {"N1", 2},
           {"N2", 15},
           {"N3", 12},
           {"N4", 15},
           {"N5", 36},
           {"N6", 11},
           {"N7", 5},
           {"N8", 14},
           {"N9", 25}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     AUnitConstantReadsTheSpecializationItNames) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C #(parameter P = 3);\n"
      "  localparam L = P + 1;\n"
      "endclass\n"
      "parameter Q = C#(2)::P;\n"
      "localparam int QL = C#(2)::L;\n"
      "typedef logic [C#(5)::P:0] t;\n"
      "class R #(parameter X = C#(2)::P);\n"
      "  localparam Y = C#(7)::L;\n"
      "endclass\n"
      "module m;\n"
      "  localparam int N1 = Q;\n"
      "  localparam int N2 = QL;\n"
      "  localparam int N3 = R#()::X;\n"
      "  localparam int N4 = R#()::Y;\n"
      "  localparam int N5 = $bits(t);\n"
      "  localparam int N6 = C#()::P;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{
           {"N1", 2}, {"N2", 3}, {"N3", 2}, {"N4", 8}, {"N5", 6}, {"N6", 3}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     LocalParameterThroughAHandleIsReadButIsNoConstant) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int p = 1);\n"
      "  parameter int q = 5;\n"
      "endclass\n"
      "module top;\n"
      "  typedef C T;\n"
      "  T obj = new();\n"
      "  int u = obj.q;\n"
      "  bit arr[obj.q];\n"
      "  localparam int LQ = obj.q;\n"
      "  int r1;\n"
      "  initial r1 = u;\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(
      diags, "the range of 'arr' contains a hierarchical reference", 8,
      "11.2.1"));
  EXPECT_TRUE(ReportedError(
      diags, "parameter 'LQ' value contains a hierarchical reference", 9,
      "6.20.2"));
  EXPECT_FALSE(ErrorOnLine(diags, 7));
}

TEST(ParameterizedScopeResolutionElaboration,
     EnumerationConstantsTakeTheSpecializationsArguments) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "class C #(parameter P = 1);\n"
      "  typedef enum int {E = 5, F = P + 10, H, G[2] = P + 20} e_t;\n"
      "  localparam int L = E + P;\n"
      "  localparam int M = F * 2;\n"
      "endclass\n"
      "class D #(parameter P = 1);\n"
      "  static enum int {S = P + 3, U} s;\n"
      "  localparam int L = U * 2;\n"
      "endclass\n"
      "class Q #(parameter P = 1);\n"
      "  typedef struct {\n"
      "    enum logic [3:0] {A = P + 3, B} x;\n"
      "    enum logic [3:0] {K, J} y;\n"
      "  } s_t;\n"
      "endclass\n"
      "module m;\n"
      "  localparam int N1 = C#(2)::E;\n"
      "  localparam int N2 = C#(2)::F;\n"
      "  localparam int N3 = C#(2)::H;\n"
      "  localparam int N4 = C#(2)::G1;\n"
      "  localparam int N5 = C#(2)::L;\n"
      "  localparam int N6 = C#(2)::M;\n"
      "  localparam int N7 = C#()::F;\n"
      "  localparam int N8 = C#()::H;\n"
      "  localparam int N9 = C#()::G1;\n"
      "  localparam int N10 = C#()::L;\n"
      "  localparam int N11 = C#()::M;\n"
      "  localparam int N12 = D#(2)::U;\n"
      "  localparam int N13 = D#(2)::L;\n"
      "  localparam int N14 = D#()::U;\n"
      "  localparam int N15 = Q#(2)::A;\n"
      "  localparam int N16 = Q#(2)::J;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{
           {"N1", 5},
           {"N2", 12},
           {"N3", 13},
           {"N4", 23},
           {"N5", 7},
           {"N6", 24},
           {"N7", 11},
           {"N8", 12},
           {"N9", 22},
           {"N10", 6},
           {"N11", 22},
           {"N12", 6},
           {"N13", 12},
           {"N14", 5},
           {"N15", 5},
           {"N16", 1}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     HeaderEnumerationConstantsTakeTheArgumentsBeforeThem) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "class C #(parameter int P = 1,\n"
      "          parameter enum int {A = P + 4, B} X = B,\n"
      "          parameter int Q = A + P);\n"
      "endclass\n"
      "module m;\n"
      "  localparam int N1 = C#(3)::A;\n"
      "  localparam int N2 = C#(3)::X;\n"
      "  localparam int N3 = C#(3)::Q;\n"
      "  localparam int N4 = C#()::X;\n"
      "  localparam int N5 = C#()::Q;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{
           {"N1", 7}, {"N2", 8}, {"N3", 10}, {"N4", 6}, {"N5", 6}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     EnumerationConstantsOfTheEnclosingSpecializationAreRead) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "class O #(parameter K = 1);\n"
      "  typedef enum int {OE = K + 30, OF} o_t;\n"
      "  class C #(parameter P = 1);\n"
      "    typedef enum int {E = P + 5, F = OF + P} e_t;\n"
      "    localparam int L = E + OE;\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  localparam int N1 = O#(5)::C#(2)::L;\n"
      "  localparam int N2 = O#(5)::C#(2)::F;\n"
      "  localparam int N3 = O#(5)::C#()::F;\n"
      "  localparam int N4 = O#()::C#(2)::L;\n"
      "  localparam int N5 = O#()::C#()::F;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{
           {"N1", 42}, {"N2", 38}, {"N3", 37}, {"N4", 38}, {"N5", 33}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     AClassesOwnNamesComeBeforeThoseAroundItInItsEnumerations) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "parameter P = 40;\n"
      "class C #(parameter P = 1);\n"
      "  typedef enum int {E = 5, F = P + 10} e_t;\n"
      "  localparam int L = E + P;\n"
      "endclass\n"
      "class N;\n"
      "  localparam int P = 1;\n"
      "  typedef enum int {E = 5, F = P + 10} e_t;\n"
      "  localparam int M = F + 1;\n"
      "endclass\n"
      "module m;\n"
      "  localparam int E = 100;\n"
      "  class MC #(parameter P = 1);\n"
      "    typedef enum int {E = 5, F = P + 10} e_t;\n"
      "    localparam int L = E + P;\n"
      "  endclass\n"
      "  localparam int N1 = C#()::F;\n"
      "  localparam int N2 = C#(2)::F;\n"
      "  localparam int N3 = C#(2)::L;\n"
      "  localparam int N4 = N::F;\n"
      "  localparam int N5 = N::M;\n"
      "  localparam int N6 = MC#(2)::L;\n"
      "  localparam int N7 = MC#()::F;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{
           {"N1", 11},
           {"N2", 12},
           {"N3", 7},
           {"N4", 11},
           {"N5", 12},
           {"N6", 7},
           {"N7", 11}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     EnumerationConstantsSizeWhatTheirReadersDeclare) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "class C #(parameter P = 1);\n"
      "  typedef enum logic [7:0] {E = 5, F = P + 10} e_t;\n"
      "  localparam int L = E + P;\n"
      "endclass\n"
      "class D #(parameter P = 1);\n"
      "  typedef shortint h_t;\n"
      "  typedef enum h_t {G = 5, H = P + 10} e_t;\n"
      "endclass\n"
      "module sub #(parameter int W = 0);\n"
      "endmodule\n"
      "module m;\n"
      "  logic [C#(2)::F-1:0] v;\n"
      "  int a [C#(2)::L];\n"
      "  if (C#(2)::F == 12) begin : g\n"
      "    logic picked;\n"
      "  end\n"
      "  sub #(.W(C#(2)::F + 1)) u();\n"
      "  localparam int N1 = {1'b1, C#(2)::F};\n"
      "  localparam int N2 = {1'b1, D#(2)::H};\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{
           {"N1", 268}, {"N2", 65548}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
  const RtlirVariable* v = FindVar(design, "m", "v");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->width, 12u);
  const RtlirVariable* a = FindVar(design, "m", "a");
  ASSERT_NE(a, nullptr);
  EXPECT_EQ(a->unpacked_size, 7u);
  EXPECT_EQ(CountVarsEndingIn(design, "m", "picked"), 1u);
  const RtlirParamDecl* w = FindParam(design, "sub", "W");
  ASSERT_NE(w, nullptr);
  EXPECT_EQ(w->resolved_value, 13);
}

TEST(ParameterizedScopeResolutionElaboration,
     AUnitConstantTakesASpecializationsRealOrStringOrAPackagesFunction) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(
      "package p;\n"
      "  function automatic int f(int x); return x + 1; endfunction\n"
      "endpackage\n"
      "class C #(parameter B = 1);\n"
      "  localparam real X = B + 0.5;\n"
      "  localparam string S = \"ab\";\n"
      "endclass\n"
      "function automatic real half(int x); return x / 2.0; endfunction\n"
      "localparam int A = p::f(1);\n"
      "localparam int AA = p::f(A);\n"
      "class N;\n"
      "  localparam int L = p::f(4);\n"
      "endclass\n"
      "localparam real UX = C#(2)::X;\n"
      "localparam real UF = half(9);\n"
      "localparam string US = C#(2)::S;\n"
      "module m;\n"
      "  function automatic int g(int x); return x * 3; endfunction\n"
      "  function automatic real own(int UX); return UX; endfunction\n"
      "  logic [A:0] v;\n"
      "  localparam int N1 = A;\n"
      "  localparam int N2 = AA;\n"
      "  localparam int N3 = N::L;\n"
      "  localparam int N4 = $bits(v);\n"
      "  localparam int N5 = g(C#(2)::B);\n"
      "  localparam real RX = UX;\n"
      "  localparam real RF = UF * 2 + UX;\n"
      "  localparam int IX = UX;\n"
      "  localparam real RL = own(3);\n"
      "  for (genvar UX = 3; UX < 4; UX++) begin : b\n"
      "    localparam real RG = UX;\n"
      "  end\n"
      "  localparam string RS = US;\n"
      "  sub u();\n"
      "endmodule\n"
      "module sub;\n"
      "  typedef enum {UX = 7} e_t;\n"
      "  localparam real RE = UX;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, int64_t>>{
           {"N1", 2}, {"N2", 3}, {"N3", 5}, {"N4", 3}, {"N5", 6}, {"IX", 3}}) {
    EXPECT_EQ(ParamValue(design, kName), kValue) << kName;
  }
  for (const auto& [kName, kValue] :
       std::initializer_list<std::pair<std::string_view, double>>{
           {"RX", 2.5}, {"RF", 11.5}, {"RL", 3.0}, {"RG", 3.0}}) {
    const RtlirParamDecl* real = FindParam(design, "m", kName);
    ASSERT_NE(real, nullptr) << kName;
    EXPECT_DOUBLE_EQ(real->resolved_real, kValue) << kName;
  }
  const RtlirParamDecl* chars = FindParam(design, "m", "RS");
  ASSERT_NE(chars, nullptr);
  EXPECT_EQ(chars->resolved_string, "ab");
  const RtlirParamDecl* hidden = FindParam(design, "sub", "RE");
  ASSERT_NE(hidden, nullptr);
  EXPECT_DOUBLE_EQ(hidden->resolved_real, 7.0);
}

}  // namespace
