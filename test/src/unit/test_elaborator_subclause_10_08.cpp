#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <initializer_list>
#include <string_view>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(AssignmentLikeContext, ProceduralAssignmentTypesStructLiteralFromLHS) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
             "  ab_t s;\n"
             "  initial s = '{8'h11, 8'h22};\n"
             "endmodule\n"));
}

TEST(AssignmentLikeContext, ContinuousAssignmentTypesStructLiteralFromLHS) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
             "  ab_t s;\n"
             "  assign s = '{8'h11, 8'h22};\n"
             "endmodule\n"));
}

TEST(AssignmentLikeContext, ExplicitTypedParameterDefaultIsAssignmentLike) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
             "  parameter ab_t P = '{8'h11, 8'h22};\n"
             "endmodule\n"));
}

TEST(AssignmentLikeContext, InputPortConnectionTypesStructLiteralFromPort) {
  EXPECT_TRUE(
      ElabOk("module inner(input struct packed {\n"
             "  logic [7:0] a; logic [7:0] b;\n"
             "} p);\n"
             "endmodule\n"
             "module t;\n"
             "  inner u(.p('{8'h11, 8'h22}));\n"
             "endmodule\n"));
}

TEST(AssignmentLikeContext, InputPortConnectionTypesPatternFromStructTypedef) {
  EXPECT_TRUE(
      ElabOk("typedef struct { logic [7:0] a; logic [7:0] b; } pair_t;\n"
             "module inner(input pair_t p);\n"
             "endmodule\n"
             "module t;\n"
             "  inner u(.p('{8'h11, 8'h22}));\n"
             "endmodule\n"));
}

TEST(AssignmentLikeContext, InputPortConnectionTypesPatternFromArrayTypedef) {
  EXPECT_TRUE(
      ElabOk("typedef logic [7:0] arr_t [2];\n"
             "module inner(input arr_t q);\n"
             "endmodule\n"
             "module t;\n"
             "  inner u(.q('{8'h33, 8'h44}));\n"
             "endmodule\n"));
}

TEST(AssignmentLikeContext,
     InputPortConnectionTypesPatternThroughTypedefChain) {
  EXPECT_TRUE(
      ElabOk("typedef logic [7:0] arr_t [2];\n"
             "typedef arr_t arr2_t;\n"
             "module inner(input arr2_t q);\n"
             "endmodule\n"
             "module t;\n"
             "  inner u(.q('{8'h55, 8'h66}));\n"
             "endmodule\n"));
}

TEST(AssignmentLikeContext, InputPortConnectionTypesPatternFromPackedArray) {
  ElabFixture f;
  ElaborateSrc(
      "typedef logic [1:0][3:0] T;\n"
      "typedef logic [3:0] nib_t;\n"
      "typedef nib_t [1:0] pair_t;\n"
      "module sub(input logic [1:0][3:0] a, input T b, input pair_t c);\n"
      "endmodule\n"
      "module top;\n"
      "  sub u(.a('{4'h1, 4'h2}), .b('{4'h3, 4'h4}), .c('{4'h5, 4'h6}));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(),
      "an assignment pattern cannot be connected to this port", 7, "10.8"));
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContext, UntypedPatternAsDefaultValueRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int row_t [0:1];\n"
      "  int a [0:1][0:1] = '{default: '{default: 1}};\n"
      "  int b [0:1][0:1];\n"
      "  wire [7:0] w [0:1][0:1];\n"
      "  assign w = '{0: '{8'h1, 8'h2}, default: '{8'h3, 8'h4}};\n"
      "  initial b = '{default: row_t'{default: 2}};\n"
      "  function automatic void f();\n"
      "    b = '{0: '{3, 4}, default: '{5, 6}};\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  constexpr std::string_view kMessage =
      "an untyped assignment pattern cannot be the value of a default key";
  for (uint32_t line : {3u, 6u, 9u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, line, "10.8"));
  }
  EXPECT_EQ(std::ranges::count_if(
                f.diag.Diagnostics(),
                [&](const Diagnostic& d) { return d.message == kMessage; }),
            3);
}

TEST(AssignmentLikeContext, AnUntypedDefaultValueIsReportedInEveryScope) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int pair_t [2];\n"
      "typedef int names_t [string];\n"
      "int uf [int][2] = '{default: '{4, 5}};\n"
      "int ug [int][2] = '{default: pair_t'{4, 5}};\n"
      "parameter int UI [int][string] = '{default: '{\"z\": 9}};\n"
      "parameter int UJ [int][string] = '{default: names_t'{\"z\": 9}};\n"
      "function automatic void uset();\n"
      "  int b [int][2];\n"
      "  b = '{0: '{3, 4}, default: '{5, 6}};\n"
      "  b = '{0: '{3, 4}, default: pair_t'{5, 6}};\n"
      "endfunction\n"
      "class UC;\n"
      "  int cf [int][2] = '{default: '{4, 5}};\n"
      "  static int cs [int][2] = '{default: '{4, 5}};\n"
      "  int cg [int][2] = '{default: pair_t'{4, 5}};\n"
      "  function void set();\n"
      "    cf = '{0: '{3, 4}, default: '{5, 6}};\n"
      "    cf = '{0: '{3, 4}, default: pair_t'{5, 6}};\n"
      "  endfunction\n"
      "endclass\n"
      "package pk;\n"
      "  typedef int pp_t [2];\n"
      "  typedef int pn_t [string];\n"
      "  int af [int][2] = '{default: '{4, 5}};\n"
      "  int ag [int][2] = '{default: pp_t'{4, 5}};\n"
      "  parameter int PI [int][string] = '{default: '{\"z\": 9}};\n"
      "  parameter int PJ [int][string] = '{default: pn_t'{\"z\": 9}};\n"
      "  task automatic pset();\n"
      "    int b [int][2];\n"
      "    b = '{0: '{3, 4}, default: '{5, 6}};\n"
      "    b = '{0: '{3, 4}, default: pp_t'{5, 6}};\n"
      "  endtask\n"
      "  class PC;\n"
      "    int cf [int][2] = '{default: '{4, 5}};\n"
      "    static int cs [int][2] = '{default: '{4, 5}};\n"
      "    int cg [int][2] = '{default: pp_t'{4, 5}};\n"
      "  endclass\n"
      "endpackage\n"
      "module t;\n"
      "  class MC;\n"
      "    int cf [int][2] = '{default: '{4, 5}};\n"
      "    static int cs [int][2] = '{default: '{4, 5}};\n"
      "    int cg [int][2] = '{default: pair_t'{4, 5}};\n"
      "    class N #(parameter int NP [int][2] = '{default: '{4, 5}},\n"
      "              parameter int NQ [int][2] = '{default: pair_t'{4, 5}});\n"
      "      int nf [int][2] = '{default: '{4, 5}};\n"
      "      int ng [int][2] = '{default: pair_t'{4, 5}};\n"
      "    endclass\n"
      "  endclass\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(
      diags,
      "an untyped assignment pattern cannot be the value of a default key",
      {3, 5, 9, 13, 14, 17, 24, 26, 30, 34, 35, 41, 42, 44, 46}, "10.8");
  ExpectNoErrorOn(diags, {4, 6, 10, 15, 18, 25, 27, 31, 36, 43, 45, 47});
}

TEST(AssignmentLikeContext, PatternOnPortOfScalarTypedefRejected) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int int_t;\n"
      "module sub(input int_t a);\n"
      "endmodule\n"
      "module top;\n"
      "  sub u(.a('{42}));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "an assignment pattern cannot be connected to this port", 5, "10.8"));
}

TEST(AssignmentLikeContext, SubroutineInputArgTypesStructLiteralFromFormal) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
             "  task consume(input ab_t s);\n"
             "  endtask\n"
             "  initial consume('{8'h11, 8'h22});\n"
             "endmodule\n"));
}

TEST(AssignmentLikeContext, InoutPortVariableConnectionRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module sub(inout wire [7:0] p);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] v;\n"
      "  sub u(.p(v));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'v' cannot be connected to inout port 'p'", 5, "23.3.3.3"));
}

TEST(AssignmentLikeContext, RefPortNetBindingRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module sub(ref logic [7:0] p);\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] w;\n"
      "  sub u(.p(w));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net 'w' cannot be connected to ref port 'p'", 5,
                            "23.3.3.2"));
}

TEST(AssignmentLikeContext, PatternOnAggregateOutputPort) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "typedef struct packed { logic [7:0] a; } one_t;\n"
      "module sub(output pair_t p); endmodule\n"
      "module io(inout pair_t p); endmodule\n"
      "module sc(output int p); endmodule\n"
      "module top;\n"
      "  logic [7:0] x, y, v, w; logic [15:0] z; one_t s;\n"
      "  sub u1(.p('{x, y}));\n"
      "  sub u2(.p('{z[15:8], s.a}));\n"
      "  sub u3(.p('{{v[3:0], v[7:4]}, w}));\n"
      "  sub u4(.p('{a: x, b: y}));\n"
      "  sub u5(.p('{8'h1, y}));\n"
      "  io u6(.p('{x, y}));\n"
      "  sc u7(.p('{x, y}));\n"
      "endmodule\n",
      f, "top");
  for (uint32_t line : {8u, 9u, 10u}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                               "an assignment pattern cannot be connected to "
                               "this port",
                               line, "10.8"));
  }
  for (uint32_t line : {11u, 12u, 13u, 14u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "an assignment pattern cannot be connected to "
                              "this port",
                              line, "10.8"));
  }
}

TEST(AssignmentLikeContext, TypedPatternOnInputPortAccepted) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "module sub(input pair_t p); endmodule\n"
      "module top;\n"
      "  sub u(.p(pair_t'{8'h56, 8'h78}));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssignmentLikeContext, PatternOnOutputArgumentAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { logic [7:0] a, b; } ab_t;\n"
      "module m;\n"
      "  task automatic t(output ab_t s); s = '{8'h1, 8'h2}; endtask\n"
      "  logic [7:0] x, y;\n"
      "  initial t('{x, y});\n"
      "  initial t('{x, 8'h5});\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "output argument 's' requires a variable", 5,
                             "13.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "output argument 's' requires a variable", 6,
                            "13.5"));
}

TEST(AssignmentLikeContext, NonVariableOnRefArgumentRejected) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { logic [7:0] a, b; } ab_t;\n"
      "module m;\n"
      "  task automatic t(ref ab_t s); endtask\n"
      "  ab_t v;\n"
      "  initial t('{8'h1, 8'h2});\n"
      "  initial t(v);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref argument 's' of 't' requires a variable", 5,
                            "13.5.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "ref argument 's' of 't' requires a variable", 6,
                             "13.5.2"));
}

TEST(AssignmentLikeContext, PatternClassParameterValues) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct packed { logic [7:0] a, b; } ab_t;\n"
      "class C #(parameter ab_t P = '{8'h11, 8'h22}); endclass\n"
      "class D #(parameter int A[2] = '{1, 2}); endclass\n"
      "module t;\n"
      "  int x;\n"
      "  D #('{5, 6}) h;\n"
      "  D #('{x, 6}) g;\n"
      "endmodule\n",
      f, "t");
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "is not a constant", 2, "6.20.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "parameter override is not a constant expression",
                             6, "23.10.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parameter override is not a constant expression",
                            7, "23.10.2"));
}

TEST(AssignmentLikeContext, PatternOnAnInterfaceOrProgramInoutPortIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "interface J(inout wire [1:0] w); endinterface\n"
      "program pp(inout wire [1:0] w); endprogram\n"
      "module t;\n"
      "  J j(.w('{1'b1, 1'b0}));\n"
      "  pp p(.w('{1'b1, 1'b0}));\n"
      "endmodule\n",
      f);
  constexpr std::string_view kMessage =
      "an assignment pattern cannot be connected to this port";
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 4, "10.8"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 5, "10.8"));
}

TEST(AssignmentLikeContext, NetOnAnInterfaceOrProgramInoutPortIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "interface J(inout wire [1:0] w); endinterface\n"
      "program pp(inout wire [1:0] w); endprogram\n"
      "module t;\n"
      "  wire [1:0] n1, n2;\n"
      "  J j(.w(n1));\n"
      "  pp p(.w(n2));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContext,
     DISABLED_PatternValueOfAnUntypedParameterIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  parameter P = '{1, 2};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "an assignment pattern cannot be the value of a "
                            "parameter with no explicit type",
                            2, "10.8"));
}

TEST(AssignmentLikeContext, PatternValueOfATypedParameterIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  parameter int P[2] = '{1, 2};\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentLikeContext, AnArrayPatternOfATypedParameterIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "parameter int UA [3] = '{1, 2};\n"
      "parameter int UB [3] = '{1, 2, 3};\n"
      "package pk;\n"
      "  parameter int PA [3] = '{0: 1, 2: 3};\n"
      "  parameter int PB [3] = '{0: 1, default: 0};\n"
      "  localparam int PC [3] = '{0: 1, 0: 2, 1: 3, 2: 4};\n"
      "endpackage\n"
      "class C #(parameter int H [3] = '{1, 2, 3, 4},\n"
      "          parameter int HB [3] = '{1, 2, 3});\n"
      "  parameter int CM [2][2] = '{'{1}, '{2, 3}};\n"
      "  parameter int CN [2][2] = '{'{1, 4}, '{2, 3}};\n"
      "endclass\n"
      "interface ifc #(parameter int IA [3] = '{1, 2});\n"
      "endinterface\n"
      "program prg #(parameter int RA [3] = '{1, 2, 3, 4});\n"
      "endprogram\n"
      "module m #(parameter int MA [3] = '{1, 2},\n"
      "           parameter int MB [3] = '{1, 2, 3});\n"
      "  parameter int BA [3] = '{0: 1, 2: 3};\n"
      "  localparam int BB [3] = '{1, 2, 3, 4};\n"
      "  localparam int BC [3] = '{default: 7};\n"
      "  if (1) begin : g\n"
      "    localparam int GA [3] = '{1, 2};\n"
      "    localparam int GB [3] = '{1, 2, 3};\n"
      "  end\n"
      "  ifc i();\n"
      "  prg p();\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags,
                 "assignment pattern has 2 elements, but array dimension "
                 "requires 3",
                 {1, 13, 17, 23}, "10.9.1");
  ExpectErrorsOn(diags,
                 "assignment pattern has 4 elements, but array dimension "
                 "requires 3",
                 {8, 15, 20}, "10.9.1");
  ExpectErrorsOn(diags,
                 "assignment pattern has 1 elements, but array dimension "
                 "requires 2",
                 {10}, "10.9.1");
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements",
                 {4, 19}, "10.9.1");
  ExpectErrorsOn(diags, "duplicate index key '0' in array pattern", {6},
                 "10.9.1");
  ExpectNoErrorOn(diags, {2, 5, 9, 11, 18, 21, 24});
}

TEST(AssignmentLikeContext, AStructurePatternOfATypedParameterIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { int a; int b; } s_t;\n"
      "typedef struct packed { logic [3:0] hi; logic [3:0] lo; } ps_t;\n"
      "typedef struct { struct { int x, y; } n; int k; } nk_t;\n"
      "parameter s_t US = '{a: 1};\n"
      "parameter s_t UT = '{a: 1, b: 2};\n"
      "package pk;\n"
      "  typedef struct { int a; int b; } q_t;\n"
      "  parameter q_t PS = '{1};\n"
      "  parameter q_t PT = '{1, 2};\n"
      "  parameter q_t PU = '{1, 2, 3};\n"
      "endpackage\n"
      "class C #(parameter s_t H = '{a: 1, a: 2, b: 3},\n"
      "          parameter s_t HB = '{int: 0});\n"
      "  parameter s_t CS = '{a: 1, b: 2, c: 3};\n"
      "  parameter s_t CT = '{a: 1, default: 0};\n"
      "endclass\n"
      "interface ifs #(parameter s_t IS = '{a: 1},\n"
      "                parameter s_t IT = '{a: 1, b: 2});\n"
      "endinterface\n"
      "program prs #(parameter s_t RS = '{1},\n"
      "              parameter s_t RT = '{1, 2});\n"
      "endprogram\n"
      "module m #(parameter ps_t MQ = '{hi: 4'h1},\n"
      "           parameter ps_t MR = '{hi: 4'h1, lo: 4'h2},\n"
      "           parameter ps_t MP = 8'h12);\n"
      "  parameter s_t BS = '{a: 1};\n"
      "  localparam s_t BT = '{a: 1, b: 2};\n"
      "  localparam s_t SA [2] = '{'{a: 1}, '{1, 2}};\n"
      "  localparam s_t SB [2] = '{'{a: 1, b: 2}, '{1, 2}};\n"
      "  localparam nk_t NA = '{n: '{x: 1}, k: 2};\n"
      "  localparam nk_t NB = '{n: '{x: 1, y: 3}, k: 2};\n"
      "  if (1) begin : g\n"
      "    localparam s_t GS = '{a: 1, b: 2, c: 3};\n"
      "    localparam s_t GT = '{a: 1, b: 2};\n"
      "  end\n"
      "  ifs i();\n"
      "  prs p();\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "member 'b' not covered by assignment pattern",
                 {4, 17, 26, 28}, "10.9.2");
  ExpectErrorsOn(diags,
                 "positional struct pattern has 1 elements, but struct has 2 "
                 "members",
                 {8, 20}, "10.9.2");
  ExpectErrorsOn(diags,
                 "positional struct pattern has 3 elements, but struct has 2 "
                 "members",
                 {10}, "10.9.2");
  ExpectErrorsOn(diags, "duplicate member key 'a' in pattern", {12}, "10.9.2");
  ExpectErrorsOn(diags, "'c' is not a member of the struct", {14, 33},
                 "10.9.2");
  ExpectErrorsOn(diags, "member 'lo' not covered by assignment pattern", {23},
                 "10.9.2");
  ExpectErrorsOn(diags, "member 'y' not covered by assignment pattern", {30},
                 "10.9.2");
  ExpectNoErrorOn(diags, {5, 9, 13, 15, 18, 21, 24, 25, 27, 29, 31, 34});
}

TEST(AssignmentLikeContext, APatternOverridingATypedParameterIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { int a; int b; } s_t;\n"
      "module c #(parameter int A [3] = '{1, 2, 3},\n"
      "           parameter s_t S = '{a: 1, b: 2});\n"
      "endmodule\n"
      "module d;\n"
      "  parameter int A [3] = '{1, 2, 3};\n"
      "  parameter s_t S = '{a: 1, b: 2};\n"
      "endmodule\n"
      "module t;\n"
      "  c #(.A('{1, 2})) u0();\n"
      "  c #(.A('{1, 2, 3})) u1();\n"
      "  c #('{0: 1, 1: 2}, '{a: 1}) u2();\n"
      "  c #('{default: 0}, '{a: 1, b: 2}) u3();\n"
      "  d #(.S('{a: 1})) u4();\n"
      "  d #(.S('{a: 1, b: 2}), .A('{1, 2, 3})) u5();\n"
      "  d #('{1, 2, 3, 4}) u6();\n"
      "endmodule\n",
      f, "t");
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags,
                 "assignment pattern has 2 elements, but array dimension "
                 "requires 3",
                 {10}, "10.9.1");
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements", {12},
                 "10.9.1");
  ExpectErrorsOn(diags, "member 'b' not covered by assignment pattern",
                 {12, 14}, "10.9.2");
  ExpectErrorsOn(diags,
                 "assignment pattern has 4 elements, but array dimension "
                 "requires 3",
                 {16}, "10.9.1");
  ExpectNoErrorOn(diags, {2, 3, 6, 7, 11, 13, 15});
}

TEST(AssignmentLikeContext, APatternSpecializingAClassParameterIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { int a; int b; } s_t;\n"
      "class D #(parameter int A [3] = '{1, 2, 3}, parameter s_t S = '{a: 1, "
      "b: 2});\n"
      "  static function int f(); return 0; endfunction\n"
      "endclass\n"
      "D #('{1, 2}) ua;\n"
      "D #('{1, 2, 3}) ub;\n"
      "package pk;\n"
      "  class P #(parameter int A [3] = '{1, 2, 3}); endclass\n"
      "  P #('{0: 1, 2: 3}) pa;\n"
      "  P #('{0: 1, default: 0}) pb;\n"
      "endpackage\n"
      "class E extends D #('{1, 2, 3, 4});\n"
      "endclass\n"
      "class F extends D #(.A('{1, 2, 3}));\n"
      "endclass\n"
      "typedef D #(.S('{a: 1})) dt_t;\n"
      "typedef D #(.S('{a: 1, b: 2})) du_t;\n"
      "class G;\n"
      "  D #('{0: 1, 0: 2, 1: 3, 2: 4}) ga;\n"
      "  D #('{0: 1, 1: 2, 2: 3}) gb;\n"
      "endclass\n"
      "module t;\n"
      "  D #(.A('{1})) ma;\n"
      "  function automatic int g();\n"
      "    D #('{1, 2, 3}, '{a: 1, c: 2}) la;\n"
      "    D #('{1, 2, 3}, '{a: 1, b: 2}) lb;\n"
      "    int x = D #('{1, 2})::f();\n"
      "    int y = D #('{1, 2, 3})::f();\n"
      "    return x + y;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags,
                 "assignment pattern has 2 elements, but array dimension "
                 "requires 3",
                 {5, 27}, "10.9.1");
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements", {9},
                 "10.9.1");
  ExpectErrorsOn(diags,
                 "assignment pattern has 4 elements, but array dimension "
                 "requires 3",
                 {12}, "10.9.1");
  ExpectErrorsOn(diags, "member 'b' not covered by assignment pattern", {16},
                 "10.9.2");
  ExpectErrorsOn(diags, "duplicate index key '0' in array pattern", {19},
                 "10.9.1");
  ExpectErrorsOn(diags,
                 "assignment pattern has 1 elements, but array dimension "
                 "requires 3",
                 {23}, "10.9.1");
  ExpectErrorsOn(diags, "'c' is not a member of the struct", {25}, "10.9.2");
  ExpectNoErrorOn(diags, {6, 10, 14, 17, 20, 26, 28});
}

TEST(AssignmentLikeContext, AnArrayPatternReachesAnInputPortOfUnions) {
  EXPECT_TRUE(
      ElabOk("typedef union { logic [7:0] i; logic [7:0] j; } uu_t;\n"
             "module child(input var uu_t p [2]);\n"
             "endmodule\n"
             "module top;\n"
             "  uu_t a, b;\n"
             "  child u(.p('{a, b}));\n"
             "endmodule\n"));
}

TEST(AssignmentLikeContext, APatternIsJudgedByTheTypeOfThePortsExpression) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input .R(r), input .S(s), input .V(v));\n"
      "  logic [1:0][3:0] r;\n"
      "  struct packed { logic a, b; } s;\n"
      "  int v;\n"
      "endmodule\n"
      "module top;\n"
      "  child u(.R('{4'h1, 4'h2}),\n"
      "          .S('{1'b1, 1'b0}),\n"
      "          .V('{42}));\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags,
                 "an assignment pattern cannot be connected to this port", {9},
                 "10.8");
  ExpectNoErrorOn(diags, {7, 8});
}

}  // namespace
