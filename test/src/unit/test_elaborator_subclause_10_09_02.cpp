#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

void ExpectOneReport(const std::string& source, std::string_view message,
                     uint32_t line, std::string_view subclause) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f);
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, line, subclause));
}

TEST(StructPatternSimulation, NamedStructPatternInit) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = pair_t'{a: 8'd10, b: 8'd20};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 2580u);
}

TEST(StructPatternSimulation, NamedStructPatternReversedOrder) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = pair_t'{b: 8'd20, a: 8'd10};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 2580u);
}

TEST(StructPatternSimulation, PositionalStructPatternInit) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p = '{8'd3, 8'd7};\n"
      "  end\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 775u);
}

TEST(StructPatternSimulation, ThreeFieldStructNamedPattern) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed {\n"
      "    logic [7:0] x;\n"
      "    logic [7:0] y;\n"
      "    logic [7:0] z;\n"
      "  } triple_t;\n"
      "  triple_t v;\n"
      "  initial begin\n"
      "    v = triple_t'{x: 8'd1, y: 8'd2, z: 8'd3};\n"
      "  end\n"
      "endmodule\n",
      f, "v");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x010203u);
}

TEST(StructPatternSimulation, ConstPatternInVarDeclInit) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t p = '{8'd100, 8'd200};\n"
      "endmodule\n",
      f, "p");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 25800u);
}

TEST(StructPatternValidation, InvalidMemberName) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { logic [7:0] a; logic [7:0] b; } s = "
      "'{nonexistent: 8'hFF};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'nonexistent' is not a member of the struct", 2,
                            "10.9.2"));
}

TEST(StructPatternValidation, SubstructureMemberNotTopLevelKey) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct packed { logic [7:0] inner; } sub_t;\n"
      "  struct packed { sub_t s; logic [7:0] b; } v = "
      "'{inner: 8'h01, b: 8'h02};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'inner' is not a member of the struct", 3,
                            "10.9.2"));
}

TEST(StructPatternValidation, DuplicateKey) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { logic [7:0] a; logic [7:0] b; } s = "
      "'{a: 8'h01, a: 8'h02};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "duplicate member key 'a' in pattern", 2,
                            "10.9.2"));
}

TEST(StructPatternValidation, UncoveredMember) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { logic [7:0] a; logic [7:0] b; } s = "
      "'{a: 8'h01};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'b' not covered by assignment pattern", 2,
                            "10.9.2"));
}

TEST(StructPatternValidation, DefaultSatisfiesCoverage) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t s = '{default: 8'h00};\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(StructPatternValidation, TypeKeySatisfiesCoverage) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct packed { int a; int b; } pair_t;\n"
      "  pair_t s = '{int: 0};\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(StructPatternValidation, MemberAndTypeKeyCoverage) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct packed { int a; int b; } pair_t;\n"
      "  pair_t s = '{a: 1, int: 0};\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(StructPatternValidation, AllThreeKeyTypesCoverage) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct packed {\n"
      "    int a;\n"
      "    int b;\n"
      "    logic [7:0] c;\n"
      "  } s_t;\n"
      "  s_t s = '{a: 1, int: 0, default: 8'd99};\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(StructPatternValidation, PositionalWrongCountTooMany) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t s = '{8'h01, 8'h02, 8'h03};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "positional struct pattern has 3 elements, but struct has 2 members", 3,
      "10.9.2"));
}

TEST(StructPatternValidation, PositionalWrongCountTooFew) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct packed { logic [7:0] a; logic [7:0] b; } pair_t;\n"
      "  pair_t s = '{8'h01};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "positional struct pattern has 1 elements, but struct has 2 members", 3,
      "10.9.2"));
}

TEST(StructPatternSimulation, StructTypeKeyedPattern) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  typedef struct packed {\n"
      "    int a;\n"
      "    logic [7:0] b;\n"
      "  } mixed_t;\n"
      "  mixed_t m;\n"
      "  initial begin\n"
      "    m = mixed_t'{int: 32'd99, default: 8'd0};\n"
      "  end\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), uint64_t{99} << 8U);
}

TEST(StructPatternElaboration, TypedefTypeKeyCoversMembers) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "typedef logic [7:0] byte_t;\n"
      "module m;\n"
      "  struct packed { byte_t a, b; } s = '{byte_t: 8'h1};\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(StructPatternElaboration, TypeKeyCoversOnlyMatchingMembers) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  struct packed { int a; logic [7:0] b; } s = '{int: 0};\n"
      "  struct { int a; byte c[2]; } t = '{int: 0};\n"
      "  struct packed { int a; int b; } u = '{int: 0};\n"
      "  struct { int a; int c[2]; } v = '{int: 0};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'b' not covered by assignment pattern", 2,
                            "10.9.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'c' not covered by assignment pattern", 3,
                            "10.9.2"));
  ExpectNoErrorOn(f.diag.Diagnostics(), {4, 5});
}

TEST(StructPatternElaboration, TypeKeyCoversMembersOfAMatchingVectorType) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  struct { bit signed [31:0] c; logic [7:0] a; } s = '{int: 1, a: 2};\n"
      "  struct { bit [31:0] c; logic [7:0] a; } t = '{int: 1, a: 2};\n"
      "  struct packed { bit signed [31:0] c; byte b; } u = '{int: 1, b: 2};\n"
      "  struct { logic signed [31:0] d; } w = '{integer: 1};\n"
      "  struct { logic signed [31:0] d; } x = '{int: 1};\n"
      "  struct { bit signed [0:31] e; } y = '{int: 1};\n"
      "  struct { int unsigned g; } z = '{int: 1};\n"
      "  struct { logic signed h; } q = '{logic: 1};\n"
      "  struct { bit [0:0] k; reg m; } r = '{bit: 0, logic: 1};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'c' not covered by assignment pattern", 3,
                            "10.9.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'd' not covered by assignment pattern", 6,
                            "10.9.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'e' not covered by assignment pattern", 7,
                            "10.9.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "not covered by assignment",
                             2, "10.9.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "not covered by assignment",
                             4, "10.9.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "not covered by assignment",
                             5, "10.9.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'g' not covered by assignment pattern", 8,
                            "10.9.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'h' not covered by assignment pattern", 9,
                            "10.9.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "not covered by assignment",
                             10, "10.9.2"));
}

TEST(StructPatternElaboration, RulesReachEveryStructurePattern) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct packed { logic [7:0] a, b; } pair_t;\n"
      "module m;\n"
      "  pair_t p, q;\n"
      "  initial begin\n"
      "    p = '{a: 8'h1};\n"
      "    p = '{8'h1, 8'h2, 8'h3};\n"
      "    begin pair_t r = '{c: 8'h1, default: 0}; end\n"
      "    q = pair_t'{8'h1};\n"
      "  end\n"
      "  assign q = '{b: 8'h1};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'b' not covered by assignment pattern", 5,
                            "10.9.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "positional struct pattern has 3 elements, but "
                            "struct has 2 members",
                            6, "10.9.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'c' is not a member of the struct", 7, "10.9.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "positional struct pattern has 1 elements, but "
                            "struct has 2 members",
                            8, "10.9.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "member 'a' not covered by assignment pattern", 10,
                            "10.9.2"));
}

TEST(StructPatternElaboration, AnItemForAnArrayOrStructureMemberIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { int a; int b [4]; } ab_t;\n"
      "typedef struct { int a; int c [2][3]; } ac_t;\n"
      "typedef struct { int a; struct { int x, y; } n; } an_t;\n"
      "module t;\n"
      "  ab_t v1 = '{1, '{2, 3}};\n"
      "  ab_t v2 = '{1, '{2, 3, 4, 5, 6}};\n"
      "  ab_t v3 = '{1, '{2, 3, 4, 5}};\n"
      "  ab_t v4 = '{1, '{1{2, 3}}};\n"
      "  ab_t v5 = '{1, '{3{2, 3}}};\n"
      "  ab_t v6 = '{1, '{2{2, 3}}};\n"
      "  ab_t v7 = '{a: 1, b: '{2, 3}};\n"
      "  ab_t v8 = '{a: 1, b: '{2, 3, 4, 5}};\n"
      "  ac_t v9 = '{1, '{'{1, 2}, '{3, 4, 5}}};\n"
      "  ac_t va = '{1, '{'{1, 2, 6}, '{3, 4, 5}}};\n"
      "  an_t vb = '{1, '{2}};\n"
      "  an_t vc = '{1, '{2, 3}};\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 2 elements, but array dimension "
                 "requires 4",
                 {5, 8, 11}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 5 elements, but array dimension "
                 "requires 4",
                 {6}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 6 elements, but array dimension "
                 "requires 4",
                 {9}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 2 elements, but array dimension "
                 "requires 3",
                 {13}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "positional struct pattern has 1 elements, but struct has 2 "
                 "members",
                 {15}, "10.9.2");
  ExpectNoErrorOn(f.diag.Diagnostics(), {7, 10, 12, 14, 16});
}

TEST(StructPatternElaboration, AnItemForAnArrayMemberIsCheckedInEveryPlace) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { int a; int b [4]; } ab_t;\n"
      "package pk;\n"
      "  typedef struct { int a; int b [4]; } pb_t;\n"
      "  pb_t p1 = '{1, '{2, 3}};\n"
      "  pb_t p2 = '{1, '{2, 3, 4, 5}};\n"
      "endpackage\n"
      "class C;\n"
      "  ab_t c1 = '{1, '{2, 3}};\n"
      "  ab_t c2 = '{1, '{2, 3, 4, 5}};\n"
      "endclass\n"
      "module t;\n"
      "  ab_t w;\n"
      "  function automatic int f();\n"
      "    ab_t l1 = '{1, '{2, 3}};\n"
      "    ab_t l2 = '{1, '{2, 3, 4, 5}};\n"
      "    return 0;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    w = '{1, '{2, 3}};\n"
      "    w = '{1, '{2, 3, 4, 5}};\n"
      "    w = ab_t'{1, '{2, 3}};\n"
      "    w = ab_t'{1, '{2, 3, 4, 5}};\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "assignment pattern has 2 elements, but array dimension "
                 "requires 4",
                 {4, 8, 14, 19, 21}, "10.9.1");
  ExpectNoErrorOn(f.diag.Diagnostics(), {5, 9, 15, 20, 22});
}

TEST(StructPatternElaboration, AnItemForAStructureElementOfAnArrayIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { int a; int b; } s_t;\n"
      "module t;\n"
      "  s_t sa [2] = '{'{a: 1}, '{1, 2}};\n"
      "  s_t sb [2] = '{'{a: 1, b: 2}, '{1, 2}};\n"
      "  s_t sq [$] = '{'{1}};\n"
      "  s_t sr [$] = '{'{1, 2}};\n"
      "  s_t sd [2] = '{default: s_t'{a: 1}};\n"
      "  s_t se [2] = '{default: s_t'{a: 1, b: 0}};\n"
      "  s_t sm [2][2] = '{'{'{1, 2}, '{1, 2, 3}}, '{'{1, 2}, '{1, 2}}};\n"
      "  s_t sn [2][2] = '{'{'{1, 2}, '{1, 2}}, '{'{1, 2}, '{1, 2}}};\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "member 'b' not covered by assignment pattern", {3, 7},
                 "10.9.2");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "positional struct pattern has 1 elements, but struct has 2 "
                 "members",
                 {5}, "10.9.2");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "positional struct pattern has 3 elements, but struct has 2 "
                 "members",
                 {9}, "10.9.2");
  ExpectNoErrorOn(f.diag.Diagnostics(), {4, 6, 8, 10});
}

TEST(StructPatternElaboration, APackageOrUnitVariableOrClassPropertyIsChecked) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct { int a; int b; } s_t;\n"
      "s_t us = '{a: 1};\n"
      "s_t ut = '{a: 1, b: 2};\n"
      "package pk;\n"
      "  typedef struct { int a; int b; } q_t;\n"
      "  q_t ps = '{1, 2, 3};\n"
      "  q_t pt = '{1, 2};\n"
      "  q_t pu = q_t'{1};\n"
      "  q_t pv = q_t'{1, 2};\n"
      "endpackage\n"
      "class C;\n"
      "  s_t cs = '{a: 1, c: 2};\n"
      "  s_t ct = '{a: 1, b: 2};\n"
      "  static s_t cu = '{a: 1, a: 2, b: 3};\n"
      "  static s_t cv = '{int: 0};\n"
      "endclass\n"
      "module t;\n"
      "  s_t ms = '{a: 1};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "member 'b' not covered by assignment pattern", {2, 18},
                 "10.9.2");
  ExpectErrorsOn(diags,
                 "positional struct pattern has 3 elements, but struct has 2 "
                 "members",
                 {6}, "10.9.2");
  ExpectErrorsOn(diags,
                 "positional struct pattern has 1 elements, but struct has 2 "
                 "members",
                 {8}, "10.9.2");
  ExpectErrorsOn(diags, "'c' is not a member of the struct", {12}, "10.9.2");
  ExpectErrorsOn(diags, "duplicate member key 'a' in pattern", {14}, "10.9.2");
  ExpectNoErrorOn(diags, {3, 7, 9, 13, 15});
}

TEST(StructPatternElaboration, APackedArrayOfStructuresTakesAnArrayPattern) {
  ElabFixture f;
  ElaborateSrc(
      "typedef struct packed { logic [3:0] hi; logic [3:0] lo; } ps_t;\n"
      "typedef ps_t [1:0] pa_t;\n"
      "typedef struct { pa_t pb; ps_t p; } w_t;\n"
      "module t;\n"
      "  parameter w_t A = '{pb: '{1: 8'h12, 0: 8'h34}, p: 8'h56};\n"
      "  parameter w_t B = '{pb: 16'h0, p: '{hi: 4'h1}};\n"
      "  parameter pa_t C = '{1: 8'h12, 0: 8'h34};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "member 'lo' not covered by assignment pattern", {6},
                 "10.9.2");
  ExpectNoErrorOn(diags, {5, 7});
}

TEST(StructPatternElaboration, AScopedTypeKeyCoversTheMembersOfItsType) {
  ElabFixture f;
  ElaborateSrc(
      "package pk;\n"
      "  typedef int word_t;\n"
      "  typedef byte tiny_t;\n"
      "endpackage\n"
      "typedef int uword_t;\n"
      "class C;\n"
      "  typedef int cword_t;\n"
      "endclass\n"
      "typedef struct { int a; int b; } s_t;\n"
      "module t;\n"
      "  typedef byte uword_t;\n"
      "  s_t x = '{pk::word_t: 5};\n"
      "  s_t y = '{$unit::uword_t: 6};\n"
      "  s_t z = '{C::cword_t: 7};\n"
      "  s_t w = '{pk::tiny_t: 1};\n"
      "  s_t v = '{uword_t: 1};\n"
      "  s_t u = '{a: 1, pk::word_t: 2};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "member 'a' not covered by assignment pattern",
                 {15, 16}, "10.9.2");
  ExpectNoErrorOn(diags, {12, 13, 14, 17});
}

TEST(StructPatternElaboration, ARealKeyCoversTheMembersAndElementsOfItsType) {
  ElabFixture f;
  ElaborateSrc(
      "typedef realtime rt_t;\n"
      "module m;\n"
      "  struct { realtime a; } s = '{real: 1.5};\n"
      "  struct { real a; } t = '{realtime: 1.5};\n"
      "  struct { real a; rt_t b; } u = '{rt_t: 1.5};\n"
      "  struct { shortreal a; string b; } v = '{shortreal: 1, string: \"\"};\n"
      "  real r [2] = '{realtime: 2.5};\n"
      "  realtime q [2] = '{real: 2.5};\n"
      "  struct { shortreal a; } w = '{real: 1.5};\n"
      "  struct { realtime a; } x = '{shortreal: 1.5};\n"
      "  struct { string a; } y = '{realtime: 1.5};\n"
      "  shortreal z [2] = '{rt_t: 2.5};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectNoErrorOn(diags, {3, 4, 5, 6, 7, 8});
  ExpectErrorsOn(diags, "member 'a' not covered by assignment pattern",
                 {9, 10, 11}, "10.9.2");
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements", {12},
                 "10.9.1");
}

TEST(StructPatternElaboration, ATypeKeysBoundsReadTheScopesParameters) {
  ElabFixture f;
  ElaborateSrc(
      "module m #(parameter W = 8);\n"
      "  localparam L = 8;\n"
      "  typedef logic [W-1:0] w_t;\n"
      "  typedef logic [L-1:0] l_t;\n"
      "  typedef logic [W-5:0] n_t;\n"
      "  typedef logic [1:0][W-1:0] p_t;\n"
      "  struct { logic [7:0] a; } s = '{w_t: 5};\n"
      "  struct { logic [7:0] a; } t = '{l_t: 5};\n"
      "  struct { logic [W-1:0] a; } u = '{l_t: 5};\n"
      "  struct { logic [1:0][7:0] a; } v = '{p_t: 5};\n"
      "  logic [7:0] r [2] = '{w_t: 9};\n"
      "  struct { logic [7:0] a; } x = '{n_t: 5};\n"
      "  struct { logic [7:0][1:0] a; } y = '{p_t: 5};\n"
      "  logic [7:0] z [2] = '{n_t: 9};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectNoErrorOn(diags, {7, 8, 9, 10, 11});
  ExpectErrorsOn(diags, "member 'a' not covered by assignment pattern",
                 {12, 13}, "10.9.2");
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements", {14},
                 "10.9.1");
}

TEST(StructPatternElaboration, AVariableInAMembersBoundIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef logic [7:0] byte_t;\n"
      "  int v = 7;\n"
      "  struct { logic [v:0] a; } s = '{byte_t: 5};\n"
      "  struct { logic [7:v] a; } t = '{byte_t: 5};\n"
      "  struct { logic [7:0] a; } u = '{byte_t: 5};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags,
                 "packed dimension range shall be a constant integer "
                 "expression",
                 {4, 5}, "7.4.1");
  ExpectNoErrorOn(diags, {6});
}

TEST(StructPatternElaboration, AKeyCoversNoMemberWhereOneOfThemIsAClass) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "endclass\n"
      "typedef C c_t;\n"
      "module m;\n"
      "  struct { C a; int b; } s = '{int: 5};\n"
      "  struct { C a; int b; } t = '{c_t: null, a: null};\n"
      "  struct { C a; int b; } u = '{int: 5, a: null};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "member 'a' not covered by assignment pattern", {5},
                 "10.9.2");
  ExpectErrorsOn(diags, "member 'b' not covered by assignment pattern", {6},
                 "10.9.2");
  ExpectNoErrorOn(diags, {7});
}

TEST(ArrayTypeKeyElaboration, CoversNoMemberOfAnotherType) {
  ExpectOneReport(R"(module t;
  typedef int two_t [2];
  typedef struct { int n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1, 2}};
    $display("%0d", m.n);
  end
endmodule
)",
                  "member 'n' not covered by assignment pattern", 6, "10.9.2");
  ExpectOneReport(R"(module t;
  typedef int down_t [1:0];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{byte: 3, down_t: '{1, 2}};
    $display("%0d", m.n);
  end
endmodule
)",
                  "member 'c' not covered by assignment pattern", 6, "10.9.2");
  ExpectOneReport(R"(module t;
  typedef int q_t [$];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{byte: 3, q_t: '{1, 2}};
    $display("%0d", m.n);
  end
endmodule
)",
                  "member 'c' not covered by assignment pattern", 6, "10.9.2");
  ExpectOneReport(R"(module t;
  typedef int as_t [string];
  typedef struct { int a [int]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{as_t: '{"x": 1}, byte: 5};
    $display("%0d", m.n);
  end
endmodule
)",
                  "member 'a' not covered by assignment pattern", 6, "10.9.2");
  ExpectOneReport(R"(module t;
  typedef int m_t [2][3];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{m_t: '{'{1, 2, 3}, '{4, 5, 6}}, byte: 7};
    $display("%0d", m.n);
  end
endmodule
)",
                  "member 'c' not covered by assignment pattern", 6, "10.9.2");
  ExpectOneReport(R"(module t;
  typedef int q_t [$];
  typedef struct { int d []; byte n; } d_t;
  d_t m;
  initial begin
    m = '{q_t: '{1, 2}, byte: 3};
    $display("%0d", m.n);
  end
endmodule
)",
                  "member 'd' not covered by assignment pattern", 6, "10.9.2");
}

TEST(ArrayTypeKeyElaboration, CoversNoElementOfAnArray) {
  ExpectOneReport(R"(module t;
  typedef int two_t [2];
  int a [2];
  initial begin
    a = '{two_t: '{1, 2}};
    $display("%0d %0d", a[0], a[1]);
  end
endmodule
)",
                  "keyed array pattern does not cover all elements", 5,
                  "10.9.1");
}

TEST(ValueOfAnArrayKeyElaboration, IsHeldToTheInnermostRows) {
  ExpectOneReport(
      R"(module t;
  typedef int two_t [2];
  int a [3][4][2];
  initial begin
    a = '{two_t: '{1, 2, 3}};
    $display("%0d", a[0][0][0]);
  end
endmodule
)",
      "assignment pattern has 3 elements, but array dimension requires 2", 5,
      "10.9.1");
  ExpectOneReport(
      R"(module t;
  typedef int two_t [2];
  int a [3][4][2];
  initial begin
    a = '{two_t: '{1}};
    $display("%0d", a[0][0][0]);
  end
endmodule
)",
      "assignment pattern has 1 elements, but array dimension requires 2", 5,
      "10.9.1");
}

TEST(ValueOfAnArrayKeyElaboration, IsHeldToTheRowsRightBelow) {
  ExpectOneReport(
      R"(module t;
  typedef int two_t [2];
  int a [3][2];
  initial begin
    a = '{two_t: '{1, 2, 3}};
    $display("%0d", a[0][0]);
  end
endmodule
)",
      "assignment pattern has 3 elements, but array dimension requires 2", 5,
      "10.9.1");
}

TEST(ValueOfAnArrayKeyElaboration, IsHeldToAMember) {
  ExpectOneReport(
      R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1, 2, 3}, byte: 3};
    $display("%0d", m.n);
  end
endmodule
)",
      "assignment pattern has 3 elements, but array dimension requires 2", 6,
      "10.9.1");
  ExpectOneReport(
      R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m;
  initial begin
    m = '{two_t: '{1}, byte: 3};
    $display("%0d", m.n);
  end
endmodule
)",
      "assignment pattern has 1 elements, but array dimension requires 2", 6,
      "10.9.1");
  ExpectOneReport(
      R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  d_t m = '{two_t: '{1, 2, 3}, byte: 3};
  initial $display("%0d", m.n);
endmodule
)",
      "assignment pattern has 3 elements, but array dimension requires 2", 4,
      "10.9.1");
}

TEST(ValueOfAnArrayKeyElaboration, IsHeldToAMemberFurtherIn) {
  ExpectOneReport(
      R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  d_t r [2];
  initial begin
    r = '{two_t: '{1, 2, 3}, byte: 3};
    $display("%0d", r[1].n);
  end
endmodule
)",
      "assignment pattern has 3 elements, but array dimension requires 2", 6,
      "10.9.1");
  ExpectOneReport(
      R"(module t;
  typedef int two_t [2];
  typedef struct { int c [2]; byte n; } d_t;
  typedef struct { d_t in; byte k; } o_t;
  o_t m;
  initial begin
    m = '{two_t: '{1, 2, 3}, byte: 3};
    $display("%0d", m.k);
  end
endmodule
)",
      "assignment pattern has 3 elements, but array dimension requires 2", 7,
      "10.9.1");
}

}  // namespace
