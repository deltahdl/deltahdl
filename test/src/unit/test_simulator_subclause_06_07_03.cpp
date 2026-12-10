#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_net_body_places.h"
#include "helpers_switch_network.h"
#include "simulator/lowerer.h"
#include "simulator/net.h"
#include "simulator/variable.h"

using namespace delta;

TEST(NettypeInitialization, UndrivenLogicNettypeNetDefaultsToXNotZ) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  nettype logic nt;\n"
      "  nt n;\n"
      "  wire ord;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  LowerAndRun(design, f);

  auto* nettype_net = f.ctx.FindNet("n");
  auto* ordinary_net = f.ctx.FindNet("ord");
  ASSERT_NE(nettype_net, nullptr);
  ASSERT_NE(ordinary_net, nullptr);
  ASSERT_TRUE(nettype_net->is_user_nettype);

  EXPECT_EQ(ValOf(*nettype_net->resolved), kValX);
  EXPECT_EQ(ValOf(*ordinary_net->resolved), kValZ);
}

TEST(NettypeInitialization, UndrivenMultiBitLogicNettypeNetDefaultsToAllX) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  nettype logic [7:0] nt;\n"
      "  nt n;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  LowerAndRun(design, f);

  auto* net = f.ctx.FindNet("n");
  ASSERT_NE(net, nullptr);
  ASSERT_TRUE(net->is_user_nettype);

  EXPECT_EQ(net->resolved->value.words[0].aval & 0xFFU, 0xFFu);
  EXPECT_EQ(net->resolved->value.words[0].bval & 0xFFU, 0xFFu);
}

TEST(NettypeInitialization, InitialValueVisibleToProcedureAtTimeZero) {
  SimFixture f;
  auto* res = RunAndFindVar(
      "module t;\n"
      "  nettype logic nt;\n"
      "  nt n;\n"
      "  logic [1:0] res;\n"
      "  initial res = {n === 1'bx, n === 1'bz};\n"
      "endmodule\n",
      f, "res");
  ASSERT_NE(res, nullptr);
  EXPECT_EQ(res->value.words[0].aval & 0x3U, 0x2u);
  EXPECT_EQ(res->value.words[0].bval & 0x3U, 0x0u);
}

TEST(NettypeInitialization, UndrivenTwoStateIntegralNettypeNetsDefaultToZero) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  nettype bit [3:0] b_t;\n"
      "  nettype int i_t;\n"
      "  nettype byte y_t;\n"
      "  nettype shortint s_t;\n"
      "  nettype longint l_t;\n"
      "  typedef struct packed { bit [1:0] a; bit b; } ps_t;\n"
      "  nettype ps_t p_t;\n"
      "  b_t b; i_t i; y_t y; s_t s; l_t l; p_t p;\n"
      "  initial #1 $display(\"%b %0d %0d %0d %0d %b\", b, i, y, s, l, p);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0000 0 0 0 0 000\n");
}

TEST(NettypeInitialization, UndrivenRealAndShortrealNettypeNetsDefaultToZero) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  nettype real r_t;\n"
      "  nettype shortreal s_t;\n"
      "  r_t r; s_t s;\n"
      "  initial #1 $display(\"%f %f\", r, s);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0.000000 0.000000\n");
}

TEST(NettypeInitialization,
     UndrivenFourStatePackedStructNettypeNetsDefaultToX) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct packed { logic [1:0] a; logic b; } p4_t;\n"
      "  typedef struct packed { bit [1:0] a; logic b; } pm_t;\n"
      "  nettype p4_t n4_t;\n"
      "  nettype pm_t nm_t;\n"
      "  n4_t p4; nm_t pm;\n"
      "  initial #1 $display(\"%b %b\", p4, pm);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "xxx xxx\n");
}

TEST(NettypeInitialization,
     UndrivenUnpackedStructNettypeNetTakesItsMemberInitializers) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct { int a = 5; bit [3:0] b = 4'hA; } s_t;\n"
      "  nettype s_t n_t;\n"
      "  n_t n;\n"
      "  initial #1 $display(\"%0d %h\", n.a, n.b);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5 a\n");
}

TEST(NettypeInitialization,
     UndrivenUnpackedStructNettypeNetMembersTakeTheirOwnDefaults) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct { int a; logic c; } s_t;\n"
      "  nettype s_t n_t;\n"
      "  n_t n;\n"
      "  initial #1 $display(\"%0d %b\", n.a, n.c);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0 x\n");
}

TEST(NettypeInitialization,
     UndrivenUnpackedStructNettypeNetEnumerationMembersTakeTheirBaseDefault) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef enum bit [1:0] {P, Q} be_t;\n"
      "  typedef struct { enum {A, B} a; be_t b; enum logic [1:0] {G, H} g; "
      "} s_t;\n"
      "  nettype s_t n_t;\n"
      "  n_t n;\n"
      "  initial #1 $display(\"%0d %0d %b\", n.a, n.b, n.g);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0 0 xx\n");
}

TEST(NettypeInitialization,
     UndrivenUnpackedArrayNettypeNetElementsDefaultToZero) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef bit ab_t [2];\n"
      "  typedef int ai_t [2];\n"
      "  nettype ab_t nb_t;\n"
      "  nettype ai_t ni_t;\n"
      "  nb_t b; ni_t i;\n"
      "  initial #1 $display(\"%b %b %0d %0d\", b[0], b[1], i[0], i[1]);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0 0 0 0\n");
}

TEST(NettypeInitialization,
     TwoStateNettypeNetHoldsItsDefaultForAProcedureAtTimeZero) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  nettype bit [3:0] b_t;\n"
      "  nettype int i_t;\n"
      "  b_t b; i_t i;\n"
      "  initial $display(\"%b %0d\", b, i);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0000 0\n");
}

TEST(NettypeInitialization,
     UndrivenResolvedNettypeNetTakesItsFunctionOfNoDrivers) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  function automatic int f(input int d[]);\n"
      "    return 7;\n"
      "  endfunction\n"
      "  function automatic logic [3:0] g(input logic [3:0] d[]);\n"
      "    return 4'b1010;\n"
      "  endfunction\n"
      "  nettype int r_t with f;\n"
      "  nettype logic [3:0] q_t with g;\n"
      "  r_t r; q_t q;\n"
      "  initial #1 $display(\"%0d %b\", r, q);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "7 1010\n");
}

TEST(NettypeInitialization, TheTimeZeroResolutionCallSeesTheInitialValue) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  nettype logic [3:0] nt with seen;\n"
      "  nt n;\n"
      "  function automatic logic [3:0] seen(input logic [3:0] d[]);\n"
      "    return n === 4'bxxxx ? 4'b0101 : n;\n"
      "  endfunction\n"
      "  initial #1 $display(\"%b\", n);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0101\n");
}

constexpr std::string_view kDefaultNettypes =
    "  typedef struct { int a = 5; bit [3:0] b = 4'hA; logic c; } s_t;\n"
    "  function automatic int rsum(input int d[]);\n"
    "    rsum = 7;\n"
    "    foreach (d[k]) rsum += d[k];\n"
    "  endfunction\n"
    "  nettype bit [3:0] b_t;\n"
    "  nettype int i_t;\n"
    "  nettype s_t n_t;\n"
    "  nettype int r_t with rsum;\n"
    "  nettype logic [3:0] l_t;\n";

constexpr std::string_view kDefaultNets =
    "  b_t b; i_t i; n_t n; r_t r; l_t l;\n"
    "  wire [3:0] w;\n"
    "  initial begin\n"
    "    $display(\"%b %0d\", b, i);\n"
    "    #1 $display(\"%b %0d %0d %h %b %0d %b %b\", b, i, n.a, n.b, n.c, r,\n"
    "        l, w);\n"
    "  end\n";

TEST(NettypeInitialization,
     UndrivenNettypeNetsTakeTheirDefaultsWhereverDeclared) {
  ExpectPrintedInEveryNetBodyPlace(kDefaultNettypes, kDefaultNets,
                                   "0000 0\n0000 0 5 a x 7 xxxx zzzz\n");
}

TEST(UnitNettypeNets, AnUndrivenResolvedNetTakesItsFunctionOfNoDrivers) {
  SimFixture f;
  EXPECT_EQ(RunCapture("function automatic int f(input int d[]);\n"
                       "  return 7;\n"
                       "endfunction\n"
                       "nettype int r_t with f;\n"
                       "r_t r;\n"
                       "module t;\n"
                       "  initial #1 $display(\"%0d\", r);\n"
                       "endmodule\n",
                       f),
            "7\n");
}

TEST(UnitNettypeNets, DriversFromTwoModulesAreResolvedTogether) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("function automatic logic [3:0] ored(input logic [3:0] d[]);\n"
                 "  ored = 0;\n"
                 "  foreach (d[i]) ored |= d[i];\n"
                 "endfunction\n"
                 "nettype logic [3:0] n4 with ored;\n"
                 "n4 w;\n"
                 "module a;\n  assign w = 4'b0011;\nendmodule\n"
                 "module b;\n  assign w = 4'b1000;\nendmodule\n"
                 "module t;\n"
                 "  a x();\n"
                 "  b y();\n"
                 "  initial #1 $display(\"%b\", w);\n"
                 "endmodule\n",
                 f),
      "1011\n");
}

TEST(UnitNettypeNets, UndrivenNetsTakeTheirDataTypesDefaults) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef struct { int a = 5; bit [3:0] b = 4'hA; } s_t;\n"
                 "nettype bit [3:0] b_t;\n"
                 "nettype s_t n_t;\n"
                 "nettype logic [3:0] l_t;\n"
                 "b_t b;\n"
                 "n_t n;\n"
                 "l_t l;\n"
                 "module t;\n"
                 "  initial #1 $display(\"%b %0d %h %b\", b, n.a, n.b, l);\n"
                 "endmodule\n",
                 f),
      "0000 5 a xxxx\n");
}

TEST(UnitNettypeNets, AnUnresolvedNetDrivenOnceHoldsItsDriver) {
  SimFixture f;
  EXPECT_EQ(RunCapture("nettype int i_t;\n"
                       "i_t n;\n"
                       "module t;\n"
                       "  assign n = -3;\n"
                       "  initial #1 $display(\"%0d\", n);\n"
                       "endmodule\n",
                       f),
            "-3\n");
}
