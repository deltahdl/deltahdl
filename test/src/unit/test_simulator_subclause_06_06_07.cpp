#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_designs_printing.h"
#include "helpers_net_body_places.h"
#include "simulator/net.h"
#include "simulator/variable.h"

using namespace delta;

static Variable* MakeVar(Arena& arena, uint32_t width) {
  auto* v = arena.Create<Variable>();
  v->value = MakeLogic4Vec(arena, width);
  return v;
}

TEST(UserDefinedNettype, ForceOverridesResolvedValue) {
  Arena arena;
  auto* var = MakeVar(arena, 8);
  Net net;
  net.type = NetType::kWire;
  net.is_user_nettype = true;
  net.resolved = var;
  net.drivers.push_back(MakeLogic4VecVal(arena, 8, 0xAB));

  net.Resolve(arena);
  EXPECT_EQ(var->value.words[0].aval & 0xFFU, 0xABu);

  var->is_forced = true;
  var->value = MakeLogic4VecVal(arena, 8, 0x55);
  net.Resolve(arena);
  EXPECT_EQ(var->value.words[0].aval & 0xFFU, 0x55u);
}

TEST(UserDefinedNettype, ReleaseRestoresResolvedValue) {
  Arena arena;
  auto* var = MakeVar(arena, 8);
  Net net;
  net.type = NetType::kWire;
  net.is_user_nettype = true;
  net.resolved = var;
  net.drivers.push_back(MakeLogic4VecVal(arena, 8, 0xAB));

  var->is_forced = true;
  var->value = MakeLogic4VecVal(arena, 8, 0x55);
  net.Resolve(arena);
  EXPECT_EQ(var->value.words[0].aval & 0xFFU, 0x55u);

  var->is_forced = false;
  net.Resolve(arena);
  EXPECT_EQ(var->value.words[0].aval & 0xFFU, 0xABu);
}

TEST(UserNettypeSim, ResolutionFunctionGivesTheNetItsValue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { int f1; bit f2; } T;\n"
                 "  function automatic int isum(input int driver[]);\n"
                 "    isum = 0;\n"
                 "    foreach (driver[i]) isum += driver[i];\n"
                 "  endfunction\n"
                 "  function automatic T Tk(input T driver[]);\n"
                 "    Tk.f1 = 40 + driver.size();\n"
                 "    Tk.f2 = 1;\n"
                 "  endfunction\n"
                 "  function automatic T Tfirst(input T driver[]);\n"
                 "    Tfirst = driver[0];\n"
                 "  endfunction\n"
                 "  nettype int wisum with isum;\n"
                 "  nettype T wk with Tk;\n"
                 "  nettype T wf with Tfirst;\n"
                 "  wisum w;\n"
                 "  wk k;\n"
                 "  wf fz;\n"
                 "  T d1, d2;\n"
                 "  int a = 3, b = 4;\n"
                 "  assign w = a;\n"
                 "  assign w = b;\n"
                 "  assign k = d1;\n"
                 "  assign k = d2;\n"
                 "  assign fz = d1;\n"
                 "  assign fz = d2;\n"
                 "  initial begin\n"
                 "    d1.f1 = 5;\n"
                 "    d2.f1 = 9;\n"
                 "    #1;\n"
                 "    $display(\"%0d %0d %0d %0d\", w, k.f1, k.f2, fz.f1);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "7 42 1 5\n");
}

TEST(UserNettypeSim, ResolutionFunctionRunsAgainWhenADriverChanges) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  function automatic int isum(input int driver[]);\n"
                       "    isum = 0;\n"
                       "    foreach (driver[i]) isum += driver[i];\n"
                       "  endfunction\n"
                       "  nettype int wisum with isum;\n"
                       "  wisum w;\n"
                       "  int a = 3, b = 4;\n"
                       "  assign w = a;\n"
                       "  assign w = b;\n"
                       "  initial begin\n"
                       "    #1 $display(\"%0d\", w);\n"
                       "    a = 10;\n"
                       "    #1 $display(\"%0d\", w);\n"
                       "    b = 20;\n"
                       "    #1 $display(\"%0d\", w);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7\n14\n30\n");
}

TEST(UserNettypeSim, ResolutionFunctionTakesEveryDriverOfThree) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  function automatic int isum(input int driver[]);\n"
                       "    isum = 0;\n"
                       "    foreach (driver[i]) isum += driver[i];\n"
                       "  endfunction\n"
                       "  nettype int wisum with isum;\n"
                       "  wisum w;\n"
                       "  int a = 3, b = 4, c = 5;\n"
                       "  assign w = a;\n"
                       "  assign w = b;\n"
                       "  assign w = c;\n"
                       "  initial #1 $display(\"%0d\", w);\n"
                       "endmodule\n",
                       f),
            "12\n");
}

TEST(UserNettypeSim, ClassStructThroughATypedefOfASpecialization) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class Base #(parameter p = 1);\n"
                 "    typedef struct { real r; bit [p-1:0] data; } S;\n"
                 "  endclass\n"
                 "  typedef Base#(32) MyBaseT;\n"
                 "  typedef Base#(64) MyBaseType;\n"
                 "  nettype MyBaseT::S narrowT;\n"
                 "  nettype MyBaseType::S wideT;\n"
                 "  narrowT net1;\n"
                 "  wideT net2;\n"
                 "  MyBaseT::S s1;\n"
                 "  MyBaseType::S s2;\n"
                 "  assign net1 = s1;\n"
                 "  assign net2 = s2;\n"
                 "  initial begin\n"
                 "    s1.data = 5; s1.r = 2.5; s2.data = 64'h1_0000_0003;\n"
                 "    #1;\n"
                 "    $display(\"%0d %0d %0d %0d %f %0h\", $bits(net1),\n"
                 "             $bits(net2.data), $bits(net1.data), net1.data,\n"
                 "             net1.r, net2.data);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "96 64 32 5 2.500000 100000003\n");
}

TEST(UserNettypeSim, ResolutionThroughAClassStaticMethod) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C;\n"
                 "  static function logic [7:0] res(input logic [7:0] d[]);\n"
                 "    res = 0;\n"
                 "    foreach (d[i]) res = res | d[i];\n"
                 "  endfunction\n"
                 "endclass\n"
                 "package P;\n"
                 "  class Q;\n"
                 "    static function int res(input int d[]);\n"
                 "      res = 0;\n"
                 "      foreach (d[i]) res += d[i];\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "endpackage\n"
                 "class Base #(parameter p = 1);\n"
                 "  static function int Tsum(input int d[]);\n"
                 "    Tsum = p;\n"
                 "    foreach (d[i]) Tsum += d[i];\n"
                 "  endfunction\n"
                 "endclass\n"
                 "typedef Base#(32) MyBaseT;\n"
                 "module t;\n"
                 "  nettype logic [7:0] wc with C::res;\n"
                 "  nettype int wq with P::Q::res;\n"
                 "  nettype int wb with MyBaseT::Tsum;\n"
                 "  wc nc;\n"
                 "  wq nq;\n"
                 "  wb nb;\n"
                 "  assign nc = 8'h0f;\n"
                 "  assign nc = 8'hf0;\n"
                 "  assign nq = 3;\n"
                 "  assign nq = 4;\n"
                 "  assign nb = 1;\n"
                 "  assign nb = 2;\n"
                 "  initial begin\n"
                 "    #1;\n"
                 "    $display(\"%0h %0d %0d\", nc, nq, nb);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "ff 7 35\n");
}

TEST(UserNettypeSim, RenamedPackageNettypeResolvesThroughThePackagesFunction) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package P;\n"
                 "  function automatic logic [3:0] pres(input logic [3:0] "
                 "d[]);\n"
                 "    pres = 4'hf;\n"
                 "    foreach (d[i]) pres = pres & d[i];\n"
                 "  endfunction\n"
                 "  nettype logic [3:0] nt with pres;\n"
                 "endpackage\n"
                 "module t;\n"
                 "  function automatic logic [3:0] mres(input logic [3:0] "
                 "d[]);\n"
                 "    mres = 0;\n"
                 "    foreach (d[i]) mres = mres | d[i];\n"
                 "  endfunction\n"
                 "  nettype logic [3:0] nt with mres;\n"
                 "  nettype P::nt pnt;\n"
                 "  pnt n;\n"
                 "  assign n = 4'h3;\n"
                 "  assign n = 4'h5;\n"
                 "  initial begin\n"
                 "    #1;\n"
                 "    $display(\"%0h\", n);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1\n");
}

TEST(UserNettypeSim, NetOfAPackageScopedNettypeResolvesThroughThePackagesFunc) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package P;\n"
                 "  function automatic logic [3:0] pres(input logic [3:0] "
                 "d[]);\n"
                 "    pres = 4'hf;\n"
                 "    foreach (d[i]) pres = pres & d[i];\n"
                 "  endfunction\n"
                 "  nettype logic [3:0] nt with pres;\n"
                 "endpackage\n"
                 "module t;\n"
                 "  P::nt n;\n"
                 "  assign n = 4'h3;\n"
                 "  assign n = 4'h5;\n"
                 "  initial begin\n"
                 "    #1;\n"
                 "    $display(\"%0h\", n);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1\n");
}

TEST(UserNettypeSim, NetOfAUnitScopedNettypeResolvesThroughTheUnitsFunc) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("function automatic logic [3:0] ures(input logic [3:0] d[]);\n"
                 "  ures = 4'hf;\n"
                 "  foreach (d[i]) ures = ures & d[i];\n"
                 "endfunction\n"
                 "nettype logic [3:0] nt with ures;\n"
                 "module t;\n"
                 "  function automatic logic [3:0] mres(input logic [3:0] "
                 "d[]);\n"
                 "    mres = 0;\n"
                 "    foreach (d[i]) mres = mres | d[i];\n"
                 "  endfunction\n"
                 "  nettype logic [3:0] nt with mres;\n"
                 "  $unit::nt n;\n"
                 "  assign n = 4'h3;\n"
                 "  assign n = 4'h5;\n"
                 "  initial begin\n"
                 "    #1;\n"
                 "    $display(\"%0h\", n);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1\n");
}

TEST(UserNettypeSim, ADrivenResolvedNetResolvesItsDriversWhereverDeclared) {
  ExpectPrintedInEveryNetBodyPlace(
      "  function automatic int isum(input int d []);\n"
      "    isum = 100;\n"
      "    foreach (d[i]) isum += d[i];\n"
      "  endfunction\n"
      "  nettype int wsum with isum;\n",
      "  wsum n;\n"
      "  assign n = 3;\n"
      "  assign n = 4;\n"
      "  initial #1 $display(\"%0d\", n);\n",
      "107\n");
}

TEST(UserNettypeSim, EachNetOfAnArrayOfResolvedNetsResolvesItsOwnDrivers) {
  ExpectPrintedInEveryNetBodyPlace(
      "  function automatic int isum(input int d []);\n"
      "    isum = 100;\n"
      "    foreach (d[i]) isum += d[i];\n"
      "  endfunction\n"
      "  nettype int wsum with isum;\n",
      "  wsum m [2];\n"
      "  wsum d [2:1];\n"
      "  assign m[0] = 3;\n"
      "  assign m[0] = 4;\n"
      "  assign m[1] = 5;\n"
      "  assign m = '{10, 20};\n"
      "  assign d[2] = 7;\n"
      "  initial #1 $display(\"%0d %0d %0d %0d\", m[0], m[1], d[2], d[1]);\n",
      "117 125 107 100\n");
}

static std::string ArrayResolutionFunctions(std::string_view type) {
  const std::string kType(type);
  return "  function automatic " + kType + " asum(input " + kType +
         " d []);\n"
         "    int r [2];\n"
         "    r = '{0, 0};\n"
         "    foreach (d[i]) begin\n"
         "      r[0] += d[i][0];\n"
         "      r[1] += d[i][1];\n"
         "    end\n"
         "    return r;\n"
         "  endfunction\n"
         "  function automatic " +
         kType + " aswap(input " + kType +
         " d []);\n"
         "    int r [2];\n"
         "    r = '{5, 7};\n"
         "    if (d.size() > 0) r = '{d[0][1], d[0][0]};\n"
         "    return r;\n"
         "  endfunction\n";
}

TEST(UserNettypeSim, AnUnpackedArrayNettypeResolvesEachDriversWholeArray) {
  ExpectPrintedInEveryNetBodyPlace(
      "  typedef int TI [2];\n" + ArrayResolutionFunctions("TI") +
          "  nettype TI wS with asum;\n"
          "  nettype TI wW with aswap;\n",
      "  wS w;\n"
      "  wW s, u;\n"
      "  wS m [2];\n"
      "  assign w = '{1, 2};\n"
      "  assign w = '{10, 20};\n"
      "  assign s = '{1, 2};\n"
      "  assign m[0] = '{1, 2};\n"
      "  assign m[0] = '{10, 20};\n"
      "  assign m[1] = '{3, 4};\n"
      "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\",\n"
      "      w[0], w[1], s[0], s[1], u[0], u[1], m[0][0], m[0][1], m[1][0],\n"
      "      m[1][1]);\n",
      "11 22 2 1 5 7 11 22 3 4\n");
}

TEST(UserNettypeSim, AnArrayNettypeFromAPackageTheUnitOrAnAliasResolvesWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef int UT [2];\n" + ArrayResolutionFunctions("UT") +
              "package Q; typedef int QT [2]; endpackage\n"
              "package P;\n" +
              ArrayResolutionFunctions("Q::QT") +
              "endpackage\n"
              "module t;\n"
              "  typedef int TD [1:0];\n"
              "  function automatic TD dswap(input TD d []);\n"
              "    TD r;\n"
              "    r = '{d[0][0], d[0][1]};\n"
              "    return r;\n"
              "  endfunction\n"
              "  nettype UT wU with asum;\n"
              "  nettype Q::QT wP with P::aswap;\n"
              "  nettype TD wD with dswap;\n"
              "  nettype wU wA;\n"
              "  wU a;\n"
              "  wP b;\n"
              "  wD c;\n"
              "  wA e;\n"
              "  assign a = '{1, 2};\n"
              "  assign a = '{10, 20};\n"
              "  assign b = '{3, 4};\n"
              "  assign c = '{1, 2};\n"
              "  assign e = '{1, 2};\n"
              "  assign e = '{3, 4};\n"
              "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\",\n"
              "      a[0], a[1], b[0], b[1], c[1], c[0], e[0], e[1]);\n"
              "endmodule\n",
          f),
      "11 22 4 3 2 1 4 6\n");
}

static std::string RowResolutionFunctions(std::string_view type) {
  const std::string kType(type);
  return "  function automatic " + kType + " msum(input " + kType +
         " d []);\n"
         "    int r [2][3];\n"
         "    r = '{'{0, 0, 0}, '{0, 0, 0}};\n"
         "    foreach (d[i])\n"
         "      for (int j = 0; j < 2; j++)\n"
         "        for (int k = 0; k < 3; k++) r[j][k] += d[i][j][k];\n"
         "    return r;\n"
         "  endfunction\n"
         "  function automatic " +
         kType + " mmove(input " + kType +
         " d []);\n"
         "    int r [2][3];\n"
         "    r = '{'{7, 8, 9}, '{1, 2, 3}};\n"
         "    if (d.size() > 0)\n"
         "      for (int k = 0; k < 3; k++) begin\n"
         "        r[0][k] = d[0][1][k];\n"
         "        r[1][k] = d[0][0][k];\n"
         "      end\n"
         "    return r;\n"
         "  endfunction\n";
}

TEST(UserNettypeSim, AMultidimensionalArrayNettypeResolvesWholeArrays) {
  ExpectPrintedInEveryNetBodyPlace(
      "  typedef int T2 [2][3];\n" + RowResolutionFunctions("T2") +
          "  nettype T2 w2s with msum;\n"
          "  nettype T2 w2m with mmove;\n",
      "  w2s n;\n"
      "  w2m s, u;\n"
      "  w2s m [2];\n"
      "  assign n = '{'{1, 2, 3}, '{4, 5, 6}};\n"
      "  assign n = '{'{10, 20, 30}, '{40, 50, 60}};\n"
      "  assign s = '{'{1, 2, 3}, '{4, 5, 6}};\n"
      "  assign m[1] = '{'{1, 1, 1}, '{2, 2, 2}};\n"
      "  assign m[1] = '{'{3, 3, 3}, '{4, 4, 4}};\n"
      "  assign m[0] = '{'{5, 6, 7}, '{8, 9, 10}};\n"
      "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\",\n"
      "      n[0][1], n[1][2], s[0][0], s[1][2], u[0][0], u[1][2], "
      "m[1][0][2],\n"
      "      m[1][1][0], m[0][0][0], m[0][1][2]);\n",
      "22 66 4 3 7 3 4 6 5 10\n");
}

TEST(UserNettypeSim, AMultidimensionalNettypeFromAPackageOrTheUnitIsWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef int UT [2][3];\n" + RowResolutionFunctions("UT") +
              "package Q; typedef int QT [2][3]; endpackage\n"
              "package P;\n" +
              RowResolutionFunctions("Q::QT") +
              "endpackage\n"
              "module t;\n"
              "  typedef int TD [1:0][0:2];\n"
              "  function automatic TD dmove(input TD d []);\n"
              "    TD r;\n"
              "    for (int k = 0; k < 3; k++) begin\n"
              "      r[1][k] = d[0][0][k];\n"
              "      r[0][k] = d[0][1][k];\n"
              "    end\n"
              "    return r;\n"
              "  endfunction\n"
              "  nettype UT wU with msum;\n"
              "  nettype Q::QT wP with P::mmove;\n"
              "  nettype TD wD with dmove;\n"
              "  nettype wU wA;\n"
              "  wU a;\n"
              "  wP b;\n"
              "  wD c;\n"
              "  wA e;\n"
              "  assign a = '{'{1, 2, 3}, '{4, 5, 6}};\n"
              "  assign a = '{'{10, 20, 30}, '{40, 50, 60}};\n"
              "  assign b = '{'{1, 2, 3}, '{4, 5, 6}};\n"
              "  assign c = '{'{1, 2, 3}, '{4, 5, 6}};\n"
              "  assign e = '{'{1, 1, 1}, '{1, 1, 1}};\n"
              "  assign e = '{'{2, 2, 2}, '{2, 2, 2}};\n"
              "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\",\n"
              "      a[0][0], a[1][2], b[0][0], b[1][2], c[1][0], c[0][2],\n"
              "      e[0][1], e[1][2]);\n"
              "endmodule\n",
          f),
      "11 66 4 3 4 3 3 3\n");
}

TEST(UserNettypeSim, RealShortrealAndStructNettypesResolveTheirDrivers) {
  ExpectPrintedInEveryNetBodyPlace(
      "  typedef struct { real field1; bit field2; } T;\n"
      "  function automatic T Tsum(input T driver []);\n"
      "    Tsum.field1 = 0.0;\n"
      "    foreach (driver[i]) Tsum.field1 += driver[i].field1;\n"
      "  endfunction\n"
      "  function automatic real rsum(input real d []);\n"
      "    rsum = 0.5;\n"
      "    foreach (d[i]) rsum += d[i];\n"
      "  endfunction\n"
      "  function automatic shortreal ssum(input shortreal d []);\n"
      "    ssum = 0.25;\n"
      "    foreach (d[i]) ssum += d[i];\n"
      "  endfunction\n"
      "  nettype T wTsum with Tsum;\n"
      "  nettype real wr with rsum;\n"
      "  nettype shortreal ws with ssum;\n",
      "  wTsum t;\n"
      "  wr r;\n"
      "  ws s;\n"
      "  assign t = '{1.5, 1'b1};\n"
      "  assign t = '{2.25, 1'b0};\n"
      "  assign r = 1.25;\n"
      "  assign r = 2.0;\n"
      "  assign s = 1.5;\n"
      "  assign s = 0.25;\n"
      "  initial #1 $display(\"%.2f %0d %.2f %.2f\", t.field1, t.field2, r, "
      "s);\n",
      "3.75 0 3.75 2.00\n");
}

TEST(UserNettypeSim, EachDriverOfARealOrShortrealNetTakesTheNetsType) {
  ExpectPrintedInEveryNetBodyPlace(
      "  function automatic real rsum(input real d []);\n"
      "    rsum = 0.5;\n"
      "    foreach (d[i]) rsum += d[i];\n"
      "  endfunction\n"
      "  function automatic shortreal ssum(input shortreal d []);\n"
      "    ssum = 0.25;\n"
      "    foreach (d[i]) ssum += d[i];\n"
      "  endfunction\n"
      "  function automatic realtime tsum(input realtime d []);\n"
      "    tsum = 0.0;\n"
      "    foreach (d[i]) tsum += d[i];\n"
      "  endfunction\n"
      "  typedef real TR [2];\n"
      "  function automatic TR radd(input TR d []);\n"
      "    real q [2];\n"
      "    q = '{0.0, 0.0};\n"
      "    foreach (d[i]) begin\n"
      "      q[0] += d[i][0];\n"
      "      q[1] += d[i][1];\n"
      "    end\n"
      "    return q;\n"
      "  endfunction\n"
      "  nettype real wr with rsum;\n"
      "  nettype shortreal ws with ssum;\n"
      "  nettype realtime wt with tsum;\n"
      "  nettype TR wra with radd;\n",
      "  wr r, ri;\n"
      "  wt tn;\n"
      "  ws s, si;\n"
      "  wra v;\n"
      "  shortreal sv = 1.5;\n"
      "  assign r = 1.25;\n"
      "  assign r = sv;\n"
      "  assign s = 1.5;\n"
      "  assign s = 0.25;\n"
      "  assign si = 2;\n"
      "  assign ri = -3;\n"
      "  assign v = '{1, 2.5};\n"
      "  assign v = '{4, 0.25};\n"
      "  assign tn = 3;\n"
      "  assign tn = 0.75;\n"
      "  initial #1 $display(\"%.2f %.2f %.2f %.2f %.2f %.2f %.2f\", r, s, "
      "si,\n"
      "      ri, v[0], v[1], tn);\n",
      "3.25 2.00 2.25 -2.50 5.00 2.75 3.75\n");
}

TEST(UserNettypeSim, EachDriverOfACompilationUnitRealNetTakesTheNetsType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef real UR;\n"
                 "function automatic real usum(input real d []);\n"
                 "  usum = 0.0;\n"
                 "  foreach (d[i]) usum += d[i];\n"
                 "endfunction\n"
                 "function automatic shortreal vsum(input shortreal d []);\n"
                 "  vsum = 0.0;\n"
                 "  foreach (d[i]) vsum += d[i];\n"
                 "endfunction\n"
                 "nettype UR wu with usum;\n"
                 "nettype shortreal wv with vsum;\n"
                 "wu un;\n"
                 "wv vn;\n"
                 "module t;\n"
                 "  assign un = 3;\n"
                 "  assign un = 0.5;\n"
                 "  assign vn = 1.75;\n"
                 "  initial #1 $display(\"%.2f %.2f\", un, vn);\n"
                 "endmodule\n",
                 f),
      "3.50 1.75\n");
}

TEST(UserNettypeSim, ArraysOfVectorsRealsStructsAndBytesResolveWhole) {
  ExpectPrintedInEveryNetBodyPlace(
      "  typedef logic [3:0] TL [2];\n"
      "  typedef real TR [2];\n"
      "  typedef struct { int a; int b; } S;\n"
      "  typedef S TS [2];\n"
      "  typedef byte TB [2];\n"
      "  function automatic TL lor(input TL d []);\n"
      "    logic [3:0] r [2];\n"
      "    r = '{4'b0000, 4'b0000};\n"
      "    foreach (d[i]) begin\n"
      "      r[0] |= d[i][0];\n"
      "      r[1] |= d[i][1];\n"
      "    end\n"
      "    return r;\n"
      "  endfunction\n"
      "  function automatic TR radd(input TR d []);\n"
      "    real r [2];\n"
      "    r = '{0.0, 0.0};\n"
      "    foreach (d[i]) begin\n"
      "      r[0] += d[i][0];\n"
      "      r[1] += d[i][1];\n"
      "    end\n"
      "    return r;\n"
      "  endfunction\n"
      "  function automatic TS sadd(input TS d []);\n"
      "    S r [2];\n"
      "    r[0] = '{0, 0};\n"
      "    r[1] = '{0, 0};\n"
      "    foreach (d[i])\n"
      "      for (int j = 0; j < 2; j++) begin\n"
      "        r[j].a += d[i][j].a;\n"
      "        r[j].b += d[i][j].b;\n"
      "      end\n"
      "    return r;\n"
      "  endfunction\n"
      "  function automatic TB bmin(input TB d []);\n"
      "    byte r [2];\n"
      "    r = '{127, 127};\n"
      "    foreach (d[i]) begin\n"
      "      if (d[i][0] < r[0]) r[0] = d[i][0];\n"
      "      if (d[i][1] < r[1]) r[1] = d[i][1];\n"
      "    end\n"
      "    return r;\n"
      "  endfunction\n"
      "  nettype TL wl with lor;\n"
      "  nettype TR wra with radd;\n"
      "  nettype TS wst with sadd;\n"
      "  nettype TB wb with bmin;\n",
      "  wl l;\n"
      "  wra v;\n"
      "  wst s;\n"
      "  wb b;\n"
      "  S s0, s1;\n"
      "  assign l = '{4'b0001, 4'bx000};\n"
      "  assign l = '{4'b0010, 4'b0100};\n"
      "  assign v = '{1.5, 2.25};\n"
      "  assign v = '{0.5, 0.25};\n"
      "  assign s = '{'{1, 2}, '{3, 4}};\n"
      "  assign s = '{'{10, 20}, '{30, 40}};\n"
      "  assign b = '{-3, 5};\n"
      "  assign b = '{2, -7};\n"
      "  initial begin\n"
      "    #1 s0 = s[0];\n"
      "    s1 = s[1];\n"
      "    $display(\"%b %b %.2f %.2f %0d %0d %0d %0d %0d %0d\", l[0], l[1],\n"
      "        v[0], v[1], s0.a, s0.b, s1.a, s1.b, b[0], b[1]);\n"
      "  end\n",
      "0011 x100 2.00 2.50 11 22 33 44 -3 -7\n");
}

TEST(NettypeOfAPort, ResolvesTheDriversInside) {
  ExpectEachPrints({
      {R"(function automatic logic [3:0] count(input logic [3:0] driver[]);
  return driver.size();
endfunction
nettype logic [3:0] cnt with count;
module ansi(output cnt x);
  assign x = 4'd7;
  assign x = 4'd5;
endmodule
module plain(x);
  output cnt x;
  assign x = 4'd7;
  assign x = 4'd5;
endmodule
module named(.w(x));
  output cnt x;
  assign x = 4'd7;
  assign x = 4'd5;
endmodule
module t;
  wire [3:0] p, q, r;
  ansi a(.x(p));
  plain b(.x(q));
  named c(.w(r));
  initial #1 $display("%0d %0d %0d", p, q, r);
endmodule
)",
       "2 2 2\n"},
      {R"(function automatic logic [3:0] count(input logic [3:0] driver[]);
  return driver.size();
endfunction
nettype logic [3:0] cnt with count;
nettype logic [3:0] bare;
module mid(input cnt x, input bare y);
endmodule
module t;
  logic [3:0] v = 9;
  mid m(.x(v), .y(v));
  initial #1 $display("%0d %0d", m.x, m.y);
endmodule
)",
       "1 9\n"},
      {R"(nettype logic bit_net;
module mid(.w(x), .v(y));
  input bit_net x;
  output bit_net y;
  assign y = x;
endmodule
module t;
  logic p = 1;
  wire q;
  mid m(.w(p), .v(q));
  initial #1 $display("%b %b", m.x, q);
endmodule
)",
       "1 1\n"},
  });
}
