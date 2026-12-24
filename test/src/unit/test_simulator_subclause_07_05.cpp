#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(DynamicArraySimulation, DeclWithInitHasElements) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[] = '{10, 20, 30};\n"
      "  int result;\n"
      "  initial result = d[1];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 20u);
}

TEST(DynamicArraySimulation, DefaultUninitializedSizeZero) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[];\n"
      "  int result;\n"
      "  initial result = d.size();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0u);
}

TEST(DynamicArraySimulation, DeclWithInitCorrectSize) {
  auto v = RunAndGet(
      "module t;\n"
      "  int d[] = '{5, 6, 7, 8};\n"
      "  int result;\n"
      "  initial result = d.size();\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 4u);
}

TEST(DynamicArraySimulation, PackedVectorElementHoldsValue) {
  auto v = RunAndGet(
      "module t;\n"
      "  logic [7:0] d[] = '{8'hA1, 8'hB2, 8'hC3};\n"
      "  int result;\n"
      "  initial result = d[2];\n"
      "endmodule\n",
      "result");
  EXPECT_EQ(v, 0xC3u);
}

TEST(DynamicArraySimulation, BlockDeclaredDynamicArraySizedByNewHoldsElements) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  int y;\n"
                      "  initial begin\n"
                      "    int d[];\n"
                      "    d = new[3];\n"
                      "    d[1] = 5;\n"
                      "    y = d[1] + d.size();\n"
                      "  end\n"
                      "endmodule\n",
                      "y"),
            8u);
}

TEST(DynamicArraySimulation, ElementWriteTakesTheElementWidth) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  int y;\n"
                      "  initial begin\n"
                      "    byte d[];\n"
                      "    d = new[2];\n"
                      "    d[0] = 1;\n"
                      "    d[1] = 300;\n"
                      "    y = $bits(d[0]) * 1000 + d[1];\n"
                      "  end\n"
                      "endmodule\n",
                      "y"),
            8044u);
}

TEST(DynamicArraySimulation, FunctionBodyDynamicArraySizedByNewHoldsElements) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  function int f();\n"
                      "    int d[];\n"
                      "    d = new[3];\n"
                      "    d[1] = 5;\n"
                      "    return d[1] + d.size();\n"
                      "  endfunction\n"
                      "  int y;\n"
                      "  initial y = f();\n"
                      "endmodule\n",
                      "y"),
            8u);
}

TEST(DynamicArraySimulation,
     BlockDeclaredDynamicArraySizedByItsNewInitializer) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  int y;\n"
                      "  initial begin\n"
                      "    static int d[] = new[3];\n"
                      "    y = d.size();\n"
                      "  end\n"
                      "endmodule\n",
                      "y"),
            3u);
}

TEST(DynamicArraySimulation, FunctionBodyDynamicArraySizedByItsNewInitializer) {
  EXPECT_EQ(RunAndGet("module t;\n"
                      "  function int f();\n"
                      "    static int d[] = new[3];\n"
                      "    int e[];\n"
                      "    d[1] = 5;\n"
                      "    e = new[4](d);\n"
                      "    return e.size() * 100 + e[1] + e[3];\n"
                      "  endfunction\n"
                      "  int y;\n"
                      "  initial y = f();\n"
                      "endmodule\n",
                      "y"),
            405u);
}

TEST(DynamicArraySim, MemberOfAStructElement) {
  const char* src =
      "module t;\n"
      "  typedef struct { int f1; bit f2; } T;\n"
      "  T md[];\n"
      "  int mod, loc, fn;\n"
      "  function automatic int g(input T a[]);\n"
      "    return a[1].f1;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    T ld[];\n"
      "    T e;\n"
      "    md = new[2];\n"
      "    ld = new[2];\n"
      "    e.f1 = 9;\n"
      "    e.f2 = 1;\n"
      "    md[1] = e;\n"
      "    ld[1] = e;\n"
      "    mod = md[1].f1;\n"
      "    loc = ld[1].f1;\n"
      "    fn = g(md);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "mod"), 9u);
  EXPECT_EQ(RunAndGet(src, "loc"), 9u);
  EXPECT_EQ(RunAndGet(src, "fn"), 9u);
}

TEST(DynamicArraySim, PropertyOfClassHandlesSizedByNew) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class Item;\n"
      "    int id;\n"
      "    function new(int i); id = i; endfunction\n"
      "  endclass\n"
      "  class Holder;\n"
      "    Item items[];\n"
      "    function void fill(int n); items = new[n];\n"
      "      foreach (items[i]) items[i] = new(10 + i); endfunction\n"
      "    function int total(); int s = 0; foreach (items[i]) s += "
      "items[i].id;\n"
      "      return s; endfunction\n"
      "  endclass\n"
      "  Holder h, g;\n"
      "  initial begin\n"
      "    h = new; h.fill(3); g = new;\n"
      "    g.items = new[2]; g.items[1] = new(5);\n"
      "    $display(\"%0d %0d %0d %0d\", h.items[2].id, h.total(),\n"
      "             g.items.size(), g.items[1].id);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "12 33 2 5\n");
}

TEST(DynamicArraySimulation, AnElementReadsWithTheElementTypesSignedness) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  bit [31:0] ud[];\n"
      "  int d[];\n"
      "  bit [31:0] u;\n"
      "  initial begin\n"
      "    u = 32'hDEADBEEF;\n"
      "    ud = new[1]; d = new[1];\n"
      "    ud[0] = -5; d[0] = u;\n"
      "    $display(\"%0d %0d\", ud[0] < 0, d[0] < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0 1\n");
}

TEST(DynamicArraySimulation, AnElementOfAPackageDynamicArrayReadsSigned) {
  SimFixture f;
  auto out = RunCapture(
      "package p;\n"
      "  int d[];\n"
      "endpackage\n"
      "module t;\n"
      "  bit [31:0] u;\n"
      "  initial begin\n"
      "    u = 32'hDEADBEEF;\n"
      "    p::d = new[1];\n"
      "    p::d[0] = u;\n"
      "    $display(\"%0d\", p::d[0] < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1\n");
}

TEST(DynamicArraySimulation, AnElementOfADynamicArrayFormalReadsSigned) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  int d[];\n"
      "  bit [31:0] u;\n"
      "  function int negative(int a[]);\n"
      "    return a[0] < 0;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    u = 32'hDEADBEEF;\n"
      "    d = new[1];\n"
      "    d[0] = u;\n"
      "    $display(\"%0d\", negative(d));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1\n");
}

TEST(DynamicArraySim, ClauseExamplesAndElementsOfEveryKindOfType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef struct {int a; logic [1:0] b;} s_t;\n"
          "  class K; int v = 3; endclass\n"
          "  bit [3:0] nibble []; integer mem [2][]; s_t sd []; K kd [];\n"
          "  int dq [][$];\n"
          "  initial begin\n"
          "    nibble = new[2]; nibble[1] = 4'ha; mem[1] = new[3]; "
          "mem[1][2] = 6;\n"
          "    sd = new[1]; sd[0] = '{4, 2'b1x}; kd = new[2]; kd[1] = new;\n"
          "    dq = new[2]; dq[1].push_back(7);\n"
          "    $display(\"%h %0d %0d %0d %0d %0d %b %0d %0d %0d\", nibble[1], "
          "$bits(nibble[0]), mem[0].size(), mem[1][2], $isunknown(mem[1][0]), "
          "sd[0].a, sd[0].b, kd[1].v, kd[0] == null, dq[1][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "a 4 0 6 1 4 1x 3 1 7\n");
}

TEST(DynamicArraySim, APackageOrUnitFixedArrayOfVariableSizeArraysHoldsEach) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package pk;\n"
          "  int n [2][];\n"
          "  int q [3:1][$];\n"
          "endpackage\n"
          "int un [2][];\n"
          "int uq [2][$];\n"
          "module t;\n"
          "  import pk::*;\n"
          "  initial begin\n"
          "    pk::n[1] = new[3]; pk::n[1][2] = 6; n[0] = new[1]; n[0][0] = "
          "4;\n"
          "    pk::q[3].push_back(7); q[1].push_back(8); q[1].push_back(9);\n"
          "    un[0] = new[2]; un[0][1] = 5; uq[1].push_back(3);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", pk::n[0].size(), "
          "n[1].size(), pk::n[1][2], pk::n[0][0], n[1][0]);\n"
          "    $display(\"%0d %0d %0d %0d\", q[3].size(), pk::q[1].size(), "
          "pk::q[3][0], q[1][1]);\n"
          "    $display(\"%0d %0d %0d %0d %0d\", un[0].size(), un[1].size(), "
          "un[0][1], uq[0].size(), uq[1][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 3 6 4 0\n1 2 7 9\n2 0 5 0 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(DynamicArraySim, EventElementIsTriggeredAndWaitedOn) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  event ev [];\n"
                 "  initial begin\n"
                 "    ev = new[1];\n"
                 "    fork\n"
                 "      begin @(ev[0]); $display(\"ev %0t\", $time); end\n"
                 "      begin #1 ->ev[0]; end\n"
                 "    join\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "ev 1\n");
}

TEST(DynamicArraySim, NewMakesEachEventElementAnEventOfItsOwn) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  event d [] = new[2];\n"
          "  event f [2][];\n"
          "  event r [][];\n"
          "  initial begin\n"
          "    f[1] = new[2]; r = new[2]; r[1] = new[1];\n"
          "    fork\n"
          "      begin @(d[0]); $display(\"d0 %0t\", $time); end\n"
          "      begin @(d[1]); $display(\"d1 %0t\", $time); end\n"
          "      begin @(f[1][0]); $display(\"f10 %0t\", $time); end\n"
          "      begin @(f[1][1]); $display(\"f11 %0t\", $time); end\n"
          "      begin @(r[1][0]); $display(\"r10 %0t\", $time); end\n"
          "      begin\n"
          "        #1 -> d[1]; #1 -> f[1][0]; #1 -> r[1][0]; #1 -> d[0];\n"
          "        #1 -> f[1][1];\n"
          "      end\n"
          "    join\n"
          "  end\n"
          "endmodule\n",
          f),
      "d1 1\nf10 2\nr10 3\nd0 4\nf11 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArraySim, ResizingKeepsTheEventsHeldAndAddsNewOnes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  event d [];\n"
                       "  event kept [$];\n"
                       "  initial begin\n"
                       "    d = new[1];\n"
                       "    kept.push_back(d[0]);\n"
                       "    d = new[2](d);\n"
                       "    fork\n"
                       "      begin @(kept[0]); $display(\"kept %0t\", $time); "
                       "end\n"
                       "      begin @(d[1]); $display(\"added %0t\", $time); "
                       "end\n"
                       "      begin #1 -> d[0]; #1 -> d[1]; end\n"
                       "    join\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "kept 1\nadded 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArraySim, EventElementsOfAPackageAndATaskAreTriggeredAndWaitedOn) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  event pd [] = new[2];\n"
                 "  event pq [$];\n"
                 "endpackage\n"
                 "module t;\n"
                 "  import p::*;\n"
                 "  task automatic own();\n"
                 "    event l [];\n"
                 "    event q [$];\n"
                 "    l = new[2];\n"
                 "    q.push_back(l[1]);\n"
                 "    fork\n"
                 "      begin @(l[0]); $display(\"l0 %0t\", $time); end\n"
                 "      begin @(l[1]); $display(\"l1 %0t\", $time); end\n"
                 "      begin #1 -> q[0]; #1 -> l[0]; end\n"
                 "    join\n"
                 "  endtask\n"
                 "  initial begin\n"
                 "    pq.push_back(pd[0]);\n"
                 "    fork\n"
                 "      begin @(p::pd[0]); $display(\"pd0 %0t\", $time); end\n"
                 "      begin @(pd[1]); $display(\"pd1 %0t\", $time); end\n"
                 "      begin #1 -> pd[1]; #1 -> pq[0]; end\n"
                 "    join\n"
                 "    own();\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "pd1 1\npd0 2\nl1 3\nl0 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArraySim, NewEnumAndChandleElementsStartAtTheirTypesDefaults) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  typedef enum logic [1:0] {PA = 2'd1, PB = 2'd2} px_t;\n"
          "  typedef enum int {PR = 3, PS = 4} pz_t;\n"
          "  px_t x [] = new[2];\n"
          "  pz_t z [] = new[2];\n"
          "  chandle c [] = new[2];\n"
          "endpackage\n"
          "module t;\n"
          "  typedef enum logic [1:0] {A = 2'd1, B = 2'd2} x_t;\n"
          "  typedef enum int {R = 3, S = 4} z_t;\n"
          "  class K; x_t x []; z_t z []; chandle c []; endclass\n"
          "  x_t x []; z_t z []; chandle c [];\n"
          "  K k = new;\n"
          "  function automatic void own();\n"
          "    x_t lx []; z_t lz []; chandle lc [];\n"
          "    lx = new[2]; lz = new[2]; lc = new[2];\n"
          "    $display(\"%0d %b %0d %0d\", lx.size(), lx[1], lz[1],\n"
          "             lc[1] == null);\n"
          "  endfunction\n"
          "  initial begin\n"
          "    x = new[2]; z = new[2]; c = new[2];\n"
          "    k.x = new[2]; k.z = new[2]; k.c = new[2];\n"
          "    $display(\"%0d %b %0d %0d\", x.size(), x[1], z[1],\n"
          "             c[1] == null);\n"
          "    $display(\"%0d %b %0d %0d\", k.x.size(), k.x[1], k.z[1],\n"
          "             k.c[1] == null);\n"
          "    $display(\"%0d %b %0d %0d\", p::x.size(), p::x[1], p::z[1],\n"
          "             p::c[1] == null);\n"
          "    own();\n"
          "  end\n"
          "endmodule\n",
          f),
      "2 xx 0 1\n2 xx 0 1\n2 xx 0 1\n2 xx 0 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArraySim, AClassPropertyWithFurtherDimensionsHoldsItsElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef int a_t [2];\n"
                 "  typedef int dq_t [];\n"
                 "  class K;\n"
                 "    int p [][0:1][0:1];\n"
                 "    int o [][3];\n"
                 "    int dq [][];\n"
                 "    a_t td [];\n"
                 "    dq_t dd [];\n"
                 "    static int sd [][2];\n"
                 "    function int grow();\n"
                 "      dq = new[3]; dq[2] = new[1]; dq[2][0] = 11;\n"
                 "      return dq.size() * 100 + dq[2][0];\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  K k;\n"
                 "  int q1 [$];\n"
                 "  int n;\n"
                 "  initial begin\n"
                 "    k = new;\n"
                 "    q1.push_back(5); q1.push_back(6);\n"
                 "    k.p = new[1]; k.p[0][1][0] = 3;\n"
                 "    k.o = new[2]; k.o[1][2] = 4;\n"
                 "    k.dq = new[2]; k.dq[1] = q1;\n"
                 "    k.td = new[2]; k.td[1] = '{5, 6};\n"
                 "    k.dd = new[1]; k.dd[0] = new[3]; k.dd[0][2] = 9;\n"
                 "    K::sd = new[1]; K::sd[0][1] = 7;\n"
                 "    $display(\"%0d %0d %0d %0d\", k.p.size(), k.p[0][1][0], "
                 "k.o.size(), k.o[1][2]);\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", k.dq.size(), "
                 "k.dq[1][1], k.td.size(), k.td[1][1], k.dd[0].size(), "
                 "k.dd[0][2]);\n"
                 "    $display(\"%0d %0d %p\", k.sd.size(), k.sd[0][1], k.o);\n"
                 "    n = k.grow();\n"
                 "    $display(\"%0d %0d\", n, k.dq[2][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 3 2 4\n2 6 2 6 3 9\n1 7 '{'{0, 0, 0}, '{0, 0, 4}}\n311 11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(DynamicArraySim, DISABLED_ElementThatIsAnAssociativeArrayKeepsItsEntries) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int da [][int];\n"
                       "  initial begin\n"
                       "    da = new[2]; da[1][9] = 5;\n"
                       "    $display(\"%0d %0d\", da[1][9], da[1].num());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 1\n");
}

TEST(DynamicArraySim, AClassPropertyOfDynamicArraysOfArraysStartsEmpty) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  int q [][2][];\n"
                       "  int n = 5;\n"
                       "endclass\n"
                       "module t;\n"
                       "  C c = new;\n"
                       "  initial $display(\"%0d %0d\", c.q.size(), c.n);\n"
                       "endmodule\n",
                       f),
            "0 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
