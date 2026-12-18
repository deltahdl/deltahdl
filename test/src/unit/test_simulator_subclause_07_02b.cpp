#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_final_output.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(StructureMemberKinds, ChandleMemberStartsNull) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct {chandle h; int x;} s;\n"
                       "  initial $display(\"%0d\", s.h == null);\n"
                       "endmodule\n",
                       f),
            "1\n");
}

TEST(StructureMemberKinds, EventMemberIsTriggeredAndWaitedOn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct {event e; int x;} s;\n"
                       "  initial fork\n"
                       "    begin @(s.e); $display(\"got %0t\", $time); end\n"
                       "    begin #1 ->s.e; end\n"
                       "  join\n"
                       "endmodule\n",
                       f),
            "got 1\n");
}

TEST(StructureMemberKinds, AssociativeArrayMemberIsWrittenAndReadByKey) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct {int a [string]; int x;} s;\n"
                       "  initial begin\n"
                       "    s.a[\"k\"] = 4; s.a[\"m\"] = 5;\n"
                       "    $display(\"%0d %0d %0d\", s.a[\"k\"], s.a[\"m\"], "
                       "s.a.num());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4 5 2\n");
}

TEST(StructureMemberKinds, VirtualInterfaceMemberReachesItsInstance) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("interface I; int w = 6; endinterface\n"
                 "module t;\n"
                 "  I ii();\n"
                 "  struct {virtual I vi; int x;} s;\n"
                 "  initial begin #1 s.vi = ii; $display(\"%0d\", s.vi.w); "
                 "end\n"
                 "endmodule\n",
                 f),
      "6\n");
}

TEST(InPlaceAggregateLocals, FunctionLocalsHoldTheirMembers) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module t;\n"
                "  function automatic int fa();\n"
                "    struct packed {bit [7:0] p; bit [7:0] q;} FL;\n"
                "    struct {int a; int b;} UL;\n"
                "    union packed {bit [15:0] w; bit [15:0] v;} PU;\n"
                "    FL.p = 8'h5A; UL.b = 7; PU.v = 16'h1234;\n"
                "    $display(\"%h %0d %h %h\", FL.p, UL.b, PU.w, FL.p[3:0]);\n"
                "    return 0;\n"
                "  endfunction\n"
                "  function static int fs();\n"
                "    static struct {int a; int b;} UL = '{3, 4};\n"
                "    UL.a = UL.a + 10;\n"
                "    return UL.a;\n"
                "  endfunction\n"
                "  initial begin void'(fa()); $display(\"%0d\", fs()); end\n"
                "endmodule\n",
                f),
            "5a 7 1234 a\n13\n");
}

TEST(InPlaceAggregateLocals, FunctionLocalMembersFollowEachWriteAndTheReturn) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  function automatic int fa();\n"
          "    struct packed {logic [7:0] p; logic [7:0] n;} FL = 16'h1234;\n"
          "    struct {logic [7:0] p; logic [7:0] n;} UL = '{8'h12, 8'h34};\n"
          "    union packed {logic [7:0] p; logic [7:0] n;} QL = 8'h5a;\n"
          "    struct packed {logic [7:0] p; logic [7:0] n;} WL;\n"
          "    struct packed {logic [7:0] p; logic [7:0] n;} AL;\n"
          "    AL = 16'h5678;\n"
          "    WL.p = 8'h56;\n"
          "    $display(\"%h %h | %h %h | %h | %h %h | %h %h\", FL.p, FL.n, "
          "UL.p, UL.n, QL.n, WL, WL.p, AL.p, AL.n);\n"
          "    return FL.p;\n"
          "  endfunction\n"
          "  function static void gs();\n"
          "    struct packed {logic [7:0] p; logic [7:0] n;} GL;\n"
          "    GL = 16'h1234;\n"
          "    GL.n = 8'h99;\n"
          "    $display(\"%h %h %h\", GL.p, GL.n, GL);\n"
          "  endfunction\n"
          "  initial begin\n"
          "    int r;\n"
          "    r = fa();\n"
          "    $display(\"%h\", r);\n"
          "    gs();\n"
          "  end\n"
          "endmodule\n",
          f),
      "12 34 | 12 34 | 5a | 56xx 56 | 56 78\n00000012\n12 99 1299\n");
}

TEST(InPlaceAggregateLocals, MethodTaskAndBlockLocalsHoldTheirMembers) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class C;\n"
                 "    static function int sm();\n"
                 "      struct {int a; int b;} UL; UL.b = 9; return UL.b;\n"
                 "    endfunction\n"
                 "    function int im();\n"
                 "      struct {int a; int b;} UL; UL.a = 8; return UL.a;\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  task automatic tk(output int r);\n"
                 "    struct {int a; int b;} UL; UL.b = 2; r = UL.b;\n"
                 "  endtask\n"
                 "  C c; int r;\n"
                 "  initial begin\n"
                 "    c = new; tk(r);\n"
                 "    $display(\"%0d %0d %0d\", C::sm(), c.im(), r);\n"
                 "    begin : nb\n"
                 "      struct {int a; int b;} UL; UL.b = 12;\n"
                 "      $display(\"%0d\", UL.b);\n"
                 "    end\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "9 8 2\n12\n");
}

constexpr const char* kScopedStructDecls =
    "typedef struct {int k; int u [2];} su_t;\n"
    "package pk;\n"
    "  parameter su_t P = '{1, '{20, 21}};\n"
    "  su_t v = '{2, '{30, 31}};\n"
    "endpackage\n"
    "parameter su_t UP = '{3, '{40, 41}};\n"
    "module t;\n"
    "  class C;\n"
    "    parameter su_t P = '{4, '{50, 51}};\n"
    "    static su_t v = '{5, '{60, 61}};\n"
    "  endclass\n"
    "  class D #(parameter su_t P = '{6, '{70, 71}}); endclass\n"
    "  parameter su_t MP = '{7, '{80, 81}};\n";

TEST(ScopedArrayMemberElement, ReadInAConstantExpression) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::string(kScopedStructDecls) +
                     "  localparam int K1 = pk::P.u[0];\n"
                     "  localparam int K2 = C::P.u[1];\n"
                     "  localparam int K3 = MP.u[0];\n"
                     "  initial $display(\"%0d %0d %0d %0d\", K1, K2, K3, "
                     "$unit::UP.u[0]);\n"
                     "endmodule\n",
                 f),
      "20 51 80 40\n");
}

TEST(ScopedArrayMemberElement, ReadProcedurallyThroughAScopedName) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kScopedStructDecls) +
                           "  initial $display(\"%0d %0d %0d %0d %0d %0d\", "
                           "pk::P.u[0], pk::v.u[0], C::P.u[1], C::v.u[1], "
                           "D#()::P.u[1], pk::P.u[0][3:0]);\n"
                           "endmodule\n",
                       f),
            "20 30 51 61 71 4\n");
}

TEST(ScopedArrayMemberElement, WrittenThroughAScopedName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef struct {int k; int u [2];} su_t;\n"
                 "package pk; su_t v = '{2, '{30, 31}}; endpackage\n"
                 "module t;\n"
                 "  class C;\n"
                 "    static su_t v = '{5, '{60, 61}};\n"
                 "    static function int get(int i); return v.u[i]; "
                 "endfunction\n"
                 "    static function void put(int i, int x); v.u[i] = x; "
                 "endfunction\n"
                 "  endclass\n"
                 "  initial begin\n"
                 "    pk::v.u[0] = 9; C::v.u[1] = 8;\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d\", pk::v.u[0], "
                 "pk::v.u[1], pk::v.k, C::v.u[0], C::v.u[1], C::v.k);\n"
                 "    C::put(0, 7);\n"
                 "    $display(\"%0d %0d %0d\", C::get(0), C::get(1), "
                 "C::v.u[0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "9 31 2 60 8 5\n7 8 7\n");
}

TEST(RealArrayMemberElement, IsReadAsARealAndConvertsWhatIsWrittenToIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { real r [2]; shortreal s [2]; int n; } "
                 "f_t;\n"
                 "  class C; static f_t v; endclass\n"
                 "  f_t m; f_t ma [2]; int i;\n"
                 "  initial begin\n"
                 "    m.r[1] = 2.5; m.s[0] = 1.25; m.r[0] = 3; m.n = 4;\n"
                 "    i = m.r[1];\n"
                 "    $display(\"%0.2f %0.2f %0.2f %0d %0d\", m.r[1], m.s[0], "
                 "m.r[0], i, m.n);\n"
                 "    ma[1].r[0] = 0.75; ma[0].s[1] = 4.5;\n"
                 "    C::v.r[1] = 6.25; C::v.s[0] = 2.75;\n"
                 "    $display(\"%0.2f %0.2f %0.2f %0.2f\", ma[1].r[0], "
                 "ma[0].s[1], C::v.r[1], C::v.s[0]);\n"
                 "    m.n = m.s[0] * 4;\n"
                 "    $display(\"%0d %0.3f\", m.n, m.r[1] + m.s[0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2.50 1.25 3.00 3 4\n0.75 4.50 6.25 2.75\n5 3.750\n");
}

TEST(ArrayMemberOfStructureArray, ElementIsReadAndWrittenWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef struct {int a; int b [4]; int c [3:0]; int d [1:4];} "
          "s_t;\n"
          "  typedef struct {int x; s_t s; string names [2];} o_t;\n"
          "  s_t arr [3]; s_t v1 [2][2]; o_t oa [2]; int i, j, k;\n"
          "  initial begin\n"
          "    foreach (arr[n]) begin\n"
          "      arr[n].a = n;\n"
          "      foreach (arr[n].b[m]) arr[n].b[m] = 10 * n + m;\n"
          "      foreach (arr[n].c[m]) arr[n].c[m] = 100 * n + m;\n"
          "      foreach (arr[n].d[m]) arr[n].d[m] = 1000 * n + m;\n"
          "    end\n"
          "    i = 2; k = 3;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", arr[1].b[2], arr[i].b[k],\n"
          "             arr[2].c[3], arr[2].d[4], arr[1].d[1]);\n"
          "    v1[1][0].b[3] = 55; j = 0;\n"
          "    $display(\"%0d %0d\", v1[1][0].b[3], v1[i - 1][j].b[k]);\n"
          "    arr[1].b[2] = 99;\n"
          "    $display(\"%0d %0d %0d\", arr[1].b[2], arr[1].b[1], arr[1].a);\n"
          "    oa[1].s.b[2] = 7; oa[1].names[1] = \"hi\";\n"
          "    $display(\"%0d %s\", oa[1].s.b[2], oa[1].names[1]);\n"
          "    $display(\"%0d\", arr[1].b[9]);\n"
          "    arr[1].b[9] = 5;\n"
          "    $display(\"%0d %0d\", arr[1].b[3], arr[1].b[0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "12 23 203 2004 1001\n55 55\n99 11 1\n7 hi\n0\n13 10\n");
}

TEST(ArrayMemberOfStructureArray, ElementInAPackageFunctionAndClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef struct {int b [4];} q_t;\n"
                       "package pk2; q_t pa [2]; endpackage\n"
                       "module t;\n"
                       "  function automatic int fn();\n"
                       "    q_t la [2];\n"
                       "    la[1].b[2] = 5;\n"
                       "    return la[1].b[2];\n"
                       "  endfunction\n"
                       "  class K; q_t ca [2]; endclass\n"
                       "  K h;\n"
                       "  initial begin\n"
                       "    h = new; pk2::pa[1].b[2] = 4; h.ca[1].b[2] = 6;\n"
                       "    $display(\"%0d %0d %0d\", pk2::pa[1].b[2], fn(), "
                       "h.ca[1].b[2]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4 5 6\n");
}

TEST(InPlaceAggregateLocals, TypedefLocalOfAFunctionHoldsItsMembers) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct {int a; int b;} ab_t;\n"
                       "  function automatic int ft();\n"
                       "    ab_t UL; UL.b = 11; return UL.b;\n"
                       "  endfunction\n"
                       "  initial $display(\"%0d\", ft());\n"
                       "endmodule\n",
                       f),
            "11\n");
}

TEST(ScopedArrayMemberElement, ReadThroughAWildcardImport) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef struct {int k; int u [2];} su_t;\n"
                       "package pk; parameter su_t P = '{1, '{20, 21}}; "
                       "endpackage\n"
                       "module t;\n"
                       "  import pk::*;\n"
                       "  initial $display(\"%0d %0d\", P.u[0], P.u[1]);\n"
                       "endmodule\n",
                       f),
            "20 21\n");
}

TEST(StructureMemberKinds,
     ClassHandleMemberOfAnUnpackedStructureHoldsItsHandle) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C; int x = 7; endclass\n"
      "typedef struct { int i; C h; } st;\n"
      "typedef struct { C h; int i; } st0;\n"
      "module m;\n"
      "  st s;\n"
      "  st0 s0;\n"
      "  C o, l;\n"
      "  int r1, r2, r3;\n"
      "  initial begin\n"
      "    o = new;\n"
      "    s.h = o;\n"
      "    l = s.h;\n"
      "    if (l != null) r1 = l.x;\n"
      "    s0.h = o;\n"
      "    l = s0.h;\n"
      "    if (l != null) r2 = l.x;\n"
      "    s.h = new;\n"
      "    l = s.h;\n"
      "    if (l != null) r3 = l.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 7u}, {"r2", 7u}, {"r3", 7u}});
}

std::string RunCleanly(const std::string& src) {
  SimFixture f;
  std::string out = RunCapture(src, f);
  EXPECT_FALSE(f.has_errors) << src;
  return out;
}

TEST(StructureMemberKinds,
     ClassHandleMemberOfACompilationUnitStructureOfEachFormHoldsItsHandle) {
  EXPECT_EQ(RunCleanly("class C; int x = 7; endclass\n"
                       "typedef C c_t;\n"
                       "typedef struct { c_t h; int i; } cst;\n"
                       "struct { int i; C h; } cu_s;\n"
                       "module m;\n"
                       "  cst s;\n"
                       "  C l1, l2;\n"
                       "  initial begin\n"
                       "    s.h = new; cu_s.h = new;\n"
                       "    s.i = 4; cu_s.i = 5;\n"
                       "    l1 = s.h; l2 = cu_s.h;\n"
                       "    $display(\"%0d %0d %0d %0d\", "
                       "l1 == null ? -1 : l1.x, "
                       "l2 == null ? -1 : l2.x, s.i, cu_s.i);\n"
                       "  end\n"
                       "endmodule\n"),
            "7 7 4 5\n");
}

TEST(StructureMemberKinds,
     ClassHandleMemberOfAPackageOrClassStructureHoldsItsHandle) {
  EXPECT_EQ(RunCleanly("package p;\n"
                       "  class PC; int x = 8; endclass\n"
                       "  typedef PC pc_t;\n"
                       "  typedef struct { int i; PC h; pc_t k; } pst;\n"
                       "endpackage\n"
                       "class C; int x = 7; endclass\n"
                       "class D;\n"
                       "  class E; int x = 6; endclass\n"
                       "  typedef struct { int i; C h; E k; } dst;\n"
                       "endclass\n"
                       "module m;\n"
                       "  p::pst a;\n"
                       "  D::dst b;\n"
                       "  p::PC la, ka;\n"
                       "  C lb;\n"
                       "  D::E kb;\n"
                       "  initial begin\n"
                       "    a.h = new; a.k = new; b.h = new; b.k = new;\n"
                       "    la = a.h; ka = a.k; lb = b.h; kb = b.k;\n"
                       "    $display(\"%0d %0d %0d %0d\", "
                       "la == null ? -1 : la.x, ka == null ? -1 : ka.x, "
                       "lb == null ? -1 : lb.x, kb == null ? -1 : kb.x);\n"
                       "  end\n"
                       "endmodule\n"),
            "8 8 7 6\n");
}

TEST(StructureMemberKinds,
     ClassHandleMemberOfAStructureInEachDesignElementHoldsItsHandle) {
  SimFixture f;
  const std::vector<std::string> kLines = SortedOutput(
      "class C; int x = 7; endclass\n"
      "interface ifc;\n"
      "  typedef struct { int i; C h; } st;\n"
      "  st v; C l;\n"
      "  initial begin v.h = new; l = v.h; "
      "$display(\"i %0d\", l == null ? -1 : l.x); end\n"
      "endinterface\n"
      "program prg;\n"
      "  typedef struct { int i; C h; } st;\n"
      "  st v; C l;\n"
      "  initial begin v.h = new; l = v.h; "
      "$display(\"p %0d\", l == null ? -1 : l.x); end\n"
      "endprogram\n"
      "module m;\n"
      "  ifc u();\n"
      "  prg r();\n"
      "  if (1) begin : g\n"
      "    typedef struct { int i; C h; } st;\n"
      "    st v; C l;\n"
      "    initial begin v.h = new; l = v.h; "
      "$display(\"g %0d\", l == null ? -1 : l.x); end\n"
      "  end\n"
      "  function automatic int fh();\n"
      "    struct { int i; C h; } v; C l;\n"
      "    v.h = new; l = v.h; return l == null ? -1 : l.x;\n"
      "  endfunction\n"
      "  task automatic th(output int r);\n"
      "    struct { int i; C h; } v; C l;\n"
      "    v.h = new; l = v.h; r = l == null ? -1 : l.x;\n"
      "  endtask\n"
      "  initial begin\n"
      "    int r;\n"
      "    th(r);\n"
      "    $display(\"f %0d t %0d\", fh(), r);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(kLines, (std::vector<std::string>{"f 7 t 7", "g 7", "i 7", "p 7"}));
  EXPECT_FALSE(f.has_errors);
}

TEST(StructureMemberKinds, EventMemberOfAStructureInEachPlaceIsWaitedOn) {
  EXPECT_EQ(RunCleanly("package p;\n"
                       "  typedef struct { event e; int k; } pst;\n"
                       "  pst s;\n"
                       "  task fire(); -> s.e; endtask\n"
                       "endpackage\n"
                       "typedef event ev_t;\n"
                       "struct { ev_t e; int k; } cu_s;\n"
                       "interface ifc;\n"
                       "  struct { event e; int k; } s;\n"
                       "endinterface\n"
                       "class C;\n"
                       "  struct { event e; int k; } s;\n"
                       "  task fire(); -> s.e; endtask\n"
                       "  task await_it(output int t); @(s.e); t = $time; "
                       "endtask\n"
                       "endclass\n"
                       "module m;\n"
                       "  ifc u();\n"
                       "  if (1) begin : g\n"
                       "    struct { event e; int k; } s;\n"
                       "  end\n"
                       "  C c = new;\n"
                       "  int tp, tc, ti, tg, th, tm, tt;\n"
                       "  task automatic local_wait(output int t);\n"
                       "    struct { event e; int k; } l;\n"
                       "    fork\n"
                       "      begin @(l.e); t = $time; end\n"
                       "      begin #4 -> l.e; end\n"
                       "    join\n"
                       "  endtask\n"
                       "  initial begin @(p::s.e); tp = $time; end\n"
                       "  initial begin @(cu_s.e); tc = $time; end\n"
                       "  initial begin @(u.s.e); ti = $time; end\n"
                       "  initial begin @(g.s.e); tg = $time; end\n"
                       "  initial begin @(c.s.e); th = $time; end\n"
                       "  initial c.await_it(tm);\n"
                       "  initial local_wait(tt);\n"
                       "  initial begin\n"
                       "    #1 p::fire();\n"
                       "    #1 -> cu_s.e; -> u.s.e;\n"
                       "    #1 -> g.s.e; c.fire();\n"
                       "    #3 $display(\"%0d %0d %0d %0d %0d %0d %0d\", "
                       "tp, tc, ti, tg, th, tm, tt);\n"
                       "  end\n"
                       "endmodule\n"),
            "1 2 2 3 3 3 4\n");
}

TEST(StructureMemberKinds, EventMemberTakesEveryTriggerWaitAndAssignment) {
  EXPECT_EQ(RunCleanly("module m;\n"
                       "  typedef struct { event a; event b; int k; } S;\n"
                       "  S s, t, w;\n"
                       "  event ev;\n"
                       "  int nb, ord, either, merged;\n"
                       "  initial begin @(s.a); nb = $time; end\n"
                       "  initial begin wait_order(s.a, s.b) ord = $time; "
                       "else ord = -1; end\n"
                       "  initial begin @(t.a or t.b); either = $time; end\n"
                       "  initial begin @(ev); merged = $time; end\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d\", s.a == t.a, s.a != s.b, "
                       "s.a == null);\n"
                       "    w.a = ev;\n"
                       "    #1 ->> s.a;\n"
                       "    #1 -> s.b;\n"
                       "    #1 -> t.b;\n"
                       "    $display(\"%0d %0d\", t.b.triggered, "
                       "t.a.triggered);\n"
                       "    #1 -> w.a;\n"
                       "    #1 $display(\"%0d %0d %0d %0d %0d\", nb, ord, "
                       "either, merged, w.a == ev);\n"
                       "  end\n"
                       "endmodule\n"),
            "0 1 0\n1 0\n1 2 3 4 1\n");
}

TEST(StructureMemberKinds, EventMemberAssignedNullHoldsNoEvent) {
  EXPECT_EQ(RunCleanly("module m;\n"
                       "  typedef struct { event a; event b; } S;\n"
                       "  S n, sa[2];\n"
                       "  int old, olda;\n"
                       "  initial begin @(n.a); old = 1; end\n"
                       "  initial begin @(sa[1].a); olda = 1; end\n"
                       "  initial begin\n"
                       "    #1 n.a = null; sa[1].a = null;\n"
                       "    -> n.a; -> sa[1].a;\n"
                       "    #1 $display(\"%0d %0d %0d %0d %0d\", old, olda, "
                       "n.a == null, n.b == null, sa[1].a == null);\n"
                       "  end\n"
                       "endmodule\n"),
            "0 0 1 0 1\n");
}

TEST(StructureMemberKinds,
     VirtualInterfaceMemberOfEachFormIsReadWrittenCalledAndWaitedOn) {
  EXPECT_EQ(RunCleanly("interface I;\n"
                       "  int w = 6;\n"
                       "  function int get(); return w + 1; endfunction\n"
                       "  modport mp(input w);\n"
                       "endinterface\n"
                       "typedef virtual I vi_t;\n"
                       "module m;\n"
                       "  I ii();\n"
                       "  I jj();\n"
                       "  typedef struct { vi_t vi; int x; } S;\n"
                       "  S s;\n"
                       "  struct { virtual I vi; } t;\n"
                       "  struct { virtual I.mp vm; } u;\n"
                       "  int seen;\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d\", s.vi == null, "
                       "t.vi == null, u.vm == null);\n"
                       "    s.vi = ii; t.vi = jj; u.vm = ii;\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", s.vi.w, "
                       "t.vi.get(), u.vm.w, s.vi == ii, t.vi == ii);\n"
                       "    s.vi.w = 9;\n"
                       "    $display(\"%0d %0d\", ii.w, u.vm.w);\n"
                       "    fork\n"
                       "      begin @(t.vi.w); seen = $time; end\n"
                       "      #2 jj.w = 4;\n"
                       "    join\n"
                       "    $display(\"%0d %0d\", seen, t.vi.w);\n"
                       "  end\n"
                       "endmodule\n"),
            "1 1 1\n6 7 6 1 0\n9 9\n2 4\n");
}

TEST(StructureMemberKinds, VirtualInterfaceMemberOfAStructureInEachPlace) {
  EXPECT_EQ(RunCleanly("interface I; int w = 6; endinterface\n"
                       "struct { virtual I vi; int x; } cu_s;\n"
                       "class C; struct { virtual I vi; } s; endclass\n"
                       "module m;\n"
                       "  I ii();\n"
                       "  I jj();\n"
                       "  if (1) begin : g\n"
                       "    struct { virtual I vi; } s;\n"
                       "  end\n"
                       "  typedef struct { virtual I vi; int k; } S;\n"
                       "  S sa[2];\n"
                       "  C c = new;\n"
                       "  task automatic local_read(output int r);\n"
                       "    struct { virtual I vi; } l;\n"
                       "    l.vi = jj; r = l.vi.w;\n"
                       "  endtask\n"
                       "  int r;\n"
                       "  initial begin\n"
                       "    jj.w = 5;\n"
                       "    cu_s.vi = ii; g.s.vi = jj; sa[1].vi = ii; "
                       "c.s.vi = jj;\n"
                       "    local_read(r);\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", cu_s.vi.w, "
                       "g.s.vi.w, sa[1].vi.w, c.s.vi.w, r);\n"
                       "  end\n"
                       "endmodule\n"),
            "6 5 6 5 5\n");
}

constexpr std::string_view kSpecializedClasses =
    "class X #(type T = int); T v; endclass\n"
    "class Z #(int N = 1); bit [N-1:0] v; endclass\n"
    "package pk; class X #(type T = int); T v; endclass endpackage\n";

TEST(StructureMemberKinds,
     SpecializationMemberOfEachFormHoldsAnObjectOfItsSpecialization) {
  EXPECT_EQ(
      RunCleanly(std::string(kSpecializedClasses) +
                 "module m;\n"
                 "  logic [6:0] n;\n"
                 "  typedef struct { X #(logic [6:0]) a; } st;\n"
                 "  struct { X #(logic [6:0]) a; } s;\n"
                 "  st t;\n"
                 "  struct { struct { X #(logic [6:0]) a; } q; } u;\n"
                 "  st sa[2];\n"
                 "  struct { Z #(3) a; X #(.T(byte)) b; pk::X #(shortint) c;\n"
                 "           X #(type(n)) d; } f;\n"
                 "  X #(logic [6:0]) x = new;\n"
                 "  initial begin\n"
                 "    s.a = new; t.a = new; u.q.a = new; sa[1].a = new;\n"
                 "    f.a = new; f.b = new; f.c = new; f.d = new;\n"
                 "    $display(\"%0d %0d %0d %0d\", $bits(s.a.v), "
                 "$bits(t.a.v), $bits(u.q.a.v), $bits(sa[1].a.v));\n"
                 "    $display(\"%0d %0d %0d %0d\", $bits(f.a.v), "
                 "$bits(f.b.v), $bits(f.c.v), $bits(f.d.v));\n"
                 "    s.a = x; s.a.v = 300;\n"
                 "    $display(\"%0d %0d\", s.a.v, x.v);\n"
                 "  end\n"
                 "endmodule\n"),
      "7 7 7 7\n3 8 16 7\n44 44\n");
}

TEST(StructureMemberKinds, NestedClassMemberThroughASpecializationHoldsIt) {
  EXPECT_EQ(
      RunCleanly(
          "class O #(type T = int); class N; T a; endclass endclass\n"
          "class P; class N; shortint a; endclass endclass\n"
          "package pq;\n"
          "  class PO #(type T = int); class N; T a; endclass endclass\n"
          "  class PP; class N; byte a; endclass endclass\n"
          "endpackage\n"
          "module m;\n"
          "  typedef struct { O#(shortint)::N h; } st;\n"
          "  struct {\n"
          "    O#(shortint)::N h; P::N g; pq::PO#(byte)::N k; pq::PP::N j;\n"
          "  } s;\n"
          "  st t;\n"
          "  initial begin\n"
          "    s.h = new; s.g = new; s.k = new; s.j = new; t.h = new;\n"
          "    $display(\"%0d %0d %0d %0d %0d\", $bits(s.h.a), $bits(s.g.a),\n"
          "             $bits(s.k.a), $bits(s.j.a), $bits(t.h.a));\n"
          "  end\n"
          "endmodule\n"),
      "16 16 8 8 16\n");
}

TEST(StructureMemberKinds,
     SpecializedNestedClassMemberOfASpecializedOuterHoldsBoth) {
  EXPECT_EQ(
      RunCleanly("module m;\n"
                 "  class Outer #(int P = 1);\n"
                 "    class Inner #(int Q = 1);\n"
                 "      function int sum(); return P * 10 + Q; endfunction\n"
                 "    endclass\n"
                 "  endclass\n"
                 "  typedef struct { Outer#(2)::Inner#(3) h; } s_t;\n"
                 "  s_t s;\n"
                 "  struct { Outer#(4)::Inner#(5) h; } t;\n"
                 "  initial begin\n"
                 "    s.h = new; t.h = new;\n"
                 "    $display(\"%0d %0d\", s.h.sum(), t.h.sum());\n"
                 "  end\n"
                 "endmodule\n"),
      "23 45\n");
}

struct DesignPlace {
  std::string_view open;
  std::string_view close;
};

constexpr DesignPlace kDesignPlaces[] = {
    {"module m;\n", "endmodule\n"},
    {"module m; d u(); endmodule\ninterface d;\n", "endinterface\n"},
    {"module m; d u(); endmodule\nprogram d;\n", "endprogram\n"},
    {"module m;\n  if (1) begin : g\n", "  end\nendmodule\n"},
};

TEST(StructureMemberKinds,
     SpecializationMemberOfAStructureInEachDesignElementTakesItsActuals) {
  for (const DesignPlace& place : kDesignPlaces) {
    const std::string kSource =
        std::string(kSpecializedClasses) + std::string(place.open) +
        "  typedef struct { X #(logic [6:0]) a; } st;\n"
        "  struct { X #(logic [6:0]) a; } s;\n"
        "  st t;\n"
        "  initial begin\n"
        "    s.a = new; t.a = new;\n"
        "    $display(\"%0d %0d\", $bits(s.a.v), $bits(t.a.v));\n"
        "  end\n" +
        std::string(place.close);
    SCOPED_TRACE(kSource);
    EXPECT_EQ(RunCleanly(kSource), "7 7\n");
  }
}

TEST(StructureMemberKinds,
     SpecializationMemberOfAPackageClassUnitOrSubroutineStructure) {
  EXPECT_EQ(RunCleanly(std::string(kSpecializedClasses) +
                       "package p;\n"
                       "  class PX #(type T = int); T v; endclass\n"
                       "  typedef struct { PX #(logic [6:0]) a; } pst;\n"
                       "  pst ps;\n"
                       "endpackage\n"
                       "typedef struct { X #(logic [6:0]) a; } ust;\n"
                       "ust us;\n"
                       "class D;\n"
                       "  struct { X #(logic [6:0]) a; } s;\n"
                       "  function int width(); s.a = new; "
                       "return $bits(s.a.v); endfunction\n"
                       "endclass\n"
                       "module m;\n"
                       "  D d = new;\n"
                       "  function automatic int fw();\n"
                       "    struct { X #(logic [6:0]) a; } l;\n"
                       "    l.a = new; return $bits(l.a.v);\n"
                       "  endfunction\n"
                       "  task automatic tw(output int r);\n"
                       "    ust l;\n"
                       "    l.a = new; r = $bits(l.a.v);\n"
                       "  endtask\n"
                       "  int r;\n"
                       "  initial begin\n"
                       "    p::ps.a = new; us.a = new; tw(r);\n"
                       "    $display(\"%0d %0d %0d %0d %0d\", "
                       "$bits(p::ps.a.v), $bits(us.a.v), d.width(), fw(), "
                       "r);\n"
                       "  end\n"
                       "endmodule\n"),
            "7 7 7 7 7\n");
}

constexpr std::string_view kHeldStructures =
    "typedef struct { int a; real r; shortreal q; } us;\n"
    "typedef struct packed { bit [5:0] a; } s6;\n"
    "typedef struct { us in; } nest;\n"
    "class P; us v; s6 p; nest n; static s6 s; static us w; static nest sn;"
    " endclass\n"
    "class X #(type T = int); T v; static T s; endclass\n";

TEST(ClassHeldStructureMember, ARealMemberOfAPropertyReadsAsItsType) {
  EXPECT_EQ(
      RunCleanly(std::string(kHeldStructures) +
                 "module m;\n"
                 "  P h = new;\n"
                 "  real g;\n"
                 "  task show(input real x); $write(\"%0.2f \", x); endtask\n"
                 "  initial begin\n"
                 "    h.v.r = 1.5; h.v.q = 2.5; h.v.a = 5; h.p.a = 8;\n"
                 "    h.n.in.r = 4.5; h.n.in.q = 0.5; h.n.in.a = -3;\n"
                 "    g = h.v.r;\n"
                 "    show(h.v.r);\n"
                 "    $display(\"%0.2f %0.2f %0.2f %0d %0d %0.2f %0.2f %0d\", "
                 "g, h.v.r * 2, h.v.q, h.v.a, h.p.a, h.n.in.r, h.n.in.q, "
                 "h.n.in.a);\n"
                 "  end\n"
                 "endmodule\n"),
      "1.50 1.50 3.00 2.50 5 8 4.50 0.50 -3\n");
}

TEST(ClassHeldStructureMember, AMemberOfAStaticStructurePropertyIsWritten) {
  EXPECT_EQ(RunCleanly(std::string(kHeldStructures) +
                       "module m;\n"
                       "  P h = new;\n"
                       "  initial begin\n"
                       "    P::s = 9; P::s.a = 7;\n"
                       "    P::w.a = 4; P::w.r = 2.5; P::w.q = 1.5;\n"
                       "    P::sn.in.r = 3.5;\n"
                       "    $display(\"%0d %0d %0d %0.2f %0.2f %0.2f %0.2f\", "
                       "P::s, P::s.a, P::w.a, P::w.r, P::w.q, P::sn.in.r, "
                       "h.w.r);\n"
                       "    h.w.a = 6;\n"
                       "    $display(\"%0d\", P::w.a);\n"
                       "  end\n"
                       "endmodule\n"),
            "7 7 4 2.50 1.50 3.50 2.50\n6\n");
}

TEST(ClassHeldStructureMember,
     AMemberOfASpecializationsPropertyTakesItsActual) {
  EXPECT_EQ(RunCleanly(std::string(kHeldStructures) +
                       "module m;\n"
                       "  X #(us) k = new;\n"
                       "  initial begin\n"
                       "    X#(s6)::s.a = 5;\n"
                       "    k.v.r = 1.5; k.v.a = 3;\n"
                       "    X#(us)::s.r = 2.5;\n"
                       "    $display(\"%0d %0.2f %0d %0.2f\", X#(s6)::s.a, "
                       "k.v.r, k.v.a, X#(us)::s.r);\n"
                       "  end\n"
                       "endmodule\n"),
            "5 1.50 3 2.50\n");
}

TEST(ClassHeldStructureMember, AMemberIsReachedFromInsideAMethod) {
  EXPECT_EQ(RunCleanly(
                std::string(kHeldStructures) +
                "class Q;\n"
                "  us v; static us w;\n"
                "  function void set();\n"
                "    v.r = 1.5; this.v.q = 2.5; v.a = 4;\n"
                "    w.r = 3.5; Q::w.q = 0.5; this.w.a = 6;\n"
                "  endfunction\n"
                "  function void show();\n"
                "    $display(\"%0.2f %0.2f %0.2f %0d %0.2f %0.2f %0.2f %0d\", "
                "v.r, this.v.r, this.v.q, v.a, w.r, Q::w.r, this.w.q, w.a);\n"
                "  endfunction\n"
                "endclass\n"
                "module m;\n"
                "  Q c = new;\n"
                "  initial begin c.set(); c.show(); end\n"
                "endmodule\n"),
            "1.50 1.50 2.50 4 3.50 3.50 0.50 6\n");
}

TEST(ClassHeldStructureMember,
     AMemberOfAPackagesAModulesOrAGenerateBlocksClassIsReached) {
  EXPECT_EQ(RunCleanly(std::string(kHeldStructures) +
                       "package pk;\n"
                       "  typedef struct { int a; real r; } pus;\n"
                       "  class C; pus v; static pus w; endclass\n"
                       "endpackage\n"
                       "module m;\n"
                       "  class M; us v; static us w; endclass\n"
                       "  pk::C pc = new;\n"
                       "  M mc = new;\n"
                       "  if (1) begin : g\n"
                       "    class G; us v; static us w; endclass\n"
                       "    G gc = new;\n"
                       "    initial begin\n"
                       "      #1 gc.v.r = 1.25; G::w.r = 2.25;\n"
                       "      $display(\"%0.2f %0.2f\", gc.v.r, G::w.r);\n"
                       "    end\n"
                       "  end\n"
                       "  initial begin\n"
                       "    pc.v.r = 1.5; pk::C::w.r = 2.5; mc.v.r = 3.5; "
                       "M::w.r = 4.5;\n"
                       "    $display(\"%0.2f %0.2f %0.2f %0.2f\", pc.v.r, "
                       "pk::C::w.r, mc.v.r, M::w.r);\n"
                       "  end\n"
                       "endmodule\n"),
            "1.50 2.50 3.50 4.50\n1.25 2.25\n");
}

TEST(StructureMemberKinds, EventMemberComparedWithAnEventOnEitherSide) {
  EXPECT_EQ(
      RunCleanly("module m;\n"
                 "  typedef struct { event a; int k; } S;\n"
                 "  S s, w;\n"
                 "  event ev;\n"
                 "  initial begin\n"
                 "    w.a = ev;\n"
                 "    $display(\"%0d %0d %0d %0d\", ev == w.a, ev != w.a, "
                 "ev == s.a, s.a == ev);\n"
                 "  end\n"
                 "endmodule\n"),
      "1 0 0 0\n");
}

TEST(StructureMemberKinds,
     ClassHandleMemberOfAStructureNestedTwiceInPlaceHoldsItsHandle) {
  EXPECT_EQ(
      RunCleanly("class C; int x = 7; endclass\n"
                 "module m;\n"
                 "  struct { struct { struct { int i; C h; } in; int j; } "
                 "mid; } u;\n"
                 "  C l;\n"
                 "  initial begin\n"
                 "    u.mid.in.h = new; u.mid.in.i = 3; u.mid.j = 4;\n"
                 "    l = u.mid.in.h;\n"
                 "    $display(\"%0d %0d %0d\", l == null ? -1 : l.x, "
                 "u.mid.in.i, u.mid.j);\n"
                 "  end\n"
                 "endmodule\n"),
      "7 3 4\n");
}

TEST(ClassHeldStructureMember,
     AnObjectHeldByAClassHandleMemberOfAStaticStructureIsWritten) {
  EXPECT_EQ(RunCleanly("class C; int x = 1; endclass\n"
                       "class P; static struct { int i; C h; } sw; endclass\n"
                       "module m;\n"
                       "  C l;\n"
                       "  initial begin\n"
                       "    P::sw.h = new;\n"
                       "    P::sw.h.x = 5; P::sw.i = 2;\n"
                       "    l = P::sw.h;\n"
                       "    $display(\"%0d %0d\", l.x, P::sw.i);\n"
                       "  end\n"
                       "endmodule\n"),
            "5 2\n");
}

TEST(ClassHeldStructureMember, ARealtimeTypedefMemberReadsAsAReal) {
  EXPECT_EQ(RunCleanly("typedef realtime rt_t;\n"
                       "class P; struct { rt_t t; int a; } v; endclass\n"
                       "module m;\n"
                       "  struct { rt_t t; int a; } s;\n"
                       "  P h = new;\n"
                       "  initial begin\n"
                       "    s.t = 2.5; h.v.t = 1.25;\n"
                       "    $display(\"%0.2f %0.2f %0.2f\", s.t, s.t * 2, "
                       "h.v.t);\n"
                       "  end\n"
                       "endmodule\n"),
            "2.50 5.00 1.25\n");
}

TEST(StructureMemberKinds,
     AMemberTypedByABlockLocalArrayTypedefOrAPackageTypeKeepsItsShape) {
  EXPECT_EQ(RunCleanly("package pk; typedef logic [3:0] nib_t; endpackage\n"
                       "module m;\n"
                       "  initial begin\n"
                       "    typedef int pair_t [2];\n"
                       "    typedef struct { pair_t p; pk::nib_t n; int k; } "
                       "s_t;\n"
                       "    s_t s;\n"
                       "    s.p[0] = 5; s.p[1] = 7; s.n = 4'hA; s.k = 3;\n"
                       "    $display(\"%0d %0d %0d %h %0d %0d\", s.p[0], "
                       "s.p[1], $size(s.p),\n"
                       "             s.n, $bits(s.n), s.k);\n"
                       "  end\n"
                       "endmodule\n"),
            "5 7 2 a 4 3\n");
}

constexpr const char* kArrayTypedefMembers[] = {
    "  import p::*;\n"
    "  typedef struct {iq_t a; ia_t f; lq_t l;} s_t;\n",
    "  import p::iq_t, p::ia_t;\n"
    "  typedef struct {iq_t a; ia_t f; lq_t l;} s_t;\n",
    "  typedef struct {p::iq_t a; p::ia_t f; lq_t l;} s_t;\n"};

TEST(StructureMemberKinds,
     AMemberTypedByAnImportedOrLocalArrayTypedefIsThatArray) {
  for (const char* members : kArrayTypedefMembers) {
    EXPECT_EQ(RunCleanly(std::string("package p;\n"
                                     "  typedef int iq_t[$];\n"
                                     "  typedef int ia_t[3];\n"
                                     "endpackage\n"
                                     "module m;\n"
                                     "  typedef int lq_t[$];\n") +
                         members +
                         "  s_t s;\n"
                         "  initial begin\n"
                         "    s.a.push_back(3); s.a.push_back(1);\n"
                         "    s.l.push_back(8); s.l.push_back(6);\n"
                         "    s.l.push_back(9);\n"
                         "    s.f = '{4, 2, 9};\n"
                         "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", "
                         "s.a.min()[0], s.a.size(), s.l.max()[0],\n"
                         "             s.l.min()[0], s.l.size(), s.f[2], "
                         "$size(s.f));\n"
                         "  end\n"
                         "endmodule\n"),
              "1 2 9 6 3 9 3\n")
        << members;
  }
}

}  // namespace
