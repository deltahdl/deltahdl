#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct MemberArrayWrite {
  std::string how;
  std::string declared;
  std::string assigned;
  std::string member = "s.v";
  std::string before = {};
};

void ExpectMemberStringsWhole(const MemberArrayWrite& write) {
  SCOPED_TRACE(write.how);
  SimFixture f;
  EXPECT_EQ(
      RunCapture(write.before +
                     "module t;\n"
                     "  typedef string pair_t [2];\n"
                     "  typedef struct { int n; string v [2]; } s_t;\n"
                     "  typedef struct { string m [2][2]; } u_t;\n"
                     "  s_t s, b;\n"
                     "  u_t u;\n"
                     "  string from [2] = '{\"a\", \"longer than eight\"};\n"
                     "  string one [1] = '{\"longer than eight\"};\n"
                     "  string m [2][2], wide [4], q [$], d [];\n" +
                     write.declared + "  initial begin\n" + write.assigned +
                     "    #1 $display(\"[%s] [%s]\", " + write.member +
                     "[0], " + write.member +
                     "[1]);\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "[a] [longer than eight]\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AMemberTakesEachStringOfAnotherArray) {
  const std::string kQueue = "    q = {from[0], from[1]};\n";
  ExpectMemberStringsWhole(
      {.how = "an array", .declared = "", .assigned = "    s.v = from;\n"});
  ExpectMemberStringsWhole({.how = "a queue",
                            .declared = "",
                            .assigned = kQueue + "    s.v = q;\n"});
  ExpectMemberStringsWhole(
      {.how = "the queue an array method gives",
       .declared = "",
       .assigned = kQueue + "    s.v = q.find with (item != \"\");\n"});
  ExpectMemberStringsWhole({.how = "a dynamic array",
                            .declared = "",
                            .assigned = "    d = from; s.v = d;\n"});
  ExpectMemberStringsWhole({.how = "a row",
                            .declared = "",
                            .assigned = "    m[1] = from; s.v = m[1];\n"});
  ExpectMemberStringsWhole(
      {.how = "a slice",
       .declared = "",
       .assigned = "    wide[1:2] = from; s.v = wide[1:2];\n"});
  ExpectMemberStringsWhole({.how = "another structure's member",
                            .declared = "",
                            .assigned =
                                "    b.v[0] = \"a\"; b.v[1] = from[1];\n"
                                "    s.v = b.v;\n"});
  ExpectMemberStringsWhole({.how = "a row of another structure's member",
                            .declared = "",
                            .assigned =
                                "    u.m[1][0] = \"a\"; u.m[1][1] = from[1];\n"
                                "    s.v = u.m[1];\n"});
}

TEST(ArrayAssignmentSimulation, AMemberTakesEachStringAFunctionReturns) {
  ExpectMemberStringsWhole({.how = "an array",
                            .declared = "  function automatic pair_t f();\n"
                                        "    return from;\n"
                                        "  endfunction\n",
                            .assigned = "    s.v = f();\n"});
  ExpectMemberStringsWhole({.how = "a member of a structure",
                            .declared =
                                "  function automatic s_t g();\n"
                                "    s_t r;\n"
                                "    r.v[0] = \"a\"; r.v[1] = from[1];\n"
                                "    return r;\n"
                                "  endfunction\n",
                            .assigned = "    s.v = g().v;\n"});
  ExpectMemberStringsWhole({.how = "a row of an array",
                            .declared =
                                "  typedef string rows_t [2][2];\n"
                                "  function automatic rows_t f2();\n"
                                "    rows_t r;\n"
                                "    r[1][0] = \"a\"; r[1][1] = from[1];\n"
                                "    return r;\n"
                                "  endfunction\n",
                            .assigned = "    s.v = f2()[1];\n"});
  const std::string kRows =
      "  function automatic u_t h();\n"
      "    u_t r;\n"
      "    r.m[1][0] = \"a\"; r.m[1][1] = from[1];\n"
      "    return r;\n"
      "  endfunction\n";
  ExpectMemberStringsWhole({.how = "a member of two dimensions",
                            .declared = kRows,
                            .assigned = "    u.m = h().m;\n",
                            .member = "u.m[1]"});
  ExpectMemberStringsWhole(
      {.how = "a member of two dimensions, into a plain array",
       .declared = kRows,
       .assigned = "    m = h().m;\n",
       .member = "m[1]"});
}

TEST(ArrayAssignmentSimulation, AMemberTakesTheArrayAConditionChooses) {
  const std::string kCondition = "  logic c = 1;\n";
  ExpectMemberStringsWhole({.how = "true",
                            .declared = kCondition,
                            .assigned = "    s.v = c ? from : b.v;\n"});
  ExpectMemberStringsWhole({.how = "false",
                            .declared = kCondition,
                            .assigned = "    s.v = !c ? b.v : from;\n"});
}

TEST(ArrayAssignmentSimulation, AMemberTakesEachItemOfAPattern) {
  ExpectMemberStringsWhole(
      {.how = "by position",
       .declared = "",
       .assigned = "    s.v = '{\"a\", \"longer than eight\"};\n"});
  ExpectMemberStringsWhole(
      {.how = "by index",
       .declared = "",
       .assigned = "    s.v = '{1: from[1], 0: \"a\"};\n"});
  ExpectMemberStringsWhole(
      {.how = "by default",
       .declared = "",
       .assigned = "    s.v = '{0: \"a\", default: from[1]};\n"});
  ExpectMemberStringsWhole(
      {.how = "by type",
       .declared = "",
       .assigned = "    s.v = '{0: \"a\", string: from[1]};\n"});
  ExpectMemberStringsWhole(
      {.how = "by replication",
       .declared = "",
       .assigned = "    u.m = '{2{'{\"a\", \"longer than eight\"}}};\n",
       .member = "u.m[1]"});
  ExpectMemberStringsWhole(
      {.how = "of a named type",
       .declared = "",
       .assigned = "    s.v = pair_t'{\"a\", from[1]};\n"});
}

TEST(ArrayAssignmentSimulation, AMemberTakesEachItemOfAConcatenation) {
  ExpectMemberStringsWhole({.how = "of elements",
                            .declared = "",
                            .assigned = "    s.v = {\"a\", from[1]};\n"});
  ExpectMemberStringsWhole({.how = "of an element and an array",
                            .declared = "",
                            .assigned = "    s.v = {\"a\", one};\n"});
  ExpectMemberStringsWhole(
      {.how = "to a row",
       .declared = "",
       .assigned = "    u.m[1] = {\"a\", \"longer than eight\"};\n",
       .member = "u.m[1]"});
}

TEST(ArrayAssignmentSimulation, ANonblockingAssignmentFillsAMember) {
  ExpectMemberStringsWhole(
      {.how = "an array", .declared = "", .assigned = "    s.v <= from;\n"});
  ExpectMemberStringsWhole({.how = "a pattern",
                            .declared = "",
                            .assigned = "    s.v <= '{\"a\", from[1]};\n"});
  ExpectMemberStringsWhole({.how = "a concatenation",
                            .declared = "",
                            .assigned = "    s.v <= {\"a\", one};\n"});
  ExpectMemberStringsWhole({.how = "a function's array",
                            .declared = "  function automatic pair_t f();\n"
                                        "    return from;\n"
                                        "  endfunction\n",
                            .assigned = "    s.v <= f();\n"});
  ExpectMemberStringsWhole({.how = "to a row",
                            .declared = "",
                            .assigned = "    u.m[1] <= from;\n",
                            .member = "u.m[1]"});
  ExpectMemberStringsWhole({.how = "to an element of an array",
                            .declared = "  s_t sa [2];\n",
                            .assigned = "    sa[1].v <= from;\n",
                            .member = "sa[1].v"});
}

TEST(ArrayAssignmentSimulation, AMemberIsFilledWhereverItsStructureIs) {
  ExpectMemberStringsWhole({.how = "a row",
                            .declared = "",
                            .assigned = "    u.m[1] = from;\n",
                            .member = "u.m[1]"});
  ExpectMemberStringsWhole({.how = "within another structure",
                            .declared = "  struct { int k; s_t in; } o;\n",
                            .assigned = "    o.in.v = from;\n",
                            .member = "o.in.v"});
  ExpectMemberStringsWhole({.how = "an element of an array",
                            .declared = "  s_t sa [2];\n",
                            .assigned = "    sa[1].v = from;\n",
                            .member = "sa[1].v"});
  ExpectMemberStringsWhole(
      {.how = "an element of a queue",
       .declared = "  s_t sq [$];\n",
       .assigned = "    sq.push_back(s); sq[0].v = from;\n",
       .member = "sq[0].v"});
  ExpectMemberStringsWhole({.how = "an entry of an associative array",
                            .declared = "  s_t aa [string];\n",
                            .assigned = "    aa[\"k\"].v = from;\n",
                            .member = "aa[\"k\"].v"});
  ExpectMemberStringsWhole({.how = "a local variable of a function",
                            .declared = "  function automatic s_t made();\n"
                                        "    s_t r;\n"
                                        "    r.v = from;\n"
                                        "    return r;\n"
                                        "  endfunction\n",
                            .assigned = "    s = made();\n"});
  ExpectMemberStringsWhole({.how = "a package",
                            .declared = "",
                            .assigned = "    p::ps.v = from;\n",
                            .member = "p::ps.v",
                            .before = "package p;\n"
                                      "  struct { int n; string v [2]; } ps;\n"
                                      "endpackage\n"});
  const std::string kInner =
      "module w;\n"
      "  struct { int n; string v [2]; } ws;\n"
      "endmodule\n";
  ExpectMemberStringsWhole({.how = "another instance",
                            .declared = "  w w1();\n",
                            .assigned = "    w1.ws.v = from;\n",
                            .member = "w1.ws.v",
                            .before = kInner});
  ExpectMemberStringsWhole(
      {.how = "read out of another instance",
       .declared = "  w w1();\n",
       .assigned = "    w1.ws.v[0] = \"a\"; w1.ws.v[1] = from[1];\n"
                   "    s.v = w1.ws.v;\n",
       .before = kInner});
}

TEST(ArrayAssignmentSimulation, AMemberOfAClassPropertyIsFilled) {
  const std::string kClass =
      "  class C;\n"
      "    s_t own;\n"
      "    static s_t st;\n"
      "    function void fill(); own.v = from; endfunction\n"
      "    function void fill_this(); this.own.v = from; endfunction\n"
      "    static function void fill_static(); st.v = from; endfunction\n"
      "  endclass\n"
      "  C h = new;\n";
  ExpectMemberStringsWhole({.how = "through a handle",
                            .declared = kClass,
                            .assigned = "    h.own.v = from;\n",
                            .member = "h.own.v"});
  ExpectMemberStringsWhole({.how = "through a handle, nonblocking",
                            .declared = kClass,
                            .assigned = "    h.own.v <= from;\n",
                            .member = "h.own.v"});
  ExpectMemberStringsWhole({.how = "in a method",
                            .declared = kClass,
                            .assigned = "    h.fill();\n",
                            .member = "h.own.v"});
  ExpectMemberStringsWhole({.how = "in a method, through this",
                            .declared = kClass,
                            .assigned = "    h.fill_this();\n",
                            .member = "h.own.v"});
  ExpectMemberStringsWhole({.how = "static, through its class",
                            .declared = kClass,
                            .assigned = "    C::st.v = from;\n",
                            .member = "C::st.v"});
  ExpectMemberStringsWhole({.how = "static, in a method",
                            .declared = kClass,
                            .assigned = "    C::fill_static();\n",
                            .member = "C::st.v"});
}

TEST(ArrayAssignmentSimulation, AMemberFollowsTheArrayAssignedContinuously) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int n; string v [2]; } s_t;\n"
                       "  s_t s;\n"
                       "  string from [2] = '{\"a\", \"longer than eight\"};\n"
                       "  assign s.v = from;\n"
                       "  initial begin\n"
                       "    #1 $display(\"[%s] [%s]\", s.v[0], s.v[1]);\n"
                       "    from[0] = \"now longer than eight\";\n"
                       "    #1 $display(\"[%s] [%s]\", s.v[0], s.v[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "[a] [longer than eight]\n"
            "[now longer than eight] [longer than eight]\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, EachElementOfAMemberConvertsRealAndInteger) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int n; real r [2]; int a [2]; } "
                       "s_t;\n"
                       "  s_t s, aa [string];\n"
                       "  real ra [2] = '{1.5, -2.25};\n"
                       "  int n = 3;\n"
                       "  initial begin\n"
                       "    s.r = ra;\n"
                       "    $display(\"%.2f %.2f\", s.r[0], s.r[1]);\n"
                       "    s.r = '{n, 1.5};\n"
                       "    $display(\"%.2f %.2f\", s.r[0], s.r[1]);\n"
                       "    s.r = {2.25, n};\n"
                       "    $display(\"%.2f %.2f\", s.r[0], s.r[1]);\n"
                       "    s.a = '{1.6, -2.5};\n"
                       "    $display(\"%0d %0d\", s.a[0], s.a[1]);\n"
                       "    s.a = {n, 4.5};\n"
                       "    $display(\"%0d %0d\", s.a[0], s.a[1]);\n"
                       "    aa[\"k\"].n = 1.6; aa[\"k\"].r = ra;\n"
                       "    $display(\"%0d %.2f %.2f\", aa[\"k\"].n, "
                       "aa[\"k\"].r[0], aa[\"k\"].r[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1.50 -2.25\n"
            "3.00 1.50\n"
            "2.25 3.00\n"
            "2 -3\n"
            "3 5\n"
            "2 1.50 -2.25\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AMemberOfBytesTakesNumbersAndAStringLiteral) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { int n; byte b [3]; } s_t;\n"
                 "  s_t s;\n"
                 "  initial begin\n"
                 "    s.b = '{1, 2, 3};\n"
                 "    $display(\"%0d %0d %0d\", s.b[0], s.b[1], s.b[2]);\n"
                 "    s.b = \"ab\";\n"
                 "    $display(\"%0d %0d %0d\", s.b[0], s.b[1], s.b[2]);\n"
                 "    s.b = \"cdef\";\n"
                 "    $display(\"%0d %0d %0d\", s.b[0], s.b[1], s.b[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 2 3\n"
      "97 98 0\n"
      "99 100 101\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AMemberOfStructuresTakesEachStructure) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { string t; int k; } e_t;\n"
                 "  typedef struct { int n; e_t e [2]; } o_t;\n"
                 "  o_t o;\n"
                 "  e_t ea [2];\n"
                 "  initial begin\n"
                 "    o.e = '{'{\"a\", 1}, '{\"longer than eight\", 2}};\n"
                 "    $display(\"%s %0d %s %0d\", o.e[0].t, o.e[0].k, "
                 "o.e[1].t, o.e[1].k);\n"
                 "    ea[0] = '{\"another long one\", 3};\n"
                 "    ea[1] = '{\"b\", 4};\n"
                 "    o.e = ea;\n"
                 "    $display(\"%s %0d %s %0d\", o.e[0].t, o.e[0].k, "
                 "o.e[1].t, o.e[1].k);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "a 1 longer than eight 2\n"
      "another long one 3 b 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AnUnknownConditionMergesEachElementOfAMember) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef struct { string v [2]; logic [3:0] l [2]; } s_t;\n"
                 "  s_t s;\n"
                 "  string x [2] = '{\"longer than eight\", \"b\"};\n"
                 "  string y [2] = '{\"longer than eight\", \"c\"};\n"
                 "  logic [3:0] p [2] = '{4'h5, 4'h6}, r [2] = '{4'h5, "
                 "4'h7};\n"
                 "  logic c;\n"
                 "  initial begin\n"
                 "    s.v = '{\"q\", \"q\"};\n"
                 "    s.v = c ? x : y; s.l = c ? p : r;\n"
                 "    $display(\"[%s] [%s] %b %b\", s.v[0], s.v[1], s.l[0], "
                 "s.l[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "[longer than eight] [] 0101 xxxx\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AConcatenationOfAnotherSizeLeavesAMember) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int n; string v [2]; } s_t;\n"
                       "  s_t s;\n"
                       "  string from [2] = '{\"a\", \"longer than eight\"};\n"
                       "  initial begin\n"
                       "    s.v = from;\n"
                       "    s.v = {from, \"c\"};\n"
                       "    $display(\"[%s] [%s]\", s.v[0], s.v[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "[a] [longer than eight]\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unpacked array concatenation size mismatch: expected 2 elements, got 3",
      7, "10.10"));
}

TEST(ArrayAssignmentSimulation, ANullFillsEachElementOfAMemberOfEvents) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef struct { int n; event e [2]; } s_t;\n"
                       "  s_t s;\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d\", s.e[0] == null, "
                       "s.e[1] == null);\n"
                       "    s.e = {null, null};\n"
                       "    $display(\"%0d %0d\", s.e[0] == null, "
                       "s.e[1] == null);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0\n"
            "1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, ADeclaredUnsizedArrayTakesAnotherArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk;\n"
                 "  typedef int iq_t [$];\n"
                 "  int pa [2] = '{4, 5};\n"
                 "  int pd [] = pa;\n"
                 "  int pq [$] = pa;\n"
                 "  iq_t pt = iq_t'{6, 7};\n"
                 "endpackage\n"
                 "module t;\n"
                 "  typedef int iq_t [$];\n"
                 "  int a [2] = '{4, 5};\n"
                 "  int d [] = a;\n"
                 "  int q [$] = a;\n"
                 "  int e [] = d;\n"
                 "  int r [$] = d;\n"
                 "  int g [] = q;\n"
                 "  int src [5] = '{1, 2, 3, 4, 5};\n"
                 "  int sl [] = src[1:3];\n"
                 "  iq_t k = iq_t'{1, 2};\n"
                 "  initial begin\n"
                 "    d[1] = 50;\n"
                 "    $display(\"%0d %0d\", pk::pd.size(), pk::pd[1]);\n"
                 "    $display(\"%0d %0d\", pk::pq.size(), pk::pq[1]);\n"
                 "    $display(\"%0d %0d\", pk::pt.size(), pk::pt[1]);\n"
                 "    $display(\"%0d %0d %0d\", d.size(), d[0], a[1]);\n"
                 "    $display(\"%0d %0d\", q.size(), q[1]);\n"
                 "    $display(\"%0d %0d\", e.size(), e[1]);\n"
                 "    $display(\"%0d %0d\", r.size(), r[1]);\n"
                 "    $display(\"%0d %0d\", g.size(), g[1]);\n"
                 "    $display(\"%0d %0d %0d\", sl.size(), sl[0], sl[2]);\n"
                 "    $display(\"%0d %0d\", k.size(), k[1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 5\n2 5\n2 7\n2 4 5\n2 5\n2 5\n2 5\n2 5\n3 2 4\n2 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation,
     AnUnsizedArrayOfAnyScopeTakesTheArrayItIsDeclaredFrom) {
  SimFixture f;
  EXPECT_EQ(RunCapture("int ua [2] = '{4, 5};\n"
                       "int ud [] = ua;\n"
                       "int uq [$] = ua;\n"
                       "interface bus;\n"
                       "  int ia [2] = '{6, 7};\n"
                       "  int id [] = ia;\n"
                       "endinterface\n"
                       "program prg;\n"
                       "  int ra [2] = '{8, 9};\n"
                       "  int rq [$] = ra;\n"
                       "  initial $display(\"%0d %0d\", rq.size(), rq[1]);\n"
                       "endprogram\n"
                       "module t;\n"
                       "  int a [2] = '{4, 5};\n"
                       "  bus b();\n"
                       "  prg p();\n"
                       "  function static int in_function();\n"
                       "    static int sd [] = a;\n"
                       "    return sd.size() * 10 + sd[1];\n"
                       "  endfunction\n"
                       "  task static in_task(output int got);\n"
                       "    static int sq [$] = a;\n"
                       "    got = sq.size() * 10 + sq[1];\n"
                       "  endtask\n"
                       "  int got;\n"
                       "  initial begin\n"
                       "    in_task(got);\n"
                       "    $display(\"%0d %0d\", ud.size(), ud[1]);\n"
                       "    $display(\"%0d %0d\", uq.size(), uq[1]);\n"
                       "    $display(\"%0d %0d\", b.id.size(), b.id[1]);\n"
                       "    $display(\"%0d %0d\", in_function(), got);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 5\n2 5\n2 7\n25 25\n2 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AClassPropertyTakesTheArrayItIsDeclaredFrom) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int m [3] = '{1, 2, 3};\n"
                       "  class C;\n"
                       "    int ka [2] = '{4, 5};\n"
                       "    int kd [] = ka;\n"
                       "    int kq [$] = ka;\n"
                       "    int km [] = m;\n"
                       "    static int sa [2] = '{6, 7};\n"
                       "    static int sd [] = sa;\n"
                       "    static int sq [$] = sa;\n"
                       "  endclass\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    c.ka[1] = 50;\n"
                       "    $display(\"%0d %0d\", c.kd.size(), c.kd[1]);\n"
                       "    $display(\"%0d %0d\", c.kq.size(), c.kq[1]);\n"
                       "    $display(\"%0d %0d\", c.km.size(), c.km[2]);\n"
                       "    $display(\"%0d %0d\", C::sd.size(), C::sd[1]);\n"
                       "    $display(\"%0d %0d\", C::sq.size(), C::sq[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 5\n2 5\n3 3\n2 7\n2 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AnUnsizedParameterTakesAnArrayParameter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  parameter int PA [2] = '{6, 7};\n"
                       "  parameter int PD [] = PA;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  parameter int A [2] = '{4, 5};\n"
                       "  parameter int D [] = A;\n"
                       "  parameter int Q [$] = A;\n"
                       "  parameter int E = D[1];\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d\", D.size(), D[1]);\n"
                       "    $display(\"%0d %0d\", Q.size(), Q[1]);\n"
                       "    $display(\"%0d\", E);\n"
                       "    $display(\"%0d %0d\", pk::PD.size(), pk::PD[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 5\n2 5\n5\n2 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AClassesUnsizedParameterTakesAnArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class B;\n"
                       "    parameter int A [2] = '{4, 5};\n"
                       "    parameter int D [] = A;\n"
                       "    parameter int Q [$] = A;\n"
                       "    parameter int F = Q[1];\n"
                       "    parameter int G = D[1];\n"
                       "    static function void show();\n"
                       "      $display(\"%0d %0d\", D.size(), D[1]);\n"
                       "      $display(\"%0d %0d\", Q.size(), Q[1]);\n"
                       "      $display(\"%0d %0d\", F, G);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  class P #(parameter int A [2] = '{6, 7},\n"
                       "            parameter int D [] = A,\n"
                       "            parameter int Q [$] = A);\n"
                       "    static function void show();\n"
                       "      $display(\"%0d %0d\", D.size(), D[1]);\n"
                       "      $display(\"%0d %0d\", Q.size(), Q[1]);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  initial begin\n"
                       "    B::show();\n"
                       "    P#()::show();\n"
                       "    $display(\"%0d %0d\", P#()::D[1], P#()::Q[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 5\n2 5\n5 5\n2 7\n2 7\n7 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, AnUnknownConditionComparesEveryBitOfAnElement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  struct { logic [99:0] w [2]; logic [3:0] l [3]; } s;\n"
                 "  logic [99:0] a [2] = '{100'h1, {4'h9, 96'h0}};\n"
                 "  logic [99:0] b [2] = '{100'h2, {4'h9, 96'h0}};\n"
                 "  logic [3:0] p [3] = '{4'b0001, 4'b0000, 4'b0110};\n"
                 "  logic [3:0] r [3] = '{4'b000x, 4'b000x, 4'b0110};\n"
                 "  logic c;\n"
                 "  initial begin\n"
                 "    s.w = c ? a : b; s.l = c ? p : r;\n"
                 "    $display(\"%h %h\", s.w[0], s.w[1]);\n"
                 "    $display(\"%b %b %b\", s.l[0], s.l[1], s.l[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "xxxxxxxxxxxxxxxxxxxxxxxxx 9000000000000000000000000\n"
      "xxxx xxxx 0110\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation, QueuesOfTwoSizesMergedLeaveAMember) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct { int v [2]; } s;\n"
                       "  int two [$] = {1, 2}, three [$] = {1, 2, 3};\n"
                       "  logic c;\n"
                       "  initial begin\n"
                       "    s.v = two;\n"
                       "    s.v = c ? three : two;\n"
                       "    $display(\"%0d %0d\", s.v[0], s.v[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 2\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "array size mismatch in assignment to fixed-size array", 7, "7.6"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ArrayAssignmentSimulation,
     AnUnsizedParameterOfAnyScopeTakesAnArrayParameter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("parameter int UA [2] = '{4, 5};\n"
                       "parameter int UD [] = UA;\n"
                       "parameter int UQ [$] = UA;\n"
                       "interface bus;\n"
                       "  parameter int IA [2] = '{6, 7};\n"
                       "  parameter int ID [] = IA;\n"
                       "  parameter int IQ [$] = IA;\n"
                       "  initial\n"
                       "    #1 $display(\"%0d %0d %0d %0d\", ID.size(), ID[1], "
                       "IQ.size(), IQ[1]);\n"
                       "endinterface\n"
                       "program prg;\n"
                       "  parameter int RA [2] = '{8, 9};\n"
                       "  parameter int RD [] = RA;\n"
                       "  parameter int RQ [$] = RA;\n"
                       "  initial\n"
                       "    #2 $display(\"%0d %0d %0d %0d\", RD.size(), RD[1], "
                       "RQ.size(), RQ[1]);\n"
                       "endprogram\n"
                       "module t;\n"
                       "  parameter int A [2] = '{2, 3};\n"
                       "  bus b();\n"
                       "  prg p();\n"
                       "  function static int in_function();\n"
                       "    localparam int LD [] = A;\n"
                       "    localparam int LQ [$] = A;\n"
                       "    return LD.size() * 1000 + LD[1] * 100 + LQ.size() "
                       "* 10 + LQ[1];\n"
                       "  endfunction\n"
                       "  task static in_task();\n"
                       "    localparam int TD [] = A;\n"
                       "    localparam int TQ [$] = A;\n"
                       "    $display(\"%0d %0d %0d %0d\", TD.size(), TD[1], "
                       "TQ.size(), TQ[1]);\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    $display(\"%0d %0d %0d %0d\", UD.size(), UD[1], "
                       "UQ.size(), UQ[1]);\n"
                       "    $display(\"%0d\", in_function());\n"
                       "    in_task();\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 5 2 5\n"
            "2323\n"
            "2 3 2 3\n"
            "2 7 2 7\n"
            "2 9 2 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayAssignmentSimulation,
     AClassesUnsizedParameterIsReadThroughAHandleAndItsScope) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class B;\n"
                 "  parameter int A [2] = '{4, 5};\n"
                 "  parameter int D [] = A;\n"
                 "  parameter int Q [$] = A;\n"
                 "endclass\n"
                 "class P #(parameter int A [2] = '{6, 7},\n"
                 "          parameter int D [] = A,\n"
                 "          parameter int Q [$] = A);\n"
                 "  static function int own();\n"
                 "    return P::D[1] * 100 + P::Q[1] * 10 + P::Q.size();\n"
                 "  endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  B b = new;\n"
                 "  P #() p = new;\n"
                 "  initial begin\n"
                 "    $display(\"%0d %0d %0d %0d\", B::D.size(), B::D[1], "
                 "B::Q.size(),\n"
                 "             B::Q[1]);\n"
                 "    $display(\"%0d %0d %0d %0d\", b.D.size(), b.D[1], "
                 "b.Q.size(), b.Q[1]);\n"
                 "    $display(\"%0d %0d %0d %0d\", p.D.size(), p.D[1], "
                 "p.Q.size(), p.Q[1]);\n"
                 "    $display(\"%0d\", P#()::own());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 5 2 5\n"
      "2 5 2 5\n"
      "2 7 2 7\n"
      "772\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
