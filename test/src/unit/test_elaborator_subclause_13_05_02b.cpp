#include <gtest/gtest.h>

#include <cstddef>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>
#include <utility>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

using LineAndReport = std::pair<const char*, const char*>;

void ExpectEachReported(const std::string& src,
                        std::initializer_list<LineAndReport> cases,
                        const char* subclause) {
  ElabFixture f;
  ElaborateSrc(src, f);
  for (const auto& [kText, kReport] : cases) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kReport,
                              LineHolding(src, kText), subclause))
        << kText;
  }
}

void ExpectAccepted(const std::string& src) {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr const char* kNotEquivalent = "whose data type is not equivalent";

constexpr const char* kNonEquivalentCalls =
    "    s(b);\n"
    "    s(l);\n"
    "    s(ig);\n";
constexpr const char* kEquivalentCalls =
    "    s(bs);\n"
    "    s(mi);\n";

std::string EquivalenceSrc(const std::string& callee, const char* calls) {
  return "module m;\n"
         "  typedef int myint;\n"
         "  byte b;\n"
         "  logic [31:0] l;\n"
         "  integer ig;\n"
         "  bit signed [31:0] bs;\n"
         "  myint mi;\n" +
         callee + "  initial begin\n" + calls +
         "  end\n"
         "endmodule\n";
}

TEST(PassByRefValidation, AFunctionRefActualOfEachNonEquivalentTypeIsReported) {
  ExpectEachReported(
      EquivalenceSrc("  function automatic void s(ref int x); endfunction\n",
                     kNonEquivalentCalls),
      {{"s(b);", kNotEquivalent},
       {"s(l);", kNotEquivalent},
       {"s(ig);", kNotEquivalent}},
      "13.5.2");
}

TEST(PassByRefValidation, AnEquivalentActualOfARefFormalIsAccepted) {
  for (const char* callee :
       {"  function automatic void s(ref int x); endfunction\n",
        "  task automatic s(ref int x); endtask\n"}) {
    ExpectAccepted(EquivalenceSrc(callee, kEquivalentCalls));
  }
}

TEST(PassByRefValidation,
     DISABLED_ATaskRefActualOfEachNonEquivalentTypeIsReported) {
  ExpectEachReported(EquivalenceSrc("  task automatic s(ref int x); endtask\n",
                                    kNonEquivalentCalls),
                     {{"s(b);", kNotEquivalent},
                      {"s(l);", kNotEquivalent},
                      {"s(ig);", kNotEquivalent}},
                     "13.5.2");
}

TEST(PassByRefValidation,
     DISABLED_AnElementActualOfANonEquivalentTypeIsReported) {
  ExpectEachReported(
      "module m;\n"
      "  typedef bit [3:0] nib;\n"
      "  typedef bit [7:0] octet;\n"
      "  nib q [$];\n"
      "  byte ba [4];\n"
      "  byte aa [int];\n"
      "  function automatic void fo(ref octet e); endfunction\n"
      "  task automatic ti(ref int x); endtask\n"
      "  initial begin\n"
      "    fo(q[0]);\n"
      "    ti(ba[1]);\n"
      "    ti(aa[2]);\n"
      "  end\n"
      "endmodule\n",
      {{"fo(q[0]);", kNotEquivalent},
       {"ti(ba[1]);", kNotEquivalent},
       {"ti(aa[2]);", kNotEquivalent}},
      "13.5.2");
}

TEST(PassByRefValidation, AnElementActualOfAnEquivalentTypeIsAccepted) {
  ExpectAccepted(
      "module m;\n"
      "  typedef bit [7:0] octet;\n"
      "  octet q [$];\n"
      "  int ia [4];\n"
      "  int aa [int];\n"
      "  function automatic void fo(ref bit [7:0] e); endfunction\n"
      "  task automatic ti(ref int x); endtask\n"
      "  initial begin\n"
      "    fo(q[0]);\n"
      "    ti(ia[1]);\n"
      "    ti(aa[2]);\n"
      "  end\n"
      "endmodule\n");
}

constexpr const char* kNoVariableCalls =
    "    s(x + y);\n"
    "    s(5);\n"
    "    s(g());\n";
constexpr const char* kVariableCalls =
    "    s(x);\n"
    "    s(c.p);\n"
    "    s(us.a);\n"
    "    s(ia[1]);\n";
constexpr const char* kPackedMemberCalls =
    "    s(ps.a);\n"
    "    s(pu.b);\n";

std::string ActualKindSrc(const std::string& callee, const char* calls) {
  return "class C;\n"
         "  int p;\n"
         "endclass\n"
         "module m;\n"
         "  typedef struct { int a; } us_t;\n"
         "  typedef struct packed { int a; } ps_t;\n"
         "  typedef union packed { int a; bit [31:0] b; } pu_t;\n"
         "  int x, y;\n"
         "  int ia [4];\n"
         "  us_t us;\n"
         "  ps_t ps;\n"
         "  pu_t pu;\n"
         "  C c = new();\n"
         "  function int g(); return 1; endfunction\n" +
         callee + "  initial begin\n" + calls +
         "  end\n"
         "endmodule\n";
}

TEST(PassByRefValidation, AnExpressionLiteralOrCallResultRefActualIsReported) {
  for (const char* callee :
       {"  function automatic void s(ref int r); endfunction\n",
        "  task automatic s(ref int r); endtask\n"}) {
    ExpectEachReported(ActualKindSrc(callee, kNoVariableCalls),
                       {{"s(x + y);",
                         "ref argument 'r' of 's' requires a "
                         "variable"},
                        {"s(5);",
                         "ref argument 'r' of 's' requires a "
                         "variable"},
                        {"s(g());",
                         "ref argument 'r' of 's' requires a "
                         "variable"}},
                       "13.5.2");
  }
}

TEST(PassByRefValidation,
     AVariablePropertyUnpackedMemberOrElementRefActualIsAccepted) {
  for (const char* callee :
       {"  function automatic void s(ref int r); endfunction\n",
        "  task automatic s(ref int r); endtask\n"}) {
    ExpectAccepted(ActualKindSrc(callee, kVariableCalls));
  }
}

TEST(PassByRefValidation,
     DISABLED_APackedStructOrUnionMemberRefActualIsReported) {
  ExpectEachReported(
      ActualKindSrc("  task automatic s(ref int r); endtask\n",
                    kPackedMemberCalls),
      {{"s(ps.a);", "cannot be passed by reference to argument 'r' of 's'"},
       {"s(pu.b);", "cannot be passed by reference to argument 'r' of 's'"}},
      "13.5.2");
}

TEST(PassByRefValidation, ARefFormalOfAStaticSubroutineIsReportedInEachScope) {
  ExpectEachReported(
      "module m;\n"
      "  task t1(ref int v1); endtask\n"
      "  function void f1(ref int r1); endfunction\n"
      "  function void f2(const ref int r2); endfunction\n"
      "  task static t2(ref int v2); endtask\n"
      "endmodule\n"
      "interface i;\n"
      "  task ti(ref int vi); endtask\n"
      "  function void fi(ref int ri); endfunction\n"
      "endinterface\n"
      "program p;\n"
      "  task tp(ref int vp); endtask\n"
      "  function void fp(ref int rp); endfunction\n"
      "endprogram\n"
      "module automatic ma;\n"
      "  task static ts(ref int vs); endtask\n"
      "endmodule\n"
      "module top;\n"
      "  i ii();\n"
      "  m um();\n"
      "  p up();\n"
      "  ma uma();\n"
      "endmodule\n",
      {{"t1(", "ref argument 'v1' not allowed in static subroutine 't1'"},
       {"f1(", "ref argument 'r1' not allowed in static subroutine 'f1'"},
       {"f2(", "ref argument 'r2' not allowed in static subroutine 'f2'"},
       {"t2(", "ref argument 'v2' not allowed in static subroutine 't2'"},
       {"ti(", "ref argument 'vi' not allowed in static subroutine 'ti'"},
       {"fi(", "ref argument 'ri' not allowed in static subroutine 'fi'"},
       {"tp(", "ref argument 'vp' not allowed in static subroutine 'tp'"},
       {"fp(", "ref argument 'rp' not allowed in static subroutine 'fp'"},
       {"ts(", "ref argument 'vs' not allowed in static subroutine 'ts'"}},
      "13.5.2");
}

TEST(PassByRefValidation,
     DISABLED_ARefFormalOfAStaticPackageSubroutineIsReported) {
  ExpectEachReported(
      "package pk;\n"
      "  task tk(ref int vk); endtask\n"
      "  function void fk(ref int rk); endfunction\n"
      "endpackage\n"
      "module top;\n"
      "  import pk::*;\n"
      "endmodule\n",
      {{"tk(", "ref argument 'vk' not allowed in static subroutine 'tk'"},
       {"fk(", "ref argument 'rk' not allowed in static subroutine 'fk'"}},
      "13.5.2");
}

TEST(PassByRefValidation, DISABLED_ARefStaticFormalOfAStaticTaskIsReported) {
  ExpectEachReported(
      "module m;\n"
      "  task t(ref static int a, b); endtask\n"
      "endmodule\n",
      {{"t(", "ref argument 'a' not allowed in static subroutine 't'"},
       {"t(", "ref argument 'b' not allowed in static subroutine 't'"}},
      "13.5.2");
}

TEST(PassByRefValidation,
     ARefFormalOfASubroutineAutomaticByItsScopeIsAccepted) {
  ExpectAccepted(
      "module automatic ma;\n"
      "  task t(ref int v); endtask\n"
      "  function void f(ref int r); endfunction\n"
      "endmodule\n"
      "package automatic pa;\n"
      "  task t(ref int v); endtask\n"
      "  function void f(ref int r); endfunction\n"
      "endpackage\n"
      "interface automatic ia;\n"
      "  task t(ref int v); endtask\n"
      "  function void f(ref int r); endfunction\n"
      "endinterface\n"
      "program automatic pga;\n"
      "  task t(ref int v); endtask\n"
      "  function void f(ref int r); endfunction\n"
      "endprogram\n"
      "module top;\n"
      "  ia ii();\n"
      "  ma uma();\n"
      "  pga upga();\n"
      "  import pa::*;\n"
      "endmodule\n");
}

constexpr const char* kTaskNba =
    "automatic task variable in nonblocking assignment";
constexpr const char* kTaskPca =
    "automatic task variable in procedural continuous assignment";
constexpr const char* kTaskEvent =
    "automatic task variable in intra-assignment event control of nonblocking "
    "assignment";
constexpr const char* kTaskTrace =
    "automatic task variable traced by system task";

std::string BarredContextTaskSrc(const std::string& qualifier) {
  return "module m;\n"
         "  logic [7:0] w;\n"
         "  task automatic t(" +
         qualifier +
         " logic [7:0] r);\n"
         "    r <= 1;\n"
         "    r[0] <= 1;\n"
         "    r[3:2] <= 2'b1;\n"
         "    assign r = 0;\n"
         "    force r = 1;\n"
         "    assign w = r;\n"
         "    force w = r;\n"
         "    w <= @(r) 3;\n"
         "    w <= repeat (2) @(r) 4;\n"
         "    w <= @(w iff r) 5;\n"
         "    $monitor(r);\n"
         "    $monitorb(r);\n"
         "    $monitorh(r);\n"
         "    $monitoro(r);\n"
         "    $dumpvars(0, r);\n"
         "    deassign r;\n"
         "    release r;\n"
         "  endtask\n"
         "endmodule\n";
}

TEST(PassByRefValidation, ARefFormalOfATaskIsReportedWhereAutomaticsAreBarred) {
  ExpectEachReported(BarredContextTaskSrc("ref"),
                     {{"r <= 1;", kTaskNba},
                      {"r[0] <= 1;", kTaskNba},
                      {"r[3:2] <= 2'b1;", kTaskNba},
                      {"assign r = 0;", kTaskPca},
                      {"force r = 1;", kTaskPca},
                      {"assign w = r;", kTaskPca},
                      {"force w = r;", kTaskPca},
                      {"w <= @(r) 3;", kTaskEvent},
                      {"w <= repeat (2) @(r) 4;", kTaskEvent},
                      {"w <= @(w iff r) 5;", kTaskEvent},
                      {"$monitor(r);", kTaskTrace},
                      {"$monitorb(r);", kTaskTrace},
                      {"$monitorh(r);", kTaskTrace},
                      {"$monitoro(r);", kTaskTrace},
                      {"$dumpvars(0, r);", kTaskTrace}},
                     "13.3.2");
}

TEST(PassByRefValidation, ADeassignOrReleaseOfARefFormalIsAccepted) {
  ExpectAccepted(
      "module m;\n"
      "  task automatic t(ref logic [7:0] r);\n"
      "    deassign r;\n"
      "    release r;\n"
      "  endtask\n"
      "endmodule\n");
}

TEST(PassByRefValidation,
     ARefFormalOfAClassTaskIsReportedWhereAutomaticsAreBarred) {
  const std::string kSrc =
      "class K;\n"
      "  logic [7:0] w;\n"
      "  task tm(ref logic [7:0] r);\n"
      "    assign r = 0;\n"
      "    w <= @(r) 3;\n"
      "  endtask\n"
      "endclass\n"
      "module top;\n"
      "  K k = new();\n"
      "endmodule\n";
  ExpectEachReported(
      kSrc, {{"assign r = 0;", kTaskPca}, {"w <= @(r) 3;", kTaskEvent}},
      "13.3.2");
}

TEST(PassByRefValidation,
     DISABLED_ARefFormalOfAFunctionIsReportedWhereAutomaticsAreBarred) {
  ExpectEachReported(
      "class K;\n"
      "  function void me(ref logic [7:0] r);\n"
      "    $monitor(r);\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  logic [7:0] w;\n"
      "  K k = new();\n"
      "  function automatic void f(ref logic [7:0] r);\n"
      "    assign r = 0;\n"
      "    force r = 1;\n"
      "    assign w = r;\n"
      "    $monitor(r);\n"
      "    $dumpvars(0, r);\n"
      "  endfunction\n"
      "endmodule\n",
      {{"    $monitor(r);\n  endfunction", "traced by system task"},
       {"assign r = 0;", "in procedural continuous assignment"},
       {"force r = 1;", "in procedural continuous assignment"},
       {"assign w = r;", "in procedural continuous assignment"},
       {"    $monitor(r);\n    $dumpvars", "traced by system task"},
       {"$dumpvars(0, r);", "traced by system task"}},
      "13.5.2");
}

TEST(PassByRefValidation,
     DISABLED_ARefStaticFormalIsAcceptedWhereAutomaticsAreBarred) {
  ExpectAccepted(BarredContextTaskSrc("ref static"));
  ExpectAccepted(
      "module m;\n"
      "  logic [7:0] w;\n"
      "  function automatic void f(ref static logic [7:0] r);\n"
      "    r <= 1;\n"
      "    assign r = 0;\n"
      "    $monitor(r);\n"
      "  endfunction\n"
      "  task automatic tc(const ref static logic [7:0] r);\n"
      "    w <= @(r) 3;\n"
      "    $monitor(r);\n"
      "  endtask\n"
      "endmodule\n");
}

constexpr const char* kStaticActuals =
    "  task automatic tl;\n"
    "    static int sl;\n"
    "    s(sl);\n"
    "  endtask\n"
    "  initial begin\n"
    "    s(C::sp);\n"
    "    s(c.sp);\n"
    "    s(fa[1]);\n"
    "    s(ss.a);\n"
    "    s(mv);\n"
    "    s(pk::pv);\n"
    "  end\n";
constexpr const char* kRefStaticFormalActual =
    "  task automatic trs(ref static int r); s(r); endtask\n";
constexpr const char* kDynamicActuals =
    "  initial begin\n"
    "    s(da[0]);\n"
    "    s(q[0]);\n"
    "    s(aa[1]);\n"
    "    s(c.p);\n"
    "    s(sda[0].a);\n"
    "  end\n";
constexpr const char* kAutomaticActuals =
    "  task automatic tr(ref int r); s(r); endtask\n"
    "  task automatic tl;\n"
    "    int al;\n"
    "    s(al);\n"
    "  endtask\n";

std::string RefStaticActualSrc(const std::string& callee, const char* uses) {
  return "class C;\n"
         "  int p;\n"
         "  static int sp;\n"
         "endclass\n"
         "package pk;\n"
         "  int pv;\n"
         "endpackage\n"
         "module m;\n"
         "  typedef struct { int a; } s_t;\n"
         "  int da [];\n"
         "  int q [$];\n"
         "  int aa [int];\n"
         "  int fa [4];\n"
         "  s_t sda [];\n"
         "  s_t ss;\n"
         "  int mv;\n"
         "  C c = new();\n" +
         callee + uses + "endmodule\n";
}

constexpr const char* kFunctionRefStatic =
    "  function automatic void s(ref static int x); endfunction\n";
constexpr const char* kTaskRefStatic =
    "  task automatic s(ref static int x); endtask\n";
constexpr const char* kNoStaticLifetime = "which has no static lifetime";

TEST(PassByRefValidation, ARefStaticFormalAcceptsAnActualOfStaticLifetime) {
  for (const char* callee : {kFunctionRefStatic, kTaskRefStatic}) {
    ExpectAccepted(RefStaticActualSrc(callee, kStaticActuals));
  }
}

TEST(PassByRefValidation,
     DISABLED_ARefStaticFormalAcceptsAnotherRefStaticFormal) {
  for (const char* callee : {kFunctionRefStatic, kTaskRefStatic}) {
    ExpectAccepted(RefStaticActualSrc(callee, kRefStaticFormalActual));
  }
}

TEST(PassByRefValidation,
     DISABLED_ARefStaticFormalRefusesADynamicElementOrInstanceProperty) {
  for (const char* callee : {kFunctionRefStatic, kTaskRefStatic}) {
    ExpectEachReported(RefStaticActualSrc(callee, kDynamicActuals),
                       {{"s(da[0]);", kNoStaticLifetime},
                        {"s(q[0]);", kNoStaticLifetime},
                        {"s(aa[1]);", kNoStaticLifetime},
                        {"s(c.p);", kNoStaticLifetime},
                        {"s(sda[0].a);", kNoStaticLifetime}},
                       "13.5.2");
  }
}

TEST(PassByRefValidation,
     DISABLED_ATaskRefStaticFormalRefusesAnAutomaticActual) {
  ExpectEachReported(RefStaticActualSrc(kTaskRefStatic, kAutomaticActuals),
                     {{"s(al);", kNoStaticLifetime},
                      {"task automatic tr(", kNoStaticLifetime}},
                     "13.5.2");
}

TEST(PassByRefValidation,
     DISABLED_ARefStaticFormalRefusesAnInstancePropertyInsideAMethod) {
  ExpectEachReported(
      "class C;\n"
      "  int p;\n"
      "  function automatic void s(ref static int x);\n"
      "  endfunction\n"
      "  function void me();\n"
      "    s(p);\n"
      "    s(this.p);\n"
      "  endfunction\n"
      "endclass\n"
      "module top;\n"
      "  C c = new();\n"
      "endmodule\n",
      {{"s(p);", kNoStaticLifetime}, {"s(this.p);", kNoStaticLifetime}},
      "13.5.2");
}

std::string ConstRefBody(const char* body) {
  return std::string(
             "module m;\n"
             "  typedef struct { int a; } s_t;\n"
             "  function automatic void f(const ref int arr [2],\n"
             "                            const ref s_t s);\n"
             "    int y, z;\n") +
         body +
         "  endfunction\n"
         "endmodule\n";
}

TEST(PassByRefValidation, AWriteToAPartOfAConstRefFormalIsReported) {
  ExpectEachReported(
      ConstRefBody("    arr[0] = 1;\n"
                   "    s.a = 2;\n"),
      {{"arr[0] = 1;",
        "cannot write to const ref argument 'arr' in subroutine 'f'"},
       {"s.a = 2;",
        "cannot write to const ref argument 's' in subroutine 'f'"}},
      "13.5.2");
}

TEST(PassByRefValidation, AReadOfAPartOfAConstRefFormalIsAccepted) {
  ExpectAccepted(
      ConstRefBody("    y = arr[0];\n"
                   "    {y, z} = {arr[1], s.a};\n"));
}

TEST(PassByRefValidation, AConstRefWriteIsReportedInEveryStatementHoldingIt) {
  ExpectEachReported(
      "module m;\n"
      "  logic [7:0] a, b;\n"
      "  task automatic t(const ref logic [7:0] data);\n"
      "    begin\n"
      "      data = 1;\n"
      "    end\n"
      "    assign data = 2;\n"
      "    force data = 3;\n"
      "    randcase\n"
      "      1: data = 4;\n"
      "    endcase\n"
      "    {a, b} = 16'h1234;\n"
      "  endtask\n"
      "endmodule\n",
      {{"      data = 1",
        "cannot write to const ref argument 'data' in subroutine 't'"},
       {"assign data = 2",
        "cannot write to const ref argument 'data' in subroutine 't'"},
       {"force data = 3",
        "cannot write to const ref argument 'data' in subroutine 't'"},
       {"1: data = 4",
        "cannot write to const ref argument 'data' in subroutine 't'"}},
      "13.5.2");
}

constexpr const char* kRangeActuals[] = {
    "a[0:1]",   "a[1+:2]", "a[2-:2]", "d[0:1]",   "q[0:1]",   "o.a[0:1]",
    "s.a[2:3]", "v[3:0]",  "v[1+:4]", "o.v[3:0]", "s.v[7:4]", "b[0][3:0]",
};
constexpr const char* kSingleActuals[] = {
    "a[1]", "d[0]", "q[0]", "g[1][2]", "o.a[3]", "s.a[0]", "i",
};

size_t CountReports(const ElabFixture& f, std::string_view message) {
  return f.diag.Diagnostics().Count([message](const Diagnostic& diag) {
    return diag.message.contains(message);
  });
}

std::string RangeSrc(const char* callee, const std::string& calls) {
  return std::format(
      "class C; int a [4]; logic [7:0] v; endclass\n"
      "module m;\n"
      "  typedef struct {{ int a [4]; logic [7:0] v; }} S;\n"
      "  int a [4], d [], q [$], g [2][3], i;\n"
      "  logic [7:0] v, b [2];\n"
      "  C o = new;\n"
      "  S s;\n"
      "{}"
      "  initial begin\n"
      "{}"
      "  end\n"
      "endmodule\n",
      callee, calls);
}

TEST(PassByRefValidation, ASliceOrPartSelectIsReportedOnceWhateverItIsOf) {
  for (const char* callee :
       {"  function automatic void s2(ref int x, input int k = 0);\n"
        "  endfunction\n",
        "  task automatic s2(const ref int x, input int k = 0); endtask\n"}) {
    for (const char* actual : kRangeActuals) {
      for (const std::string& call :
           {std::format("s2({});", actual), std::format("s2({}, 1);", actual),
            std::format("s2(.k(1), .x({}));", actual)}) {
        const std::string kSrc =
            RangeSrc(callee, std::format("    {}\n", call));
        ElabFixture f;
        ElaborateSrc(kSrc, f);
        EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                                  "a slice or part-select cannot be passed by "
                                  "reference to argument 'x' of 's2'",
                                  LineHolding(kSrc, call), "13.5.2"))
            << kSrc;
        EXPECT_EQ(CountReports(f, "by reference"), 1u) << kSrc;
      }
    }
  }
}

TEST(PassByRefValidation, AnElementOrRowBesideASliceIsAccepted) {
  for (const char* callee :
       {"  function automatic void s2(ref int x, input int k = 0);\n"
        "  endfunction\n"
        "  function automatic void row(ref int x [3]); endfunction\n"
        "  function automatic void any(ref int x = i, input int k = 0);\n"
        "  endfunction\n",
        "  task automatic s2(ref int x, input int k = 0); endtask\n"
        "  task automatic row(ref int x [3]); endtask\n"
        "  task automatic any(ref int x = i, input int k = 0); endtask\n"}) {
    std::string calls = "    row(g[1]); any(); any(.k(1)); any(, 1);\n";
    for (const char* actual : kSingleActuals) {
      calls += std::format("    s2({0}); s2(.k(1), .x({0}));\n", actual);
    }
    ExpectAccepted(RangeSrc(callee, calls));
  }
}

}  // namespace
