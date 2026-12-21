#include <gtest/gtest.h>

#include <string>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "simulator/dyn_struct_member.h"

using namespace delta;

namespace {

std::string RunClean(const std::string& src) {
  SimFixture f;
  std::string out = RunCapture(src, f);
  EXPECT_FALSE(f.has_errors) << src;
  return out;
}

TEST(AssocStructMember, IsWrittenAndReadByKeyWithEachIndexType) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  typedef byte idx_t;\n"
                     "  struct {int ai [int]; int as [string]; int aw [*];\n"
                     "          int at [idx_t]; int x;} s;\n"
                     "  initial begin\n"
                     "    s.ai[3] = 30; s.ai[-1] = 10;\n"
                     "    s.as[\"k\"] = 4; s.as[\"m\"] = 5;\n"
                     "    s.aw[7] = 70;\n"
                     "    s.at[2] = 20; s.at[9] = 90; s.at[4] = 40;\n"
                     "    $display(\"%0d %0d %0d %0d %0d %0d\", s.ai[3], "
                     "s.ai[-1], s.as[\"k\"], s.as[\"m\"], s.aw[7], s.at[9]);\n"
                     "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", "
                     "s.ai.num(), s.ai.size(), s.as.num(), s.as.size(), "
                     "s.aw.num(), s.aw.size(), s.at.num(), s.at.size());\n"
                     "  end\n"
                     "endmodule\n"),
            "30 10 4 5 70 90\n2 2 2 2 1 1 3 3\n");
}

TEST(AssocStructMember, AnswersEachMethodOfAnAssociativeArray) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  struct {int a [int]; int x;} s;\n"
                     "  int k;\n"
                     "  initial begin\n"
                     "    s.a[5] = 50; s.a[2] = 20; s.a[9] = 90;\n"
                     "    $write(\"%0d %0d \", s.a.exists(2), s.a.exists(3));\n"
                     "    void'(s.a.first(k)); $write(\"%0d \", k);\n"
                     "    void'(s.a.last(k)); $write(\"%0d \", k);\n"
                     "    k = 5; void'(s.a.next(k)); $write(\"%0d \", k);\n"
                     "    k = 5; void'(s.a.prev(k)); $write(\"%0d \", k);\n"
                     "    s.a.delete(5);\n"
                     "    $write(\"%0d %0d \", s.a.num(), s.a.exists(5));\n"
                     "    s.a.delete();\n"
                     "    $display(\"%0d\", s.a.num());\n"
                     "  end\n"
                     "endmodule\n"),
            "1 0 2 9 9 2 2 0 0\n");
}

TEST(AssocStructMember, ForeachVisitsEachKeyInOrder) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  struct {int a [string]; int x;} s;\n"
                     "  initial begin\n"
                     "    s.a[\"b\"] = 2; s.a[\"a\"] = 1; s.a[\"c\"] = 3;\n"
                     "    foreach (s.a[key]) $write(\"%s=%0d \", key, "
                     "s.a[key]);\n"
                     "    $display(\"\");\n"
                     "  end\n"
                     "endmodule\n"),
            "a=1 b=2 c=3 \n");
}

TEST(AssocStructMember, IsAssignedWholeFromAndToAnAssociativeVariable) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  struct {int a [int]; int x;} s;\n"
                     "  int v [int];\n"
                     "  int w [int];\n"
                     "  initial begin\n"
                     "    v[1] = 10; v[2] = 20;\n"
                     "    s.a = v;\n"
                     "    v[1] = 11;\n"
                     "    w = s.a;\n"
                     "    $display(\"%0d %0d %0d %0d\", s.a.num(), s.a[1], "
                     "w.num(), w[2]);\n"
                     "  end\n"
                     "endmodule\n"),
            "2 10 2 20\n");
}

TEST(AssocStructMember, CopyingTheStructureCopiesTheMemberByValue) {
  EXPECT_EQ(RunClean("typedef struct {int a [string]; int x;} st_t;\n"
                     "module t;\n"
                     "  st_t s, c;\n"
                     "  initial begin\n"
                     "    s.a[\"k\"] = 1;\n"
                     "    c = s;\n"
                     "    c.a[\"k\"] = 2; c.a[\"n\"] = 3;\n"
                     "    s.a[\"m\"] = 4;\n"
                     "    $display(\"%0d %0d %0d %0d %0d\", s.a[\"k\"], "
                     "s.a.num(), c.a[\"k\"], c.a.num(), c.a.exists(\"m\"));\n"
                     "  end\n"
                     "endmodule\n"),
            "1 2 2 2 0\n");
}

TEST(AssocStructMember, AnUnwrittenKeyReadsTheDefaultWithAWarning) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  struct {int a [int]; logic [3:0] b [string];} s;\n"
                       "  initial begin\n"
                       "    s.a[1] = 5;\n"
                       "    $display(\"%0d %b\", s.a[2], s.b[\"z\"]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 xxxx\n");
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(), "associative array 'a': read of non-existent index",
      5, "7.8.6"));
  EXPECT_TRUE(ReportedWarning(
      f.diag.Diagnostics(), "associative array 'b': read of non-existent index",
      5, "7.8.6"));
}

constexpr const char* kFillAndShow =
    "    s.a[\"k\"] = 4; s.a[\"m\"] = 5;\n"
    "    $display(\"%0d %0d %0d\", s.a[\"k\"], s.a[\"m\"], s.a.num());\n";

TEST(AssocStructMember, HeldInAnInterfaceStructure) {
  EXPECT_EQ(RunClean(std::string("interface ifc;\n"
                                 "  struct {int a [string]; int x;} s;\n"
                                 "  initial begin\n") +
                     kFillAndShow +
                     "  end\n"
                     "endinterface\n"
                     "module t;\n  ifc u();\nendmodule\n"),
            "4 5 2\n");
}

TEST(AssocStructMember, HeldInAProgramStructure) {
  EXPECT_EQ(RunClean(std::string("program prg;\n"
                                 "  struct {int a [string]; int x;} s;\n"
                                 "  initial begin\n") +
                     kFillAndShow +
                     "  end\n"
                     "endprogram\n"
                     "module t;\n  prg r();\nendmodule\n"),
            "4 5 2\n");
}

TEST(AssocStructMember, HeldInAPackageStructure) {
  EXPECT_EQ(RunClean(std::string("package p;\n"
                                 "  typedef struct {int a [string]; int x;} "
                                 "st_t;\n"
                                 "  st_t s;\n"
                                 "  function automatic void show();\n") +
                     kFillAndShow +
                     "  endfunction\n"
                     "endpackage\n"
                     "module t;\n  initial p::show();\nendmodule\n"),
            "4 5 2\n");
}

TEST(AssocStructMember, HeldInACompilationUnitStructure) {
  EXPECT_EQ(RunClean(std::string("typedef struct {int a [string]; int x;} "
                                 "st_t;\n"
                                 "st_t s;\n"
                                 "module t;\n"
                                 "  initial begin\n") +
                     kFillAndShow +
                     "  end\n"
                     "endmodule\n"),
            "4 5 2\n");
}

TEST(AssocStructMember, HeldInAClassPropertyThroughAHandleAndAMethod) {
  EXPECT_EQ(RunClean("class C;\n"
                     "  typedef struct {int a [string]; int x;} st_t;\n"
                     "  st_t s;\n"
                     "  function void fill(); s.a[\"k\"] = 4; endfunction\n"
                     "  function int count(); return s.a.num(); endfunction\n"
                     "endclass\n"
                     "module t;\n"
                     "  C c = new;\n"
                     "  initial begin\n"
                     "    c.fill();\n"
                     "    c.s.a[\"m\"] = 5;\n"
                     "    $display(\"%0d %0d %0d %0d\", c.s.a[\"k\"], "
                     "c.s.a[\"m\"], c.s.a.num(), c.count());\n"
                     "  end\n"
                     "endmodule\n"),
            "4 5 2 2\n");
}

TEST(AssocStructMember, HeldInAnAutomaticFunctionLocal) {
  EXPECT_EQ(RunClean("typedef struct {int a [string]; int x;} st_t;\n"
                     "module t;\n"
                     "  function automatic int f();\n"
                     "    st_t l;\n"
                     "    l.a[\"k\"] = 4; l.a[\"m\"] = 5;\n"
                     "    return l.a.num() * 10 + l.a[\"m\"];\n"
                     "  endfunction\n"
                     "  initial $display(\"%0d %0d\", f(), f());\n"
                     "endmodule\n"),
            "25 25\n");
}

std::string FillAndShowThrough(const std::string& s) {
  return "    " + s + ".a[\"k\"] = 4; " + s + ".a[\"m\"] = 5;\n" +
         "    $display(\"%0d %0d %0d\", " + s + ".a[\"k\"], " + s +
         ".a[\"m\"], " + s + ".a.num());\n";
}

TEST(AssocStructMember, HeldInAGenerateBlockStructureReachedHierarchically) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  if (1) begin : g\n"
                     "    struct {int a [string]; int x;} s;\n"
                     "  end\n"
                     "  initial begin\n" +
                     FillAndShowThrough("g.s") +
                     "  end\n"
                     "endmodule\n"),
            "4 5 2\n");
}

TEST(AssocStructMember, HeldInAnotherInstanceReachedHierarchically) {
  EXPECT_EQ(RunClean("module n;\n"
                     "  struct {int a [string]; int x;} s;\n"
                     "endmodule\n"
                     "module t;\n"
                     "  n u();\n"
                     "  initial begin\n" +
                     FillAndShowThrough("u.s") +
                     "  end\n"
                     "endmodule\n"),
            "4 5 2\n");
}

TEST(AssocStructMember, HeldInAPackageVariableReachedThroughItsPackage) {
  EXPECT_EQ(RunClean("package p;\n"
                     "  typedef struct {int a [string]; int x;} st_t;\n"
                     "  st_t s;\n"
                     "endpackage\n"
                     "module t;\n"
                     "  initial begin\n" +
                     FillAndShowThrough("p::s") +
                     "  end\n"
                     "endmodule\n"),
            "4 5 2\n");
}

TEST(AssocStructMember, HeldInAnInterfaceInstanceReachedHierarchically) {
  EXPECT_EQ(RunClean("interface ifc;\n"
                     "  struct {int a [string]; int x;} s;\n"
                     "endinterface\n"
                     "module t;\n"
                     "  ifc v();\n"
                     "  initial begin\n" +
                     FillAndShowThrough("v.s") +
                     "  end\n"
                     "endmodule\n"),
            "4 5 2\n");
}

TEST(AssocStructMember, HeldInACompilationUnitVariableReachedThroughUnit) {
  EXPECT_EQ(RunClean("typedef struct {int a [string]; int x;} st_t;\n"
                     "st_t s;\n"
                     "module t;\n"
                     "  st_t s;\n"
                     "  initial begin\n" +
                     FillAndShowThrough("$unit::s") +
                     "    $display(\"%0d\", s.a.num());\n"
                     "  end\n"
                     "endmodule\n"),
            "4 5 2\n0\n");
}

TEST(AssocStructMember, HeldInAnAutomaticTaskLocal) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  task automatic tk();\n"
                     "    struct {int a [string]; int x;} l;\n" +
                     FillAndShowThrough("l") +
                     "  endtask\n"
                     "  initial tk();\n"
                     "endmodule\n"),
            "4 5 2\n");
}

TEST(AssocStructMember, IsWrittenAndReadByAClassIndexHoweverTheClassIsNamed) {
  EXPECT_EQ(
      RunClean(
          "package p; class PC; int x; endclass endpackage\n"
          "class C; int x; endclass\n"
          "class D extends C; endclass\n"
          "typedef C c_t;\n"
          "module t;\n"
          "  class M; int x; endclass\n"
          "  struct {int k [C]; int y;} s;\n"
          "  struct {int k [M];} sm;\n"
          "  struct {int k [c_t];} st;\n"
          "  struct {int k [p::PC];} sp;\n"
          "  C a, r;\n"
          "  D b;\n"
          "  M mo;\n"
          "  p::PC po;\n"
          "  initial begin\n"
          "    a = new; b = new; mo = new; po = new;\n"
          "    s.k[a] = 10; s.k[b] = 20; s.k[null] = 30;\n"
          "    s.y = s.k.first(r);\n"
          "    sm.k[mo] = 4; st.k[a] = 5; sp.k[po] = 6;\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", s.k[a], s.k[b],\n"
          "             s.k[null], s.k.num(), s.y, s.k.exists(r));\n"
          "    $display(\"%0d %0d %0d %0d\", sm.k[mo], st.k[a], sp.k[po],\n"
          "             sm.k.num() + st.k.num() + sp.k.num());\n"
          "  end\n"
          "endmodule\n"),
      "10 20 30 3 1 1\n4 5 6 3\n");
}

TEST(AssocStructMember,
     IndexedThroughAPackageTypedefATypeReferenceAndATypeParameter) {
  EXPECT_EQ(
      RunClean("package p; typedef byte idx_t; endpackage\n"
               "module t #(parameter type T = shortint);\n"
               "  int k;\n"
               "  struct {int a [p::idx_t]; int b [type(k)]; int c [T];} s;\n"
               "  initial begin\n"
               "    s.a[3] = 30; s.a[-1] = 10;\n"
               "    s.b[7] = 70;\n"
               "    s.c[5] = 50; s.c[6] = 60;\n"
               "    $display(\"%0d %0d %0d %0d %0d %0d\", s.a[3], s.a.num(),\n"
               "             s.b[7], s.b.num(), s.c[6], s.c.num());\n"
               "  end\n"
               "endmodule\n"),
      "30 2 70 1 60 2\n");
}

std::string CastKeysAndShowThrough(const std::string& s) {
  return "    " + s + ".b[300] = 1; " + s + ".b[44] = 2; " + s +
         ".b[-1] = 3;\n" + "    $display(\"%0d %0d\", " + s + ".b[300], " + s +
         ".b.num());\n";
}

TEST(AssocStructMember, ATypeReferenceIndexCastsEachKeyInAModuleAndItsTypedef) {
  EXPECT_EQ(
      RunClean("module t;\n"
               "  byte k;\n"
               "  typedef struct {int b [type(k)]; int x;} st_t;\n"
               "  struct {int b [type(k)]; int x;} s;\n"
               "  st_t st;\n"
               "  initial begin\n" +
               CastKeysAndShowThrough("s") + CastKeysAndShowThrough("st") +
               "  end\n"
               "endmodule\n"),
      "2 2\n2 2\n");
}

TEST(AssocStructMember, ATypeReferenceIndexOfANestedStructureCastsEachKey) {
  EXPECT_EQ(
      RunClean("module t;\n"
               "  byte k;\n"
               "  struct {struct {int b [type(k)]; int x;} in; int y;} n;\n"
               "  initial begin\n" +
               CastKeysAndShowThrough("n.in") +
               "  end\n"
               "endmodule\n"),
      "2 2\n");
}

TEST(AssocStructMember, ATypeReferenceIndexCastsEachKeyInAClassProperty) {
  EXPECT_EQ(RunClean("class C;\n"
                     "  static byte k;\n"
                     "  struct {int b [type(k)]; int x;} s;\n"
                     "  typedef struct {int b [type(k)]; int x;} st_t;\n"
                     "  st_t t;\n"
                     "  function void fill();\n" +
                     CastKeysAndShowThrough("s") +
                     "  endfunction\n"
                     "endclass\n"
                     "module m;\n"
                     "  C c = new;\n"
                     "  initial begin\n"
                     "    c.fill();\n" +
                     CastKeysAndShowThrough("c.t") +
                     "  end\n"
                     "endmodule\n"),
            "2 2\n2 2\n");
}

TEST(AssocStructMember,
     ATypeReferenceIndexCastsEachKeyInAFunctionAndTaskLocal) {
  EXPECT_EQ(
      RunClean("module t;\n"
               "  function automatic void f(byte k);\n"
               "    struct {int b [type(k)]; int x;} l;\n" +
               CastKeysAndShowThrough("l") +
               "  endfunction\n"
               "  task automatic tk();\n"
               "    byte k;\n"
               "    struct {int b [type(k)]; int x;} l;\n"
               "    struct {struct {int b [type(k)]; int x;} in;} n;\n" +
               CastKeysAndShowThrough("l") + CastKeysAndShowThrough("n.in") +
               "  endtask\n"
               "  initial begin f(0); tk(); end\n"
               "endmodule\n"),
      "2 2\n2 2\n2 2\n");
}

TEST(AssocStructMember, ATypeReferenceIndexCastsEachKeyInATaskFormal) {
  EXPECT_EQ(RunClean("module t;\n"
                     "  byte k;\n"
                     "  task automatic tk(input struct {int b [type(k)]; "
                     "int x;} a);\n" +
                     CastKeysAndShowThrough("a") +
                     "  endtask\n"
                     "  initial tk('{b: '{default: 0}, x: 0});\n"
                     "endmodule\n"),
            "2 2\n");
}

TEST(AssocStructMember,
     ATypeReferenceIndexCastsEachKeyInAnInterfaceProgramAndGenerateBlock) {
  EXPECT_EQ(RunClean("interface ifc;\n"
                     "  byte k;\n"
                     "  struct {int b [type(k)]; int x;} s;\n"
                     "  initial begin\n" +
                     CastKeysAndShowThrough("s") +
                     "  end\n"
                     "endinterface\n"
                     "program prg;\n"
                     "  byte k;\n"
                     "  struct {int b [type(k)]; int x;} s;\n"
                     "  initial begin\n" +
                     CastKeysAndShowThrough("s") +
                     "  end\n"
                     "endprogram\n"
                     "module t;\n"
                     "  ifc u();\n"
                     "  prg r();\n"
                     "  if (1) begin : g\n"
                     "    byte k;\n"
                     "    struct {int b [type(k)]; int x;} s;\n"
                     "  end\n"
                     "  initial begin\n" +
                     CastKeysAndShowThrough("g.s") +
                     "  end\n"
                     "endmodule\n"),
            "2 2\n2 2\n2 2\n");
}

TEST(AssocStructMember,
     ATypeReferenceIndexCastsEachKeyInAPackageAndTheCompilationUnit) {
  EXPECT_EQ(
      RunClean("package p;\n"
               "  byte k;\n"
               "  struct {int b [type(k)]; int x;} s;\n"
               "  typedef struct {int b [type(k)]; int x;} pt_t;\n"
               "endpackage\n"
               "byte uk;\n"
               "typedef struct {int b [type(uk)]; int x;} ut_t;\n"
               "struct {int b [type(uk)]; int x;} us;\n"
               "module t;\n"
               "  ut_t u;\n"
               "  p::pt_t pv;\n"
               "  initial begin\n" +
               CastKeysAndShowThrough("p::s") + CastKeysAndShowThrough("pv") +
               CastKeysAndShowThrough("u") + CastKeysAndShowThrough("us") +
               "  end\n"
               "endmodule\n"),
      "2 2\n2 2\n2 2\n2 2\n");
}

TEST(AssocStructMember, TypedThroughATypeParameterAndATypeReference) {
  EXPECT_EQ(RunClean("typedef struct {int a [string]; int x;} st_t;\n"
                     "module t #(parameter type T = st_t);\n"
                     "  T s;\n"
                     "  var type(s) r;\n"
                     "  initial begin\n" +
                     FillAndShowThrough("s") +
                     "    r.a[\"q\"] = 7;\n"
                     "    $display(\"%0d %0d\", r.a[\"q\"], r.a.num());\n"
                     "  end\n"
                     "endmodule\n"),
            "4 5 2\n7 1\n");
}

void RunEarlierSimulationWithMembers() {
  EXPECT_EQ(RunClean("module t;\n"
                     "  struct {int q[$]; int a[int];} s;\n"
                     "  initial begin\n"
                     "    repeat (40) s.q.push_back(4);\n"
                     "    s.a[2] = 6;\n"
                     "    $display(\"%0d %0d\", s.q.size(), s.a[2]);\n"
                     "  end\n"
                     "endmodule\n"),
            "40 6\n");
}

TEST(HeldStructMember, ALaterSimulationHoldsNoneOfAnEarlierOnesMembers) {
  RunEarlierSimulationWithMembers();
  SimFixture later;
  const Logic4Vec kFirstHandle = MakeLogic4VecVal(later.arena, 64, 1);
  EXPECT_EQ(DynMemberQueue(kFirstHandle, later.ctx), nullptr);
  EXPECT_EQ(AssocMemberObject(kFirstHandle, later.ctx), nullptr);
}

TEST(HeldStructMember, ALaterSimulationsCollectorReadsOnlyItsOwnMembers) {
  RunEarlierSimulationWithMembers();
  EXPECT_EQ(RunClean("class C; int x; function new(int v); x = v; endfunction\n"
                     "endclass\n"
                     "module t;\n"
                     "  struct {int q[$];} s;\n"
                     "  C a, b;\n"
                     "  initial begin\n"
                     "    a = new(3);\n"
                     "    s.q.push_back(8);\n"
                     "    #1 b = new(4);\n"
                     "    a = null;\n"
                     "    #1 $display(\"%0d %0d\", b.x, s.q[0]);\n"
                     "  end\n"
                     "endmodule\n"),
            "4 8\n");
}

TEST(MemberSelectWrite, AnElementABitAndAPartOfAPackedMemberAreWritten) {
  EXPECT_EQ(
      RunClean(
          "typedef struct packed { bit [1:0][7:0] b; bit [0:7] c; "
          "bit [8:1] d; } ps_t;\n"
          "typedef struct { bit [1:0][7:0] b; bit [0:7] c; bit [8:1] d; } "
          "us_t;\n"
          "typedef union packed { bit [4:0][7:0] b; bit [39:0] w; } pu_t;\n"
          "module t;\n"
          "  ps_t p; us_t s; pu_t u;\n"
          "  initial begin\n"
          "    p = '0; s.b = '0; s.c = '0; s.d = '0; u = '0;\n"
          "    p.b[1] = 8'hcd; p.b[0][3] = 1; p.c[0] = 1; p.d[1] = 1;\n"
          "    p.d[8:5] = 4'ha;\n"
          "    s.b[1] = 8'hcd; s.b[0][3] = 1; s.c[0] = 1; s.d[1] = 1;\n"
          "    s.d[8:5] = 4'ha;\n"
          "    u.b[4] = 8'hcd; u.b[0][7:4] = 4'h9;\n"
          "    $display(\"%h %h %h %h\", p, p.b[1], p.c, p.d);\n"
          "    $display(\"%h %h %h %h\", s.b, s.b[0], s.c, s.d);\n"
          "    $display(\"%h %h %h\", u, u.b[4], u.b[0]);\n"
          "  end\n"
          "endmodule\n"),
      "cd0880a1 cd 80 a1\ncd08 08 80 a1\ncd00000090 cd 90\n");
}

TEST(MemberSelectWrite,
     AnElementOfAnUnpackedArrayMemberIsWrittenThroughItsPackedSelects) {
  EXPECT_EQ(RunClean("typedef struct { bit [6:1][1:8] b [3:0]; } a_t;\n"
                     "module t;\n"
                     "  a_t s;\n"
                     "  initial begin\n"
                     "    s.b[2][5] = 8'ha5; s.b[2][1][1] = 1; "
                     "s.b[1][6] = 8'h3c;\n"
                     "    $display(\"%h %h %h %h\", s.b[2], s.b[2][5], "
                     "s.b[1][6], s.b[3]);\n"
                     "  end\n"
                     "endmodule\n"),
            "00a500000080 a5 3c 000000000000\n");
}

TEST(MemberSelectWrite, IsWrittenInEachPlaceAndByEachKindOfAssignment) {
  EXPECT_EQ(RunClean("typedef struct packed { bit [1:0][7:0] b; bit [0:7] c; } "
                     "ps_t;\n"
                     "module t;\n"
                     "  ps_t p, q, r, w, n;\n"
                     "  class K;\n"
                     "    ps_t kp;\n"
                     "    function void set(); kp = '0; kp.b[1] = 8'hcd; "
                     "kp.c[0] = 1; endfunction\n"
                     "  endclass\n"
                     "  K k = new;\n"
                     "  function automatic ps_t fn();\n"
                     "    ps_t lp = '0;\n"
                     "    lp.b[0] = 8'h12; lp.c[7] = 1;\n"
                     "    return lp;\n"
                     "  endfunction\n"
                     "  task automatic tk(output ps_t o);\n"
                     "    ps_t lt; lt = '0; lt.b[1][0] = 1; o = lt;\n"
                     "  endtask\n"
                     "  assign w.b[1] = 8'h77;\n"
                     "  initial begin\n"
                     "    p = '0; p.b[1] = 8'hab;\n"
                     "    q = fn(); tk(r); k.set();\n"
                     "    n = '0;\n"
                     "    n.b[0] <= 8'h5a; n.c[3] <= 1;\n"
                     "    #1;\n"
                     "    $display(\"%h %h %h %h %h %h\", p, q, r, k.kp, n, "
                     "w.b[1]);\n"
                     "  end\n"
                     "endmodule\n"),
            "ab0000 001201 010000 cd0080 005a10 77\n");
}

TEST(MemberSelectWrite, AnElementReadsWhatTheWholeMemberWasGiven) {
  EXPECT_EQ(RunClean("typedef struct packed { bit [1:0][7:0] b; } ps_t;\n"
                     "typedef struct { bit [1:0][7:0] b; } us_t;\n"
                     "module t;\n"
                     "  ps_t p; us_t s;\n"
                     "  initial begin\n"
                     "    p.b = 16'hcd12; s.b = 16'h34ab;\n"
                     "    $display(\"%h %h %h %h\", p.b[1], p.b[0], s.b[1], "
                     "s.b[0]);\n"
                     "  end\n"
                     "endmodule\n"),
            "cd 12 34 ab\n");
}

TEST(MemberDeclaredRange,
     ABitAndAPartSelectOfAnAscendingOrOffsetMemberUseItsRange) {
  EXPECT_EQ(
      RunClean("typedef struct packed { bit [0:7] c; bit [8:1] d; } ps_t;\n"
               "typedef struct { logic [0:7] c; logic [8:1] d; "
               "logic [0:3] e [2]; } us_t;\n"
               "module t;\n"
               "  ps_t p; us_t s;\n"
               "  initial begin\n"
               "    p = 16'h80a1; s.c = 8'h80; s.d = 8'ha1; s.e[1] = 4'h8;\n"
               "    $display(\"%0d %0d %h %h %0d %0d %h %h %0d %0d\", p.c[0], "
               "p.c[7], p.c[0:3], p.d[8:5], p.d[1], s.c[0], s.c[0:3], "
               "s.d[8:5], s.e[1][0], s.e[1][0:1]);\n"
               "  end\n"
               "endmodule\n"),
      "1 0 8 a 1 1 8 a 1 2\n");
}

TEST(MemberSelectWrite, ABitAndAPartOfATypedefVectorMemberAreWritten) {
  EXPECT_EQ(RunClean("typedef bit [3:0] nib_t;\n"
                     "module m;\n"
                     "  struct { nib_t p; int k; } s;\n"
                     "  initial begin\n"
                     "    s.p = 4'b1000; s.p[2] = 1; s.p[1:0] = 2'b01;\n"
                     "    $display(\"%b\", s.p);\n"
                     "  end\n"
                     "endmodule\n"),
            "1101\n");
}

TEST(MemberSelectWrite, AWriteAtAnUnknownIndexOfAPackedMemberDoesNothing) {
  EXPECT_EQ(
      RunClean("module m;\n"
               "  struct { bit [7:0] b; logic [7:0] l; } s;\n"
               "  logic [2:0] xi;\n"
               "  initial begin\n"
               "    s.b = 8'h0f; s.l = 8'hf0;\n"
               "    s.b[xi] = 0; s.b[xi +: 2] = 2'b00; s.l[xi -: 2] = 2'b11;\n"
               "    $display(\"%h %h\", s.b, s.l);\n"
               "  end\n"
               "endmodule\n"),
      "0f f0\n");
}

TEST(UnpackedStructDynamicMember,
     AMemberOfAnArrayElementOrAStaticPropertyHoldsItsElements) {
  EXPECT_EQ(
      RunClean(
          "typedef struct {int q[$]; int d[];} h_t;\n"
          "module n; h_t ar [2]; endmodule\n"
          "module m; n w(); endmodule\n"
          "module t;\n"
          "  typedef struct { h_t in; int k; } o_t;\n"
          "  h_t ar [2];\n"
          "  h_t a2 [2][2];\n"
          "  o_t oa [2];\n"
          "  h_t x;\n"
          "  h_t qs [$];\n"
          "  h_t ds [];\n"
          "  integer ix;\n"
          "  class C;\n"
          "    static h_t sd;\n"
          "    function void f();\n"
          "      this.sd.q.push_back(7); sd.d[0] = 6;\n"
          "    endfunction\n"
          "  endclass\n"
          "  C c;\n"
          "  n u();\n"
          "  m x2();\n"
          "  initial begin\n"
          "    c = new;\n"
          "    u.ar[1].q.push_back(3); u.ar[1].d = new[2];\n"
          "    x2.w.ar[0].q.push_back(4); x2.w.ar[0].q.push_back(5);\n"
          "    ar[1].q.push_back(4); ar[1].d = new[3]; ar[1].d[2] = 7;\n"
          "    a2[1][0].q.push_back(5); a2[1][0].d = new[2];\n"
          "    oa[1].in.q.push_back(6); oa[1].in.d = new[1];\n"
          "    x.q = '{1, 2}; x.d = new[4];\n"
          "    ar[0] = x;\n"
          "    qs.push_back(x); ds = new[2]; ds[1] = x;\n"
          "    qs[0].q.push_back(9); ds[1].d = new[5]; ds[0].q.push_back(4);\n"
          "    C::sd.d = new[2]; c.sd.q.push_back(9); C::sd.d[1] = 8;\n"
          "    c.f();\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", "
          "ar[1].q.size(), ar[1].q[0], ar[1].d.size(), ar[1].d[2], "
          "a2[1][0].q.size(), a2[1][0].d.size(), oa[1].in.q.size(), "
          "oa[1].in.d.size(), ar[0].q.size(), ar[0].q[1], ar[0].d.size());\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", "
          "C::sd.d.size(), c.sd.d[1], c.sd.q.size(), C::sd.q[0], "
          "C::sd.q[1], c.sd.d[0], u.ar[1].q[0], u.ar[1].d.size());\n"
          "    $display(\"%0d %0d\", x2.w.ar[0].q.size(), x2.w.ar[0].q[1]);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", qs[0].q.size(), "
          "qs[0].q[2], ds[1].q.size(), ds[1].d.size(), ds[0].q.size(), "
          "x.q.size(), qs[5].q.size());\n"
          "    $display(\"%0d\", qs[ix].q.size());\n"
          "  end\n"
          "endmodule\n"),
      "1 4 3 7 1 2 1 1 2 2 4\n2 8 2 9 7 6 3 2\n2 5\n3 9 2 5 1 2 0\n0\n");
}

TEST(UnpackedStructDynamicMember,
     AMemberReachedHierarchicallyOrThroughAPackageHoldsItsElements) {
  EXPECT_EQ(
      RunClean(
          "typedef struct {int q[$]; int d[];} h_t;\n"
          "h_t s;\n"
          "package p; h_t s; endpackage\n"
          "interface ifc; h_t s; endinterface\n"
          "module n; h_t s; endmodule\n"
          "module t;\n"
          "  h_t s;\n"
          "  if (1) begin : g h_t s; end\n"
          "  n u();\n"
          "  ifc v();\n"
          "  initial begin\n"
          "    g.s.q.push_back(1); g.s.d = new[3]; g.s.d[2] = 11;\n"
          "    u.s.q.push_back(2); u.s.d = new[3]; u.s.d[2] = 12;\n"
          "    v.s.q.push_back(3); v.s.d = new[3]; v.s.d[2] = 13;\n"
          "    p::s.q.push_back(4); p::s.d = new[3]; p::s.d[2] = 14;\n"
          "    $unit::s.q.push_back(5); $unit::s.d = new[3];\n"
          "    $unit::s.d[2] = 15;\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\", "
          "g.s.q.size(), g.s.q[0], g.s.d.size(), g.s.d[2], u.s.q.size(), "
          "u.s.q[0], u.s.d.size(), u.s.d[2], v.s.q[0], v.s.d[2]);\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", p::s.q.size(), "
          "p::s.q[0], p::s.d[2], $unit::s.q.size(), $unit::s.q[0], "
          "$unit::s.d[2], s.q.size(), s.d.size());\n"
          "  end\n"
          "endmodule\n"),
      "1 1 3 11 1 2 3 12 3 13\n1 4 14 1 5 15 0 0\n");
}

TEST(StringTypedefMember, HoldsTheStringWrittenToIt) {
  EXPECT_EQ(
      RunClean("typedef string str_t;\n"
               "typedef str_t str2_t;\n"
               "typedef struct { str_t t; str2_t u; int n; } s_t;\n"
               "package pk;\n"
               "  typedef string pstr_t;\n"
               "  typedef struct { pstr_t p; } ps_t;\n"
               "  ps_t ps;\n"
               "endpackage\n"
               "module t;\n"
               "  class C; s_t st; endclass\n"
               "  s_t st, cp;\n"
               "  C c = new;\n"
               "  int k;\n"
               "  initial begin\n"
               "    st.t = \"hello\"; st.u = \"ab\"; st.n = 7; c.st.t = "
               "\"wxyz\";\n"
               "    pk::ps.p = \"pq\";\n"
               "    cp = st;\n"
               "    k = 0; foreach (st.t[i]) k++;\n"
               "    $display(\"[%s] [%s] %0d %0d %0d\", st.t, st.u, "
               "st.t.len(), st.n, k);\n"
               "    $display(\"[%s] [%s] %0d [%s]\", c.st.t, pk::ps.p, cp.t "
               "== st.t,\n"
               "             cp.u);\n"
               "  end\n"
               "endmodule\n"),
      "[hello] [ab] 5 7 5\n[wxyz] [pq] 1 [ab]\n");
}

TEST(StringTypedefMember, AnEventMemberThroughTwoTypedefsIsTriggered) {
  EXPECT_EQ(RunClean("typedef event ev_t;\n"
                     "typedef ev_t ev2_t;\n"
                     "module t;\n"
                     "  struct { ev2_t e; int k; } es;\n"
                     "  int w;\n"
                     "  initial begin\n"
                     "    es.k = 9;\n"
                     "    fork\n"
                     "      begin @(es.e); w = $time; end\n"
                     "      begin #3 -> es.e; end\n"
                     "    join\n"
                     "    $display(\"%0d %0d\", w, es.k);\n"
                     "  end\n"
                     "endmodule\n"),
            "3 9\n");
}

}  // namespace
