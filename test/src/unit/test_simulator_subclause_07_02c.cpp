#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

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

}  // namespace
