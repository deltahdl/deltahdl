#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "elaborator/type_eval.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(EquivalentTypesElaboration, MatchingTypesAreEquivalent) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  typedef logic [7:0] byte_t;\n"
      "  byte_t a;\n"
      "  byte_t b;\n"
      "  initial a = b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EquivalentTypesElaboration, PackedSameBitsSameStateAreEquivalent) {
  EXPECT_TRUE(
      ElementTypesEquivalent({DataTypeKind::kInt, 32, true, false, {}},
                             {DataTypeKind::kBit, 32, true, false, {}}));
}

TEST(EquivalentTypesElaboration, DifferentStateNotEquivalent) {
  DataType a;
  a.kind = DataTypeKind::kBit;
  DataType b;
  b.kind = DataTypeKind::kLogic;
  EXPECT_FALSE(TypesEquivalent(a, b));
}

TEST(EquivalentTypesElaboration, DifferentSignednessNotEquivalent) {
  DataType a;
  a.kind = DataTypeKind::kInt;
  a.is_signed = true;
  DataType b;
  b.kind = DataTypeKind::kInt;
  b.is_signed = false;
  EXPECT_FALSE(TypesEquivalent(a, b));
}

TEST(EquivalentTypesElaboration, DifferentWidthNotEquivalent) {
  DataType a;
  a.kind = DataTypeKind::kByte;
  a.is_signed = true;
  DataType b;
  b.kind = DataTypeKind::kShortint;
  b.is_signed = true;
  EXPECT_FALSE(TypesEquivalent(a, b));
}

TEST(EquivalentTypesElaboration, EquivalentPackedAssignmentElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  logic [7:0] a;\n"
      "  reg   [7:0] b;\n"
      "  initial a = b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EquivalentTypesElaboration, AnonymousStructSameDeclEquivalent) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  struct { int A; int B; } x, y;\n"
      "  initial x = y;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EquivalentTypesElaboration, UnpackedFixedSizeArraySameSizeEquivalent) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  bit [9:0] a [0:5];\n"
      "  bit [9:0] b [0:5];\n"
      "  initial a = b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EquivalentTypesElaboration,
     UnpackedFixedSizeArrayDifferentRangesEquivalent) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  bit [7:0] a [0:5];\n"
      "  bit [7:0] b [1:6];\n"
      "  initial a = b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EquivalentTypesElaboration, DynamicArraysSameElementTypeEquivalent) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int a [];\n"
      "  int b [];\n"
      "  initial a = b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EquivalentTypesElaboration, QueuesSameElementTypeEquivalent) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int a [$];\n"
      "  int b [$];\n"
      "  initial a = b;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EquivalentTypesElaboration, NonEquivalentStructComparisonNames6_22_2) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct { logic [7:0] a; } s_t;\n"
      "  typedef struct { logic [15:0] b; } t_t;\n"
      "  s_t s;\n"
      "  t_t t;\n"
      "  logic r;\n"
      "  initial r = (s == t);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "comparison of non-equivalent aggregate types 's_t' and 't_t'", 7,
      "6.22.2"));
}

TEST(EquivalentTypesElaboration, TypedefElementArrayAssignmentAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef bit [10:1] uint10;\n"
             "  bit [9:0] A [0:5];\n"
             "  uint10 C [6:1];\n"
             "  initial begin\n"
             "    C = A;\n"
             "    A = C;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(EquivalentTypesElaboration, TypedefElementOfAnotherWidthRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef bit [10:1] uint10;\n"
      "  bit [8:0] A [0:5];\n"
      "  uint10 C [6:1];\n"
      "  initial C = A;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array element type mismatch in assignment "
                            "('C' vs 'A')",
                            5, "7.6"));
}

std::string InModule(std::string_view items) {
  return "module t;\n" + std::string(items) + "endmodule\n";
}

TEST(EquivalentTypesElaboration,
     AnonymousAggregatesOfOneStatementAreEquivalent) {
  ElabFixture f;
  ElaborateSrc(InModule("  struct {int A; int B;} AB1, AB2;\n"
                        "  union {int A; int B;} U1, U2;\n"
                        "  typedef struct {int A; int B;} s_t;\n"
                        "  typedef s_t alias_t;\n"
                        "  s_t s, s2;\n"
                        "  alias_t sa;\n"
                        "  s_t si = s2;\n"
                        "  bit r;\n"
                        "  initial begin\n"
                        "    AB1 = AB2; U1 = U2; r = (AB1 == AB2);\n"
                        "    s = s2; s <= sa; r = (s == sa); r = (sa != s2);\n"
                        "  end\n"),
               f);
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kSeparateAggregates =
    "  struct {int A; int B;} AB1, AB2;\n"
    "  struct {int A; int B;} AB3;\n"
    "  union {int A; int B;} U1, U2;\n"
    "  union {int A; int B;} U3;\n"
    "  typedef struct {int A; int B;} s_t;\n"
    "  typedef struct {int A; int B;} t_t;\n"
    "  typedef int a_t [2];\n"
    "  s_t s;\n"
    "  t_t t;\n"
    "  a_t a;\n"
    "  bit r;\n";

TEST(EquivalentTypesElaboration,
     AnonymousAggregateOfAnotherStatementIsNotEquivalent) {
  for (std::string_view use :
       {"initial AB3 = AB1;", "initial U3 = U1;", "initial r = (AB1 == AB3);",
        "initial AB3 <= AB1;", "assign AB3 = AB1;",
        "struct {int A; int B;} AB4 = AB1;", "initial s = t;",
        "initial r = (s != t);", "initial r = (s == AB1);",
        "initial r = (s == a);", "initial r = (a == s);"}) {
    std::string src = InModule(std::string(kSeparateAggregates) + "  " +
                               std::string(use) + "\n");
    SCOPED_TRACE(src);
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "non-equivalent",
                              LineHolding(src, use), "6.22.2"));
  }
}

TEST(EquivalentTypesElaboration, ArraysOfEquivalentElementsAreEquivalent) {
  ElabFixture f;
  ElaborateSrc(InModule("  typedef bit signed [7:0] BYTE;\n"
                        "  byte a [4];\n"
                        "  BYTE b [4];\n"
                        "  bit [9:0] A [0:5];\n"
                        "  bit [1:10] B [6];\n"
                        "  typedef bit [10:1] uint10;\n"
                        "  uint10 C [6:1];\n"
                        "  bit [3:0] m [2][3];\n"
                        "  bit [3:0] n [0:1][0:2];\n"
                        "  typedef int anint [0:0];\n"
                        "  anint x;\n"
                        "  int y [1];\n"
                        "  int a1 [string];\n"
                        "  bit signed [31:0] a4 [string];\n"
                        "  int d1 [];\n"
                        "  bit signed [31:0] d2 [];\n"
                        "  int q1 [$];\n"
                        "  bit signed [31:0] q2 [$];\n"
                        "  initial begin\n"
                        "    a = b; A = B; B = C; C = A; m = n; x = y; y = x;\n"
                        "    a1 = a4; d1 = d2; q1 = q2; d1 = q1; q1 = d1;\n"
                        "  end\n"),
               f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EquivalentTypesElaboration,
     AssociativeArraysOfEquivalentIndexTypesAreCompared) {
  ElabFixture f;
  ElaborateSrc(InModule("  typedef int my_t;\n"
                        "  int a [my_t];\n"
                        "  int b [int];\n"
                        "  int e [bit signed [0:31]];\n"
                        "  bit r;\n"
                        "  initial r = (a == b) && (e == b) && (a != e);\n"),
               f);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
}

TEST(EquivalentTypesElaboration,
     PackedStructureIsEquivalentToABuiltInTypeOfItsShape) {
  ElabFixture f;
  ElaborateSrc(
      InModule("  typedef bit signed [7:0] BYTE;\n"
               "  typedef struct packed signed {bit [3:0] a, b;} uint8;\n"
               "  typedef struct packed {bit [6:0] a; logic b;} p_t;\n"
               "  byte a [4];\n"
               "  BYTE b [4];\n"
               "  uint8 c [4];\n"
               "  p_t pa [2];\n"
               "  logic [7:0] la [2];\n"
               "  initial begin a = c; b = c; pa = la; end\n"),
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

struct NonEquivalentPair {
  std::string_view decls;
  std::string_view use;
  std::string_view report;
  std::string_view subclause;
};

constexpr std::string_view kElementMismatch =
    "array element type mismatch in assignment";
constexpr std::string_view kIndexMismatch =
    "associative array index type mismatch in assignment";
constexpr std::string_view kArrayCompare =
    "comparison of non-equivalent aggregate array types";

constexpr NonEquivalentPair kNonEquivalentPairs[] = {
    {"  byte a [4];\n  bit [7:0] c [4];\n", "a = c;", kElementMismatch, "7.6"},
    {"  byte a [4];\n  logic signed [7:0] c [4];\n", "a = c;", kElementMismatch,
     "7.6"},
    {"  typedef struct packed {bit [6:0] a; logic b;} p_t;\n"
     "  p_t pa [2];\n  byte ba [2];\n",
     "pa = ba;", kElementMismatch, "7.6"},
    {"  int d1 [];\n  integer d3 [];\n", "d1 = d3;", kElementMismatch, "7.6"},
    {"  int q1 [$];\n  shortint q3 [$];\n", "q1 = q3;", kElementMismatch,
     "7.6"},
    {"  int a1 [string];\n  int a2 [int];\n", "a1 = a2;", kIndexMismatch,
     "7.9.9"},
    {"  int a1 [int];\n  int a5 [byte];\n", "a1 = a5;", kIndexMismatch,
     "7.9.9"},
    {"  int a [string];\n  int d [*];\n", "a = d;", kIndexMismatch, "7.9.9"},
    {"  int c [int];\n  int d [*];\n", "c = d;", kIndexMismatch, "7.9.9"},
    {"  bit [3:0] m [2][3];\n  bit [3:0] o [3][2];\n", "m = o;",
     "array size mismatch", "7.6"},
    {"  typedef struct {int A;} s_t;\n  typedef struct {int A;} t_t;\n"
     "  s_t sa [2];\n  t_t ta [2];\n",
     "sa = ta;", kElementMismatch, "7.6"},
    {"  typedef struct {int A;} s_t;\n  s_t sa [2];\n  int ia [2];\n",
     "sa = ia;", kElementMismatch, "7.6"},
    {"  typedef struct {int A;} s_t;\n  s_t sa [2];\n  int ia [2];\n",
     "ia = sa;", kElementMismatch, "7.6"},
    {"  int a [2];\n  int unsigned u [2];\n", "a = u;", kElementMismatch,
     "7.6"},
    {"  typedef struct packed {bit [7:0] a;} b_t;\n"
     "  typedef struct packed {logic [7:0] a;} l_t;\n"
     "  b_t ba [2];\n  l_t la [2];\n",
     "ba = la;", kElementMismatch, "7.6"},
    {"  typedef union tagged packed {void V;} v_t;\n"
     "  typedef union tagged packed signed {void V;} w_t;\n"
     "  v_t va [2];\n  w_t wa [2];\n",
     "va = wa;", kElementMismatch, "7.6"},
    {"  int dd [];\n  int qq [$];\n  bit r;\n", "r = (dd == qq);",
     kArrayCompare, "6.22.2"},
    {"  int q1 [$];\n  shortint q3 [$];\n  bit r;\n", "r = (q1 == q3);",
     kArrayCompare, "6.22.2"},
    {"  int a1 [int];\n  int a6 [bit [31:0]];\n  bit r;\n", "r = (a1 == a6);",
     kArrayCompare, "6.22.2"},
    {"  int aa [int];\n  int dd [];\n  bit r;\n", "r = (aa == dd);",
     kArrayCompare, "6.22.2"},
    {"  int qq [$];\n  int ff [2];\n  bit r;\n", "r = (qq[0:1] == ff);",
     kArrayCompare, "6.22.2"},
    {"  int qq [$];\n  int ff [2];\n  int i;\n  bit r;\n",
     "r = (ff != qq[0:i]);", kArrayCompare, "6.22.2"},
    {"  int q1 [$];\n  shortint q3 [$];\n  bit r;\n",
     "r = (q1[0:1] == q3[0:1]);", kArrayCompare, "6.22.2"},
};

TEST(EquivalentTypesElaboration, NonEquivalentElementsOrIndexesAreReported) {
  for (const auto& pair : kNonEquivalentPairs) {
    std::string src = InModule(std::string(pair.decls) + "  initial " +
                               std::string(pair.use) + "\n");
    SCOPED_TRACE(src);
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), pair.report,
                              LineHolding(src, pair.use), pair.subclause));
  }
}

TEST(EquivalentTypesElaboration, ArrayOfAnintIsNotAnArrayOfInt) {
  std::string src = InModule(
      "  typedef int anint [0:0];\n"
      "  anint xa [2];\n"
      "  int ya [2];\n"
      "  initial xa = ya;\n");
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kElementMismatch,
                            LineHolding(src, "xa = ya"), "7.6"));
}

TEST(EquivalentTypesElaboration,
     ArraysOfOneElementArraysOrOfOneStructureAreEquivalent) {
  ElabFixture f;
  ElaborateSrc(InModule("  typedef int anint [0:0];\n"
                        "  typedef int one_t [1];\n"
                        "  typedef struct {int A;} s_t;\n"
                        "  typedef s_t alias_t;\n"
                        "  anint xa [2];\n"
                        "  one_t za [2];\n"
                        "  s_t sa [2];\n"
                        "  alias_t aa [2];\n"
                        "  bit r;\n"
                        "  initial begin\n"
                        "    xa = za; za = xa; sa = aa; aa = sa;\n"
                        "    r = (sa == aa);\n"
                        "  end\n"),
               f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EquivalentTypesElaboration, AQueuesSliceIsAQueueWhateverItsLength) {
  ElabFixture f;
  ElaborateSrc(InModule("  int q [$], p [$];\n"
                        "  int rows [$][2];\n"
                        "  int i, j;\n"
                        "  bit r;\n"
                        "  initial begin\n"
                        "    r = (q[1:2] == p);\n"
                        "    r = (p != q[1:2]);\n"
                        "    r = (q[0:0] == p[1:2]);\n"
                        "    r = (q[i:j] == p);\n"
                        "    r = (rows[0:1] == rows);\n"
                        "  end\n"),
               f);
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kClauseExample =
    "package p1; typedef struct {int A;} t_1; endpackage\n"
    "typedef struct {int A;} t_2;\n"
    "module sub();\n"
    "  import p1::t_1;\n"
    "  parameter type t_3 = int;\n"
    "  parameter type t_4 = int;\n"
    "  typedef struct {int A;} t_5;\n"
    "  t_1 v1; t_2 v2; t_3 v3; t_4 v4; t_5 v5;\n"
    "endmodule\n"
    "module top();\n"
    "  typedef struct {int A;} t_6;\n"
    "  sub #(.t_3(t_6)) s1 ();\n"
    "  sub #(.t_3(t_6)) s2 ();\n"
    "  initial begin\n"
    "    s1.v1 = s2.v1;\n"
    "    s1.v2 = s2.v2;\n"
    "    s1.v3 = s2.v3;\n"
    "    s1.v4 = s2.v4;\n"
    "    s1.v5 = s2.v5;\n"
    "  end\n"
    "endmodule\n";

TEST(EquivalentTypesElaboration, ClauseExampleRejectsOnlyTheInstancesOwnTypes) {
  std::string src(kClauseExample);
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'s1.v5' and 's2.v5' have types the instances",
                            LineHolding(src, "s1.v5 = s2.v5"), "6.22"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

DataType EnumerationDeclaredAt(std::uint32_t column) {
  DataType type;
  type.kind = DataTypeKind::kEnum;
  type.decl_loc.line = 1;
  type.decl_loc.column = column;
  return type;
}

TEST(EquivalentTypesElaboration, AnEnumerationIsEquivalentToItselfAlone) {
  const DataType kFirst = EnumerationDeclaredAt(9);
  const DataType kSecond = EnumerationDeclaredAt(34);
  DataType plain;
  plain.kind = DataTypeKind::kInt;
  EXPECT_TRUE(TypesEquivalent(kFirst, EnumerationDeclaredAt(9)));
  EXPECT_FALSE(TypesEquivalent(kFirst, kSecond));
  EXPECT_FALSE(TypesEquivalent(kSecond, kFirst));
  EXPECT_FALSE(TypesEquivalent(kFirst, plain));
  EXPECT_FALSE(TypesEquivalent(plain, kFirst));
}

constexpr std::string_view kParentOfArrays =
    "module a;\n"
    "  typedef int t [2];\n"
    "  typedef int u [3];\n"
    "  t p;\n"
    "  u q;\n"
    "  bit w;\n"
    "  b i ();\n"
    "  initial w = (p == q);\n"
    "endmodule\n";

TEST(EquivalentTypesElaboration, AChildsTypesAreNotItsParentsArrays) {
  ElabFixture f;
  ElaborateSrc(
      "module b;\n"
      "  typedef int t;\n"
      "  typedef int u;\n"
      "  t x;\n"
      "  u y;\n"
      "  bit r;\n"
      "  initial r = (x == y);\n"
      "endmodule\n" +
          std::string(kParentOfArrays),
      f, "a");
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 7));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "comparison of non-equivalent aggregate array types", 16, "6.22.2"));
}

TEST(EquivalentTypesElaboration, AChildsStructuresAreNotItsParentsArrays) {
  ElabFixture f;
  ElaborateSrc(
      "module b;\n"
      "  typedef struct {int k;} t;\n"
      "  typedef struct {int k, l;} u;\n"
      "  t x;\n"
      "  u y;\n"
      "  bit r;\n"
      "  initial r = (x == y);\n"
      "endmodule\n" +
          std::string(kParentOfArrays),
      f, "a");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "comparison of non-equivalent aggregate types 't' and 'u'", 7, "6.22.2"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "comparison of non-equivalent aggregate array types", 16, "6.22.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

void ExpectOnlyTheArraysReported(const std::string& src) {
  SCOPED_TRACE(src);
  ElabFixture f;
  ElaborateSrc(src, f, "a");
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "comparison of non-equivalent aggregate array types",
                    LineHolding(src, "w = (p == q)"), "6.22.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

constexpr std::string_view kComparedInTheChild =
    "  t x;\n"
    "  u y;\n"
    "  bit r;\n"
    "  initial r = (x == y);\n"
    "endmodule\n";

TEST(EquivalentTypesElaboration, AChildsImportedTypesAreNotItsParentsArrays) {
  const std::string kPackage =
      "package pk; typedef int t; typedef int u; endpackage\n";
  for (const char* header :
       {"module b;\n  import pk::t;\n  import pk::u;\n",
        "module b;\n  import pk::*;\n", "module b import pk::*; ();\n"}) {
    ExpectOnlyTheArraysReported(std::format(
        "{}{}{}{}", kPackage, header, kComparedInTheChild, kParentOfArrays));
  }
}

TEST(EquivalentTypesElaboration, AChildsTypeParametersAreNotItsParentsArrays) {
  for (const char* header :
       {"module b #(type t = int, type u = int);\n",
        "module b;\n  parameter type t = int;\n  parameter type u = int;\n"}) {
    ExpectOnlyTheArraysReported(
        std::format("{}{}{}", header, kComparedInTheChild, kParentOfArrays));
  }
}

TEST(EquivalentTypesElaboration, AnInnerScopesTypesAreNotItsModulesArrays) {
  for (const char* inner :
       {"  if (1) begin : g\n"
        "    typedef int t;\n"
        "    typedef int u;\n"
        "    t x;\n"
        "    u y;\n"
        "    bit r;\n"
        "    initial r = (x == y);\n"
        "  end\n",
        "  class c;\n"
        "    typedef int t;\n"
        "    typedef int u;\n"
        "    t x;\n"
        "    u y;\n"
        "    function bit same(); return x == y; endfunction\n"
        "  endclass\n"}) {
    ExpectOnlyTheArraysReported(
        std::format("module a;\n"
                    "  typedef int t [2];\n"
                    "  typedef int u [3];\n"
                    "{}"
                    "  t p;\n"
                    "  u q;\n"
                    "  bit w;\n"
                    "  initial w = (p == q);\n"
                    "endmodule\n",
                    inner));
  }
}

TEST(EquivalentTypesElaboration, AnArrayOfHandlesIsNotAStructure) {
  ElabFixture f;
  ElaborateSrc(
      "class C; endclass\n"
      "module m;\n"
      "  typedef struct {int k;} s_t;\n"
      "  C ca [2];\n"
      "  s_t s;\n"
      "  bit r;\n"
      "  initial r = (ca == s);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "comparison of non-equivalent aggregate types 'C' "
                            "and 's_t'",
                            7, "6.22.2"));
}

}  // namespace
