#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(AssocArrayAssignmentElaboration, IndexTypesAreComparedAsMatchingTypes) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int my_t;\n"
      "typedef my_t my2_t;\n"
      "class C;\n"
      "  typedef int idx_t;\n"
      "  typedef enum {A, B} e_t;\n"
      "endclass\n"
      "module top;\n"
      "  int a [my_t];\n"
      "  int b [int];\n"
      "  int c [C::idx_t];\n"
      "  int k [my2_t];\n"
      "  int u [int unsigned];\n"
      "  int en [C::e_t];\n"
      "  int e [bit signed [0:31]];\n"
      "  int w [bit signed [31:0]];\n"
      "  initial begin\n"
      "    int l [int];\n"
      "    int ls [string];\n"
      "    a = b;\n"
      "    c = b;\n"
      "    k = a;\n"
      "    w = b;\n"
      "    l = b;\n"
      "    u = b;\n"
      "    en = b;\n"
      "    e = b;\n"
      "    ls = b;\n"
      "  end\n"
      "endmodule\n",
      f);
  for (int line : {24, 25, 26, 27}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "associative array index type mismatch in "
                              "assignment",
                              line, "7.9.9"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 4u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(AssocArrayAssignmentElaboration, AnIndexTypedefChainOfAnyDepthIsItsType) {
  std::string src = "module top;\n  typedef int t0;\n";
  for (int i = 1; i <= 16; ++i) {
    src += std::format("  typedef t{} t{};\n", i - 1, i);
  }
  src +=
      "  int a [t16];\n"
      "  int b [int];\n"
      "  int c [byte];\n"
      "  initial begin\n"
      "    a = b;\n"
      "    a = c;\n"
      "  end\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array index type mismatch in "
                            "assignment",
                            24, "7.9.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(AssocArrayAssignmentElaboration,
     AnIndexTypeSelectedThroughATypedefOfAClassIsItsType) {
  const std::string kSrc =
      "class C; typedef int idx_t; endclass\n"
      "package p;\n"
      "  class PC; typedef int idx_t; endclass\n"
      "  typedef PC alias_t;\n"
      "endpackage\n"
      "package q; class Q; typedef int idx_t; endclass endpackage\n"
      "typedef C ualias_t;\n"
      "module top;\n"
      "  import p::*;\n"
      "  typedef C m_t;\n"
      "  typedef m_t m2_t;\n"
      "  int a1 [m_t::idx_t];\n"
      "  int a2 [m2_t::idx_t];\n"
      "  int a3 [alias_t::idx_t];\n"
      "  int a4 [p::alias_t::idx_t];\n"
      "  int a5 [ualias_t::idx_t];\n"
      "  int a6 [$unit::ualias_t::idx_t];\n"
      "  int a7 [q::Q::idx_t];\n"
      "  int b [int];\n"
      "  int s [string];\n"
      "  function void f();\n"
      "    int fl [alias_t::idx_t];\n"
      "    fl = b;\n"
      "    fl = s;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    int bl [m2_t::idx_t];\n"
      "    a1 = b; a2 = b; a3 = b; a4 = b; a5 = b; a6 = b;\n"
      "    a1 = a4; bl = a6; a7 = b;\n"
      "    a1 = s;\n"
      "    a4 = s;\n"
      "    bl = s;\n"
      "    a7 = s;\n"
      "  end\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  for (const int kLine : {24, 30, 31, 32, 33}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "associative array index type mismatch in "
                              "assignment",
                              kLine, "7.9.9"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 5u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(AssocArrayAssignmentElaboration,
     AnAssociativeAssignmentIsCheckedWhereverItStands) {
  const std::string kSrc =
      "package p;\n"
      "  int pa [int];\n"
      "  int pb [string];\n"
      "  int pc [int];\n"
      "  function void pf();\n"
      "    pa = pb;\n"
      "    pa = pc;\n"
      "  endfunction\n"
      "  int pd [int] = pb;\n"
      "  class PK;\n"
      "    int ka [int];\n"
      "    int kb [string];\n"
      "    function void f(); ka = kb; endfunction\n"
      "  endclass\n"
      "endpackage\n"
      "int ua [int];\n"
      "int ub [string];\n"
      "function void uf(); ua = ub; endfunction\n"
      "class UC;\n"
      "  int ca [int];\n"
      "  int cb [string];\n"
      "  int cc [int] = cb;\n"
      "  function void g(); ca = cb; endfunction\n"
      "  extern function void h();\n"
      "endclass\n"
      "function void UC::h(); ca = cb; endfunction\n"
      "class DC extends UC;\n"
      "  function void k(); ca = cb; endfunction\n"
      "endclass\n"
      "module top;\n"
      "  int a [int];\n"
      "  int b [string];\n"
      "  int c [int];\n"
      "  class MC;\n"
      "    int ma [int];\n"
      "    function void m();\n"
      "      ma = b;\n"
      "      ma = c;\n"
      "    endfunction\n"
      "  endclass\n"
      "  if (1) begin : gb\n"
      "    int ga [int];\n"
      "    int gs [string];\n"
      "    int c [string];\n"
      "    initial ga = gs;\n"
      "    initial a = b;\n"
      "    initial c = a;\n"
      "    initial ga = a;\n"
      "    function void gf(); ga = gs; endfunction\n"
      "  end\n"
      "  for (genvar i = 0; i < 1; i++) begin : lb\n"
      "    int la [int];\n"
      "    int ls [string];\n"
      "    initial la = ls;\n"
      "  end\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  for (const int kLine :
       {6, 9, 13, 18, 22, 23, 26, 28, 37, 45, 46, 47, 49, 54}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "associative array index type mismatch in "
                              "assignment",
                              kLine, "7.9.9"))
        << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 14u);
}

TEST(AssocArrayAssignmentElaboration, AssocAssignSameTypeOk) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa1[string];\n"
      "  int aa2[string];\n"
      "  assign aa1 = aa2;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArrayAssignmentElaboration, AssocAssignIndexTypeMismatchRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa1[string];\n"
      "  int aa2[int];\n"
      "  assign aa1 = aa2;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array index type mismatch in "
                            "assignment",
                            4, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignIntIndexOk) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa1[int];\n"
      "  int aa2[int];\n"
      "  assign aa1 = aa2;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArrayAssignmentElaboration, AssocAssignClassIndexSameTypeOk) {
  EXPECT_TRUE(
      ElabOk("module top;\n"
             "  class K;\n"
             "    int id;\n"
             "  endclass\n"
             "  int aa[K];\n"
             "  int bb[K];\n"
             "  assign aa = bb;\n"
             "endmodule\n"));
}

TEST(AssocArrayAssignmentElaboration,
     AssocAssignClassIndexDifferentTypeRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  class A;\n"
      "    int id;\n"
      "  endclass\n"
      "  class B;\n"
      "    int id;\n"
      "  endclass\n"
      "  int aa[A];\n"
      "  int bb[B];\n"
      "  assign aa = bb;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array index type mismatch in "
                            "assignment",
                            10, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignClassIndexMixedTypeRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  class K;\n"
      "    int id;\n"
      "  endclass\n"
      "  int aa[K];\n"
      "  int bb[int];\n"
      "  assign aa = bb;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array index type mismatch in "
                            "assignment",
                            7, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration,
     AClassIndexedArrayAssignedToAnIntIndexedOneIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  class K;\n"
      "    int id;\n"
      "  endclass\n"
      "  int aa[K];\n"
      "  int bb[int];\n"
      "  int cc[K];\n"
      "  initial begin\n"
      "    bb = aa;\n"
      "    cc = aa;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array index type mismatch in "
                            "assignment",
                            9, "7.9.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u) << ErrorsOf(f.diag.Diagnostics());
}

TEST(AssocArrayAssignmentElaboration, AssocAssignElementTypeMismatchRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa1[int];\n"
      "  logic [7:0] aa2[int];\n"
      "  assign aa1 = aa2;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array element type mismatch in assignment", 4,
                            "7.6"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignFromFixedRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa[int];\n"
      "  int fa[4];\n"
      "  initial aa = fa;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array cannot be assigned to or from a "
                            "non-associative array",
                            4, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignToFixedRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa[int];\n"
      "  int fa[4];\n"
      "  initial fa = aa;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array cannot be assigned to or from a "
                            "non-associative array",
                            4, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignFromDynamicRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa[int];\n"
      "  int da[];\n"
      "  initial aa = da;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array cannot be assigned to or from a "
                            "non-associative array",
                            4, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignToDynamicRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa[int];\n"
      "  int da[];\n"
      "  initial da = aa;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array cannot be assigned to or from a "
                            "non-associative array",
                            4, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignByteIndexOk) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa1[byte];\n"
      "  int aa2[byte];\n"
      "  assign aa1 = aa2;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArrayAssignmentElaboration,
     AssocAssignIntegralIndexMismatchRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa1[byte];\n"
      "  int aa2[longint];\n"
      "  assign aa1 = aa2;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array index type mismatch in "
                            "assignment",
                            4, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignWildcardIndexSameTypeOk) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa1[*];\n"
      "  int aa2[*];\n"
      "  assign aa1 = aa2;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArrayAssignmentElaboration, AssocAssignWildcardVsTypedRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa1[*];\n"
      "  int aa2[int];\n"
      "  assign aa1 = aa2;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array index type mismatch in "
                            "assignment",
                            4, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignFromQueueRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa[int];\n"
      "  int q[$];\n"
      "  initial aa = q;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array cannot be assigned to or from a "
                            "non-associative array",
                            4, "7.9.9"));
}

TEST(AssocArrayAssignmentElaboration, AssocAssignToQueueRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int aa[int];\n"
      "  int q[$];\n"
      "  initial q = aa;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "associative array cannot be assigned to or from a "
                            "non-associative array",
                            4, "7.9.9"));
}

struct GivenToPattern {
  std::string assignment;
  std::string message;
  std::string clause;
};

constexpr std::string_view kPatternDecls =
    "module t;\n"
    "  typedef byte U [2];\n"
    "  typedef byte A [int];\n"
    "  typedef A N;\n"
    "  typedef A R [2];\n"
    "  typedef struct { A m; byte n; } S;\n"
    "  byte aa [int], as [string], aw [*], ac [A_t];\n"
    "  A ta; N tn; R ra; S st;\n"
    "  U u, rows [string]; byte q [$];\n"
    "  A i0, i1;\n"
    "  byte a, b, c, d;\n"
    "  initial ";

std::string PatternSource(const std::string& assignment) {
  return std::format("typedef enum {{X, Y}} A_t;\n{}{};\nendmodule\n",
                     kPatternDecls, assignment);
}

TEST(AssocArrayAssignmentElaboration, APatternOnTheLeftTakesNoAssociative) {
  const std::string kGiven =
      "an associative array cannot be assigned to an assignment pattern";
  const std::string kTyped =
      "an assignment pattern on the left cannot have the type of an "
      "associative array";
  for (const GivenToPattern& given :
       std::vector<GivenToPattern>{{"'{a, b} = aa", kGiven, "7.9.9"},
                                   {"'{a, b} = as", kGiven, "7.9.9"},
                                   {"'{a, b} = aw", kGiven, "7.9.9"},
                                   {"'{a, b} = ac", kGiven, "7.9.9"},
                                   {"'{a, b} = ta", kGiven, "7.9.9"},
                                   {"'{a, b} = tn", kGiven, "7.9.9"},
                                   {"'{a, b} = ra[1]", kGiven, "7.9.9"},
                                   {"'{a, b} = st.m", kGiven, "7.9.9"},
                                   {"'{a, b} <= aa", kGiven, "7.9.9"},
                                   {"U'{a, b} = aa", kGiven, "7.9.9"},
                                   {"U'{a, b} <= ta", kGiven, "7.9.9"},
                                   {"'{'{a, b}, i1} = ra", kGiven, "7.9.9"},
                                   {"'{U'{a, b}, i1} = ra", kGiven, "7.9.9"},
                                   {"R'{'{a, b}, i1} = ra", kGiven, "7.9.9"},
                                   {"S'{'{a, b}, c} = st", kGiven, "7.9.9"},
                                   {"A'{a, b} = aa", kTyped, "10.9"},
                                   {"N'{a, b} = aa", kTyped, "10.9"},
                                   {"A'{a, b} <= aa", kTyped, "10.9"},
                                   {"A'{a, b} = '{1: 2, 3: 4}", kTyped, "10.9"},
                                   {"'{A'{a, b}, i1} = ra", kTyped, "10.9"}}) {
    ElabFixture f;
    ElaborateSrc(PatternSource(given.assignment), f);
    const auto& diags = f.diag.Diagnostics();
    EXPECT_TRUE(ReportedError(diags, given.message, 13, given.clause))
        << given.assignment << '\n'
        << ErrorsOf(diags);
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << given.assignment << '\n'
                                       << ErrorsOf(diags);
  }
}

TEST(AssocArrayAssignmentElaboration, APatternOnTheLeftTakesOtherArrays) {
  for (const std::string& assignment : std::vector<std::string>{
           "'{a, b} = u", "U'{a, b} = u", "'{a, b} = q", "'{a, b} <= u",
           "'{a, b} = rows[\"x\"]", "U'{a, b} = rows[\"x\"]", "'{i0, i1} = ra",
           "R'{i0, i1} = ra", "S'{i0, c} = st"}) {
    ElabFixture f;
    ElaborateSrc(PatternSource(assignment), f);
    EXPECT_FALSE(f.diag.HasErrors()) << assignment << '\n'
                                     << ErrorsOf(f.diag.Diagnostics());
  }
}

}  // namespace
