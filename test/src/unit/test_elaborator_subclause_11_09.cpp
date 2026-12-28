#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ExpressionElaboration, TaggedExpressionAssignedToIntReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int y;\n"
      "  initial begin\n"
      "    automatic int x;\n"
      "    x = tagged Valid 42;\n"
      "    y = tagged Valid 42;\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {5u, 6u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "tagged union expression in a context whose "
                              "type is not a tagged union",
                              line, "11.9"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ExpressionElaboration, TaggedUnionVoidMemberElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { void Invalid; int Valid; } VInt;\n"
      "  VInt u;\n"
      "  initial begin\n"
      "    u = tagged Invalid;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ExpressionElaboration, TaggedUnionMemberAccessElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { int A; int B; } U;\n"
      "  U u;\n"
      "  int result;\n"
      "  initial begin\n"
      "    u = tagged A 10;\n"
      "    result = u.A;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ExpressionElaboration, TaggedUnionUnknownMemberRejected) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { int A; int B; } U;\n"
      "  U u;\n"
      "  initial begin\n"
      "    u = tagged Bogus 7;\n"
      "  end\n"
      "endmodule\n",
      f);
  (void)design;
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "tagged union 'U' has no member named 'Bogus'", 5,
                            "11.9"));
}

TEST(ExpressionElaboration, TaggedUnionInitializerKnownMemberAccepted) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { int A; int B; } U;\n"
      "  U u = tagged A 7;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ExpressionElaboration, TaggedUnionInitializerUnknownMemberRejected) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { int A; int B; } U;\n"
      "  U u = tagged Bogus 7;\n"
      "endmodule\n",
      f);
  (void)design;
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "tagged union 'U' has no member named 'Bogus'", 3,
                            "11.9"));
}

TEST(ExpressionElaboration, NestedTaggedUnionElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef union tagged {\n"
      "    int A;\n"
      "    int B;\n"
      "  } Inner;\n"
      "  typedef union tagged {\n"
      "    Inner X;\n"
      "    int Y;\n"
      "  } Outer;\n"
      "  Outer o;\n"
      "  initial begin\n"
      "    o = tagged X (tagged A 5);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ExpressionElaboration, TaggedMemberNameCheckedInEveryContext) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { void Invalid; int Valid; } VInt;\n"
      "  VInt u, v;\n"
      "  bit c;\n"
      "  initial u = VInt'(tagged Bogus 1);\n"
      "  initial u = c ? tagged Bogus 1 : tagged Invalid;\n"
      "  assign v = tagged Bogus 2;\n"
      "  function VInt f(); return tagged Bogus 3; endfunction\n"
      "  function void g(VInt a, int b[2]); endfunction\n"
      "  initial g(tagged Bogus 4, '{1, 2});\n"
      "  function void h(VInt a, VInt b = v); endfunction\n"
      "  initial h(.a(tagged Bogus 5));\n"
      "endmodule\n",
      f);
  for (uint32_t line : {5u, 6u, 7u, 8u, 10u, 12u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "tagged union 'VInt' has no member named 'Bogus'",
                              line, "11.9"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 6u);
}

TEST(ExpressionElaboration,
     DISABLED_TaggedMemberNameCheckedWhereAPartOrAPatternGivesTheType) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef union tagged { int i; } U;\n"
      "  typedef struct { U a; } S;\n"
      "  class C;\n"
      "    U p;\n"
      "  endclass\n"
      "  S v;\n"
      "  U w [2];\n"
      "  U q [$];\n"
      "  C c = new;\n"
      "  initial v.a = tagged j 3;\n"
      "  initial v = '{tagged j 3};\n"
      "  initial v = '{a: tagged j 3};\n"
      "  initial w[0] = tagged j 3;\n"
      "  initial w = '{tagged j 3, tagged i 1};\n"
      "  initial q.push_back(tagged j 3);\n"
      "  initial c.p = tagged j 3;\n"
      "endmodule\n",
      f);
  for (uint32_t line : {11u, 12u, 13u, 14u, 15u, 16u, 17u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "tagged union 'U' has no member named 'j'", line,
                              "11.9"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 7u);
}

TEST(ExpressionElaboration,
     DISABLED_TaggedMemberNameCheckedInAGenerateBlockAndAClass) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef union tagged { int i; } U;\n"
      "  if (1) begin : g\n"
      "    U u;\n"
      "    initial begin\n"
      "      u = tagged j 3;\n"
      "    end\n"
      "  end\n"
      "  class C;\n"
      "    function void f(); U l; l = tagged j 3; endfunction\n"
      "  endclass\n"
      "endmodule\n",
      f);
  for (uint32_t line : {6u, 10u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "tagged union 'U' has no member named 'j'", line,
                              "11.9"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ExpressionElaboration,
     DISABLED_TaggedMemberNameCheckedAgainstTheBlocksOwnType) {
  ElabFixture own;
  ElaborateSrc(
      "module top;\n"
      "  initial begin\n"
      "    typedef union tagged { int a; } Z;\n"
      "    Z v;\n"
      "    v = tagged j 3;\n"
      "  end\n"
      "endmodule\n",
      own);
  EXPECT_TRUE(ReportedError(own.diag.Diagnostics(),
                            "tagged union 'Z' has no member named 'j'", 5,
                            "11.9"));
  EXPECT_EQ(own.diag.ErrorCount(), 1u);

  ElabFixture hides;
  ElaborateSrc(
      "module top;\n"
      "  typedef union tagged { int i; } T;\n"
      "  initial begin\n"
      "    typedef union tagged { int a; } T;\n"
      "    T v;\n"
      "    v = tagged a 3;\n"
      "  end\n"
      "endmodule\n",
      hides);
  EXPECT_FALSE(hides.has_errors);

  ElabFixture nested;
  ElaborateSrc(
      "module top;\n"
      "  typedef union tagged { int i; } T;\n"
      "  initial begin\n"
      "    typedef union tagged { T a; int k; } T;\n"
      "    T v;\n"
      "    v = tagged a (tagged j 3);\n"
      "  end\n"
      "endmodule\n",
      nested);
  EXPECT_TRUE(ReportedError(nested.diag.Diagnostics(),
                            "tagged union 'T' has no member named 'j'", 6,
                            "11.9"));
  EXPECT_EQ(nested.diag.ErrorCount(), 1u);
}

TEST(ExpressionElaboration, TaggedMemberValueCheckedAgainstMemberType) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct { int a, b; } pair_t;\n"
      "  typedef union tagged { void None; pair_t Add; int I; } U;\n"
      "  U u;\n"
      "  initial u = tagged Add 5;\n"
      "  initial u = tagged Add '{1, 2};\n"
      "  initial u = tagged None 1;\n"
      "  initial u = tagged I 7;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "value of tagged member 'Add' is not assignment "
                            "compatible with its type",
                            5, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "void member 'None' of a tagged union takes no "
                            "value",
                            7, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ExpressionElaboration, InlineAndNestedTaggedUnionTypesChecked) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { int A; int B; } Inner;\n"
      "  typedef union tagged {\n"
      "    struct { int p; } S;\n"
      "    Inner X;\n"
      "    int Arr [2];\n"
      "  } Outer;\n"
      "  Outer o;\n"
      "  union tagged { void A; int B; } w;\n"
      "  initial o = tagged S 1;\n"
      "  initial o = tagged X (tagged Bogus 5);\n"
      "  initial o = tagged Arr '{1, 2};\n"
      "  initial w = tagged C 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "value of tagged member 'S' is not assignment "
                            "compatible with its type",
                            10, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "tagged union 'Inner' has no member named 'Bogus'",
                            11, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "tagged union has no member named 'C'", 13,
                            "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(ExpressionElaboration, TaggedExpressionAssignedToUntaggedUnionReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef union { int a; real r; } UU;\n"
      "  UU w;\n"
      "  initial w = tagged a 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "tagged union expression in a context whose type "
                            "is not a tagged union",
                            4, "11.9"));
}

TEST(ExpressionElaboration, TaggedExpressionInUnknownContextNotJudged) {
  ElabFixture f;
  ElaborateSrc(
      "typedef union tagged { int A; } U;\n"
      "function automatic int f(U a); return 0; endfunction\n"
      "module m(output int o);\n"
      "  class C; function void f(U a); endfunction endclass\n"
      "  function automatic int f(int a); return a; endfunction\n"
      "  U arr [2];\n"
      "  C h;\n"
      "  int i;\n"
      "  int n = int'(4);\n"
      "  int k = 4'(i);\n"
      "  initial arr[0] = tagged Bogus 1;\n"
      "  initial arr = '{tagged Bogus 1, tagged A 2};\n"
      "  initial o = tagged Bogus 1;\n"
      "  initial h = tagged Bogus 1;\n"
      "  initial h.f(tagged A 1);\n"
      "  initial i = $unit::f(tagged A 1);\n"
      "endmodule\n",
      f);
  for (const auto& d : f.diag.Diagnostics()) {
    EXPECT_EQ(d.message.find("tagged union"), std::string::npos) << d.message;
  }
}

TEST(ExpressionElaboration, TaggedMemberVariableValueCheckedAgainstMemberType) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct { int a, b; } pair_t;\n"
      "  typedef struct { real r; } other_t;\n"
      "  typedef union tagged { void None; pair_t Add; int I; } U;\n"
      "  U u;\n"
      "  other_t o;\n"
      "  pair_t p;\n"
      "  int i;\n"
      "  initial u = tagged Add o;\n"
      "  initial u = tagged I p;\n"
      "  initial u = tagged Add p;\n"
      "  initial u = tagged I i;\n"
      "  initial u = tagged I (i + 1);\n"
      "endmodule\n",
      f);
  for (uint32_t line : {9u, 10u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "is not assignment compatible with its type",
                              line, "11.9"));
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ExpressionElaboration,
     DISABLED_TaggedExpressionWithNoTypeFromItsContextReported) {
  ElabFixture f;
  ElaborateSrc(
      "typedef union tagged { int A; void B; } U;\n"
      "module m;\n"
      "  U u;\n"
      "  int i;\n"
      "  logic [63:0] c;\n"
      "  parameter P = tagged A 1;\n"
      "  initial begin\n"
      "    $display(\"%p\", tagged A 1);\n"
      "    i = $bits(tagged B);\n"
      "    i = (tagged A 1) + 2;\n"
      "    c = {tagged A 1};\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parameter 'P' value is not a constant expression",
                            6, "6.20.2"));
  for (const int kLine : {8, 9, 10, 11}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "the type of a tagged union expression shall be "
                              "known from its context",
                              kLine, "11.9"))
        << kLine;
  }
}

TEST(ExpressionElaboration, TaggedExpressionWhoseContextGivesItsTypeAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "typedef union tagged { int A; void B; } U;\n"
      "typedef union tagged { U In; int N; } W;\n"
      "function automatic U mk(); return tagged A 5; endfunction\n"
      "function automatic int g(U a); return 0; endfunction\n"
      "class C; U p = tagged B; endclass\n"
      "module m;\n"
      "  U u = tagged A 1;\n"
      "  W w;\n"
      "  int i;\n"
      "  bit s;\n"
      "  localparam int P = 1;\n"
      "  initial begin\n"
      "    u = U'(tagged A 3);\n"
      "    u = (tagged A 4);\n"
      "    u = s ? tagged A 6 : tagged B;\n"
      "    w = tagged In (tagged B);\n"
      "    i = g(tagged A 7);\n"
      "    i = $bits(U'(tagged B));\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
