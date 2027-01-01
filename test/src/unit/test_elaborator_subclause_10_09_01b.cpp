#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ArrayPatternElaboration, TypedPatternCountedAgainstItsPrefixType) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef logic [3:0] nib_t;\n"
      "  typedef int pair_t [2];\n"
      "  logic [15:0] x;\n"
      "  nib_t n;\n"
      "  int p [2];\n"
      "  assign x = type(x)'{8'd1, 8'd2};\n"
      "  initial n = nib_t'{1'b1, 1'b0};\n"
      "  initial p = pair_t'{1, 2, 3};\n"
      "  logic [23:0] y = type(logic [2:0][7:0])'{8'd1, 8'd2};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 16",
                            7, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 4",
                            8, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 3 elements, but array "
                            "dimension requires 2",
                            9, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 3",
                            10, "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(ArrayPatternElaboration, TypedPatternCountedOutsideAssignmentLikeContext) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef logic [1:0][7:0] w_t;\n"
      "  logic [15:0] r;\n"
      "  function automatic logic [15:0] f();\n"
      "    return w_t'{8'd1, 8'd2, 8'd3};\n"
      "  endfunction\n"
      "  initial r = w_t'{8'd1, 8'd2} + w_t'{8'd3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 3 elements, but array "
                            "dimension requires 2",
                            5, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 1 elements, but array "
                            "dimension requires 2",
                            7, "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ArrayPatternElaboration, TypedPatternMatchingItsPrefixTypeOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  typedef logic [3:0] nib_t;\n"
             "  typedef int pair_t [2];\n"
             "  logic [1:0][7:0] x;\n"
             "  nib_t n;\n"
             "  int p [2];\n"
             "  logic [3:0] h;\n"
             "  parameter logic [1:0] P = 2'b01;\n"
             "  assign x = type(x)'{8'd1, 8'd2};\n"
             "  initial h = type(P)'{1'b1, 1'b0};\n"
             "  initial n = nib_t'{4{1'b1}};\n"
             "  initial p = pair_t'{1, 2};\n"
             "  initial begin\n"
             "    logic [1:0] h;\n"
             "    h = type(h)'{1'b1, 1'b0};\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, TypedPatternWithPackageScopedPrefixCounted) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  typedef logic [3:0] T;\n"
      "  typedef int A [3];\n"
      "endpackage\n"
      "module m;\n"
      "  logic [3:0] y;\n"
      "  int a [3];\n"
      "  initial y = p::T'{1'b1, 1'b0};\n"
      "  initial a = p::A'{1, 2};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 4",
                            8, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 3",
                            9, "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ArrayPatternElaboration, PackageScopedPrefixIsNoVariableOfThatName) {
  EXPECT_TRUE(
      ElabOk("package p;\n"
             "  typedef logic [1:0] T;\n"
             "endpackage\n"
             "module m;\n"
             "  logic [3:0] p;\n"
             "  logic [1:0] y;\n"
             "  initial y = p::T'{1'b1, 1'b0};\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, TypedPatternThroughTypedefChainCounted) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int a_t [3];\n"
      "  typedef a_t b_t;\n"
      "  typedef b_t c_t;\n"
      "  int v [3];\n"
      "  initial v = b_t'{1, 2};\n"
      "  initial v = c_t'{1, 2, 3, 4};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 3",
                            6, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 4 elements, but array "
                            "dimension requires 3",
                            7, "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ArrayPatternElaboration, TypeReferenceToBlockOrFormalCounted) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic [1:0] x;\n"
      "  initial begin\n"
      "    logic [3:0] x;\n"
      "    x = type(x)'{1'b1, 1'b0};\n"
      "  end\n"
      "  function automatic logic [3:0] f(input logic [3:0] a);\n"
      "    return type(a)'{1'b1, 1'b0, 1'b1};\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 4",
                            5, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 3 elements, but array "
                            "dimension requires 4",
                            8, "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ArrayPatternElaboration, ResolvedPrefixTypesMatchingOk) {
  EXPECT_TRUE(
      ElabOk("package p;\n"
             "  typedef logic [3:0] T;\n"
             "  typedef int A [3];\n"
             "endpackage\n"
             "module m;\n"
             "  typedef int a_t [3];\n"
             "  typedef a_t b_t;\n"
             "  logic [3:0] y;\n"
             "  int v [3];\n"
             "  initial y = p::T'{1'b1, 1'b0, 1'b1, 1'b0};\n"
             "  initial v = p::A'{1, 2, 3};\n"
             "  initial v = b_t'{1, 2, 3};\n"
             "  function automatic logic [3:0] f(input logic [3:0] a);\n"
             "    return type(a)'{4{1'b1}};\n"
             "  endfunction\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, TypeReferenceToArrayTypedefCounted) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  typedef int A [3];\n"
      "endpackage\n"
      "module m;\n"
      "  typedef int a_t [3];\n"
      "  int v [3];\n"
      "  initial v = type(a_t)'{1, 2};\n"
      "  initial v = type(p::A)'{1, 2, 3, 4};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 3",
                            7, "10.9.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 4 elements, but array "
                            "dimension requires 3",
                            8, "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ArrayPatternElaboration, TypeReferenceToTypedefMatchingOk) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  typedef logic [3:0] T;\n"
             "endclass\n"
             "module m;\n"
             "  typedef logic [3:0] nib_t;\n"
             "  typedef int a_t [3];\n"
             "  int v [3];\n"
             "  logic [1:0][3:0] w;\n"
             "  logic [3:0] y;\n"
             "  initial v = type(a_t)'{1, 2, 3};\n"
             "  initial w = type(nib_t [1:0])'{4'h1, 4'h2};\n"
             "  initial y = type(C::T)'{4{1'b1}};\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, TypedPatternWithClassScopedPrefixCounted) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  typedef int A [3];\n"
      "endclass\n"
      "module m;\n"
      "  int v [3];\n"
      "  initial v = C::A'{1, 2};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 2 elements, but array "
                            "dimension requires 3",
                            6, "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ArrayPatternElaboration, TypedPatternWithClassScopedPrefixMatchingOk) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  typedef int A [3];\n"
             "endclass\n"
             "module m;\n"
             "  int v [3];\n"
             "  initial v = C::A'{1, 2, 3};\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, ArrayItemForAnElementOfArrayTypeIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int a_t [2];\n"
      "  a_t q [$]; a_t f2 [2]; a_t b, c;\n"
      "  a_t dyn []; a_t aa [int];\n"
      "  int f [2][2];\n"
      "  a_t d [2] = '{b, c};\n"
      "  initial begin\n"
      "    q = '{b, c};\n"
      "    f2 = '{b, c};\n"
      "    f2 = '{2{c}};\n"
      "    dyn = '{b, c};\n"
      "    aa = '{0: b, default: c};\n"
      "    f = '{b, c};\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayPatternElaboration,
     AnArrayItemUnlikeTheTargetsArrayElementIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int a_t [2];\n"
      "  typedef int a3_t [3];\n"
      "  a_t q [$]; a_t f2 [2]; a_t b;\n"
      "  a3_t w; byte e [2]; int i;\n"
      "  int f [2][2]; int g [2];\n"
      "  a_t d [2] = '{w, b};\n"
      "  int h [2][2] = '{w, b};\n"
      "  initial begin\n"
      "    q = '{b, w};\n"
      "    f2 = '{e, b};\n"
      "    f = '{b, w};\n"
      "    g = '{b, i};\n"
      "    q = '{b, b};\n"
      "    f = '{b, b};\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "does not match the element type of the target array",
                 {7, 8, 10, 11, 12}, "10.9.1");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "array-typed identifier in assignment pattern targeting "
                 "unpacked array",
                 {13}, "10.9.1");
  ExpectNoErrorOn(f.diag.Diagnostics(), {14, 15});
}

TEST(ArrayPatternElaboration, DISABLED_TypeParameterPatternItemCountChecked) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int pair_t [2];\n"
      "module t #(parameter type T = pair_t);\n"
      "  int x [2];\n"
      "  initial x = T'{1, 2, 3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern has 3 elements, but array "
                            "dimension requires 2",
                            4, "10.9.1"));
}

TEST(ArrayPatternElaboration, TypeParameterPatternOfTheRightCountAccepted) {
  EXPECT_TRUE(
      ElabOk("typedef int pair_t [2];\n"
             "module t #(parameter type T = pair_t);\n"
             "  int x [2];\n"
             "  initial x = T'{1, 2};\n"
             "endmodule\n"));
}

TEST(ArrayPatternElaboration, AScopedTypeKeyCoversTheElementsOfItsType) {
  ElabFixture f;
  ElaborateSrc(
      "package pk;\n"
      "  typedef int word_t;\n"
      "  typedef byte tiny_t;\n"
      "endpackage\n"
      "typedef int uword_t;\n"
      "class C;\n"
      "  typedef int cword_t;\n"
      "endclass\n"
      "module t;\n"
      "  typedef byte uword_t;\n"
      "  int a [2] = '{pk::word_t: 5};\n"
      "  int b [2] = '{$unit::uword_t: 6};\n"
      "  int c [2] = '{C::cword_t: 7};\n"
      "  int d [2] = '{pk::tiny_t: 5};\n"
      "  int e [2] = '{uword_t: 5};\n"
      "  int g [2] = '{0: 1, pk::word_t: 2, pk::word_t: 3};\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  ExpectErrorsOn(diags, "keyed array pattern does not cover all elements",
                 {14, 15}, "10.9.1");
  ExpectNoErrorOn(diags, {11, 12, 13, 16});
}

constexpr std::string_view kNestedPrefixHead =
    "package base;\n"
    "  localparam int len = 3;\n"
    "  typedef int row_t [3];\n"
    "endpackage\n"
    "package other;\n"
    "  typedef int row_t [2];\n"
    "endpackage\n"
    "package aux;\n"
    "  localparam int unused = 0;\n"
    "endpackage\n"
    "module m;\n"
    "  typedef int row_t [2];\n"
    "  typedef logic [3:0] nib_t;\n";

struct NestedPrefix {
  std::string_view types;
  std::string_view prefix;
  std::string_view target;
  std::string_view matching;
  std::string_view short_by_one;
  std::string_view report;
};

constexpr std::string_view kTwoForThree =
    "assignment pattern has 2 elements, but array dimension requires 3";
constexpr std::string_view kOneForTwo =
    "assignment pattern has 1 elements, but array dimension requires 2";

constexpr NestedPrefix kNestedPrefixes[] = {
    {"typedef int row_t [3];\n", "row_t", "int a [3];\n", "'{7, 8, 9}",
     "'{7, 8}", kTwoForThree},
    {"import base::*;\n", "row_t", "int a [3];\n", "'{7, 8, 9}", "'{7, 8}",
     kTwoForThree},
    {"import base::row_t;\n", "row_t", "int a [3];\n", "'{7, 8, 9}", "'{7, 8}",
     kTwoForThree},
    {"import base::row_t;\n", "type(row_t)", "int a [3];\n", "'{7, 8, 9}",
     "'{7, 8}", kTwoForThree},
    {"import base::*;\ntypedef row_t grid_t;\n", "grid_t", "int a [3];\n",
     "'{7, 8, 9}", "'{7, 8}", kTwoForThree},
    {"typedef base::row_t grid_t;\n", "grid_t", "int a [3];\n", "'{7, 8, 9}",
     "'{7, 8}", kTwoForThree},
    {"typedef int row_t [3];\nimport other::*;\n", "row_t", "int a [3];\n",
     "'{7, 8, 9}", "'{7, 8}", kTwoForThree},
    {"typedef int cell_t;\nimport base::len;\nimport aux::*;\n"
     "import base::*;\n",
     "row_t", "int a [3];\n", "'{7, 8, 9}", "'{7, 8}", kTwoForThree},
    {"import base::*;\ntypedef row_t two_t [2];\n", "two_t", "int a [2][3];\n",
     "'{'{1, 2, 3}, '{4, 5, 6}}", "'{'{1, 2, 3}}", kOneForTwo},
    {"typedef nib_t [1:0] pair_t;\n", "pair_t", "logic [1:0][3:0] a;\n",
     "'{4'h1, 4'h2}", "'{4'h1}", kOneForTwo},
};

std::vector<std::string> NestedPrefixSources(const NestedPrefix& prefix,
                                             std::string_view pattern) {
  const std::string kHead(kNestedPrefixHead);
  const std::string kTypes(prefix.types);
  const std::string kTarget(prefix.target);
  const std::string kUse =
      "a = " + std::string(prefix.prefix) + std::string(pattern) + ";\n";
  const std::string kBody = kTypes + kTarget + kUse;
  return {
      kHead + "function automatic void f();\n" + kBody +
          "endfunction\nendmodule\n",
      kHead + "task automatic tk();\n" + kBody + "endtask\nendmodule\n",
      kHead + "initial begin : b\n" + kBody + "end\nendmodule\n",
      kHead + "initial begin\n" + kBody + "end\nendmodule\n",
      kHead + "initial fork\n" + kBody + "join\nendmodule\n",
      kHead + "function automatic void f();\nimport other::*;\n" + kTarget +
          "begin\n" + kTypes + kUse + "end\nendfunction\nendmodule\n",
      kHead + "function automatic void f();\n" + kTypes + kTarget +
          "begin\nimport aux::*;\n" + kUse + "end\nendfunction\nendmodule\n",
  };
}

TEST(ArrayPatternElaboration,
     TypedPatternInANestedScopeCountedAgainstTheTypeTheScopeGives) {
  for (const NestedPrefix& prefix : kNestedPrefixes) {
    for (const std::string& src :
         NestedPrefixSources(prefix, prefix.short_by_one)) {
      ElabFixture f;
      ElaborateSrc(src, f);
      EXPECT_TRUE(
          ReportedError(f.diag.Diagnostics(), prefix.report,
                        LineHolding(src, std::string(prefix.prefix) +
                                             std::string(prefix.short_by_one)),
                        "10.9.1"))
          << src;
    }
  }
}

TEST(ArrayPatternElaboration,
     TypedPatternInANestedScopeMatchingTheTypeTheScopeGivesOk) {
  for (const NestedPrefix& prefix : kNestedPrefixes) {
    for (const std::string& src : NestedPrefixSources(prefix, prefix.matching))
      EXPECT_TRUE(ElabOk(src)) << src;
  }
}

TEST(ArrayPatternElaboration, AnEnumerationsOwnDimensionSetsTheCount) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef enum logic [7:0] {none, one} [1:0] marks;
  marks a = '{one, none, one};
  marks b = '{one};
  marks c;
  initial begin
    c = '{one, none, one};
    c = '{one};
    c = '{one, none};
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "assignment pattern has 3 elements, but array dimension requires 2", 3,
      "10.9.1"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "assignment pattern has 1 elements, but array dimension requires 2", 4,
      "10.9.1"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "assignment pattern has 3 elements, but array dimension requires 2", 7,
      "10.9.1"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "assignment pattern has 1 elements, but array dimension requires 2", 8,
      "10.9.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

}  // namespace
