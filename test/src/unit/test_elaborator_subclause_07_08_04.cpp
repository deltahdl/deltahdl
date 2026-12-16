#include <gtest/gtest.h>

#include <cstdint>
#include <span>
#include <string>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_assoc_index_places.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(IntegralIndexAssocArrayElaboration, AssocArrayByteIndexWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int map[byte];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  ASSERT_FALSE(design->top_modules.empty());
  auto& vars = design->top_modules[0]->variables;
  ASSERT_FALSE(vars.empty());
  EXPECT_TRUE(vars[0].is_assoc);
  EXPECT_EQ(vars[0].assoc_index_width, 8u);
}

TEST(IntegralIndexAssocArrayElaboration, AssocArrayIntIndexWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  ASSERT_FALSE(design->top_modules.empty());
  auto& vars = design->top_modules[0]->variables;
  ASSERT_FALSE(vars.empty());
  EXPECT_TRUE(vars[0].is_assoc);
  EXPECT_EQ(vars[0].assoc_index_width, 32u);
}

TEST(IntegralIndexAssocArrayElaboration, AssocArrayShortintIndexWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int map[shortint];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto& vars = design->top_modules[0]->variables;
  ASSERT_FALSE(vars.empty());
  EXPECT_TRUE(vars[0].is_assoc);
  EXPECT_EQ(vars[0].assoc_index_width, 16u);
}

TEST(IntegralIndexAssocArrayElaboration, AssocArrayLongintIndexWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int map[longint];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto& vars = design->top_modules[0]->variables;
  ASSERT_FALSE(vars.empty());
  EXPECT_TRUE(vars[0].is_assoc);
  EXPECT_EQ(vars[0].assoc_index_width, 64u);
}

TEST(IntegralIndexAssocArrayElaboration, AssocArrayIntegerIndexWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int map[integer];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto& vars = design->top_modules[0]->variables;
  ASSERT_FALSE(vars.empty());
  EXPECT_TRUE(vars[0].is_assoc);
  EXPECT_EQ(vars[0].assoc_index_width, 32u);
}

TEST(IntegralIndexAssocArrayElaboration, NotStringIndex) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto& v = design->top_modules[0]->variables[0];
  EXPECT_FALSE(v.is_string_index);
  EXPECT_FALSE(v.is_wildcard_index);
}

TEST(IntegralIndexAssocArrayElaboration, BuiltinIntIndexIsSigned) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto& v = design->top_modules[0]->variables[0];
  EXPECT_TRUE(v.is_assoc);
  EXPECT_TRUE(v.is_index_signed);
}

TEST(IntegralIndexAssocArrayElaboration, UnsignedTypedefIndex) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  typedef bit [4:1] UNibble;\n"
      "  int map[UNibble];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto& v = design->top_modules[0]->variables[0];
  EXPECT_TRUE(v.is_assoc);
  EXPECT_EQ(v.assoc_index_width, 4u);
  EXPECT_FALSE(v.is_index_signed);
}

TEST(IntegralIndexAssocArrayElaboration, SignedTypedefIndex) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  typedef bit signed [4:1] SNibble;\n"
      "  int map[SNibble];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  auto& v = design->top_modules[0]->variables[0];
  EXPECT_TRUE(v.is_assoc);
  EXPECT_EQ(v.assoc_index_width, 4u);
  EXPECT_TRUE(v.is_index_signed);
}

TEST(IntegralIndexAssocArrayElaboration, RealIndexExprIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  initial map[r] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            4, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration, ShortrealIndexExprIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  shortreal s;\n"
      "  initial map[s] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            4, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration, IntegerIndexExprLegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  initial map[5] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(IntegralIndexAssocArrayElaboration, RealLiteralIndexIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  initial map[3.7] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            3, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration, RealIndexInReadPositionIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  int x;\n"
      "  initial x = map[r];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            5, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration, ExplicitRealCastIndexLegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  initial map[int'(r)] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(IntegralIndexAssocArrayElaboration, InlinePackedDimensionIndexWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int aa[bit[3:0]];\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  ASSERT_FALSE(design->top_modules.empty());
  auto& vars = design->top_modules[0]->variables;
  ASSERT_FALSE(vars.empty());
  EXPECT_TRUE(vars[0].is_assoc);
  EXPECT_EQ(vars[0].assoc_index_width, 4u);
  EXPECT_FALSE(vars[0].is_index_signed);
}

TEST(IntegralIndexAssocArrayElaboration, RealIndexInAForkArmIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  int x;\n"
      "  initial begin\n"
      "    fork\n"
      "      x = map[r];\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            7, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration,
     RealIndexInAnAssertionPassStatementIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  int x;\n"
      "  logic ok;\n"
      "  initial assert (ok) x = map[r];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            6, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration,
     RealIndexInAnAssertionFailStatementIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  int x;\n"
      "  logic ok;\n"
      "  initial assert (ok) else x = map[r];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            6, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration, RealIndexInARandcaseItemIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  int x;\n"
      "  initial randcase 1: x = map[r]; endcase\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            5, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration,
     RealIndexInARandsequenceCodeBlockIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  int x;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { x = map[r]; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            7, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration,
     RealIndexInAForLoopInitializationIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  int x;\n"
      "  int i;\n"
      "  initial for (x = map[r]; i < 1; i = i + 1) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            6, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration, RealIndexInAForLoopStepIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int map[int];\n"
      "  real r;\n"
      "  int x;\n"
      "  int i;\n"
      "  initial for (i = 0; i < 1; x = map[r]) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'map'",
                            6, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration, RealIndexExpressionRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int n [int];\n"
      "  int a[2];\n"
      "  real r;\n"
      "  initial begin\n"
      "    n[r + 1.0] = 1;\n"
      "    n[a[0]] = 1;\n"
      "    n[new] = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'n'",
                            6, "7.8.4"));
}

TEST(IntegralIndexAssocArrayElaboration, RealSelectCastAndCallRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  int n [int];\n"
      "  real ra [2];\n"
      "  real r;\n"
      "  function real g(); return 1.0; endfunction\n"
      "  function void vf(); endfunction\n"
      "  initial begin\n"
      "    n[ra[0]] = 1;\n"
      "    n[real'(1)] = 1;\n"
      "    n[g()] = 1;\n"
      "    n[int'(r)] = 1;\n"
      "    n[vf()] = 1;\n"
      "    n[nofunc()] = 1;\n"
      "    n[r[0]] = 1;\n"
      "    n[-nofunc()] = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const char* const kReport =
      "real or shortreal index is not allowed on integral-indexed associative "
      "array 'n'";
  for (uint32_t line = 8; line <= 10; ++line) {
    EXPECT_TRUE(ReportedError(diags, kReport, line, "7.8.4"));
  }
  for (uint32_t line = 11; line <= 15; ++line) {
    EXPECT_FALSE(ReportedError(diags, kReport, line, "7.8.4"));
  }
  EXPECT_TRUE(ReportedError(diags, "bit-select of a real variable is illegal",
                            14, "6.12"));
}

constexpr const char* kIntegralPrelude = "typedef bit [7:0] u8_t;\n";

constexpr const char* kIntegralPlaces =
    "module top;\n"
    "  int s[{I}];\n"
    "  int n;\n"
    "  real r;\n"
    "  shortreal sr;\n"
    "  string t;\n"
    "  logic clk;\n"
    "  function void f(); s[{K}] = 1; endfunction  // @01\n"
    "  task tk(); s[{K}] = 2; endtask  // @02\n"
    "  if (1) begin : g1\n"
    "    initial s[{K}] = 3;  // @03\n"
    "  end else begin : g2\n"
    "    initial s[{K}] = 4;  // @04\n"
    "  end\n"
    "  for (genvar gi = 0; gi < 1; gi++) begin : g3\n"
    "    initial s[{K}] = 5;  // @05\n"
    "  end\n"
    "  case (1)\n"
    "    1: begin : g4\n"
    "      initial s[{K}] = 6;  // @06\n"
    "    end\n"
    "  endcase\n"
    "  initial begin\n"
    "    $display(s[{K}]);  // @07\n"
    "    case (n) s[{K}]: n = 1; endcase  // @08\n"
    "    while (s[{K}] == 9) n = 2;  // @09\n"
    "    begin automatic int x = s[{K}]; end  // @10\n"
    "  end\n"
    "  assert property (@(posedge clk) s[{K}] == 1);  // @11\n"
    "  property p1; @(posedge clk) s[{K}] == 3; endproperty  // @12\n"
    "  sequence q1; s[{K}] == 4; endsequence  // @13\n"
    "  covergroup cg @(posedge clk); coverpoint s[{K}]; endgroup  // @14\n"
    "  let l1 = s[{K}];  // @15\n"
    "  wire [31:0] nw = s[{K}];  // @16\n"
    "  int vi = s[{K}];  // @17\n"
    "endmodule\n";

constexpr const char* kIntegralNames =
    "package p;\n"
    "  typedef bit [7:0] u8_t;\n"
    "  int s[{I}];\n"
    "endpackage\n"
    "class H;\n"
    "  int s[{I}];\n"
    "endclass\n"
    "module child;\n"
    "  int s[{I}];\n"
    "endmodule\n"
    "module user;\n"
    "  import p::*;\n"
    "  int n;\n"
    "  real r;\n"
    "  shortreal sr;\n"
    "  string t;\n"
    "  initial s[{K}] = 1;  // @01\n"
    "endmodule\n"
    "module top;\n"
    "  int n;\n"
    "  real r;\n"
    "  shortreal sr;\n"
    "  string t;\n"
    "  H h;\n"
    "  child c();\n"
    "  user u();\n"
    "  int m[{I}];\n"
    "  struct { int s[{I}]; } st;\n"
    "  initial begin\n"
    "    int s[{I}];\n"
    "    s[{K}] = 2;  // @02\n"
    "  end\n"
    "  function void f(); int s[{I}]; s[{K}] = 3; endfunction  // @03\n"
    "  task tk(); int s[{I}]; s[{K}] = 4; endtask  // @04\n"
    "  initial begin\n"
    "    st.s[{K}] = 6;  // @06\n"
    "    p::s[{K}] = 7;  // @07\n"
    "    h.s[{K}] = 8;  // @08\n"
    "    c.s[{K}] = 9;  // @09\n"
    "    top.m[{K}] = 10;  // @10\n"
    "  end\n"
    "endmodule\n";

constexpr const char* kIntegralScopes =
    "package q;\n"
    "  typedef bit [7:0] u8_t;\n"
    "  int s[{I}];\n"
    "  int n;\n"
    "  real r;\n"
    "  shortreal sr;\n"
    "  string t;\n"
    "  function void f(); s[{K}] = 1; endfunction  // @01\n"
    "endpackage\n"
    "int us[{I}];\n"
    "int n;\n"
    "real r;\n"
    "shortreal sr;\n"
    "string t;\n"
    "function void uf(); us[{K}] = 2; endfunction  // @02\n"
    "class C;\n"
    "  int s[{I}];\n"
    "  int n;\n"
    "  real r;\n"
    "  shortreal sr;\n"
    "  string t;\n"
    "  function void g(); s[{K}] = 3; endfunction  // @03\n"
    "endclass\n"
    "module top;\n"
    "endmodule\n";

void ExpectIntegralIndexChecked(const char* body,
                                std::span<const IndexSite> sites) {
  for (const char* index_type :
       {"int", "byte", "bit [7:0]", "u8_t", "logic", "reg", "time"}) {
    for (const char* key : {"1.5", "r", "sr"}) {
      ElabFixture f;
      const std::string kSrc =
          std::string(kIntegralPrelude) + Keyed(body, index_type, key);
      ElaborateSrc(kSrc, f);
      for (const IndexSite& site : sites) {
        EXPECT_TRUE(ReportedError(
            f.diag.Diagnostics(),
            std::string("real or shortreal index is not allowed on "
                        "integral-indexed associative array '") +
                site.array + "'",
            LineHolding(kSrc, site.marker), "7.8.4"))
            << index_type << " " << key << " " << site.marker;
      }
    }
    for (const char* key : {"7", "n", "int'(r)"}) {
      ElabFixture accepted;
      ElaborateSrc(WithoutReadsOutsideProcedures(std::string(kIntegralPrelude) +
                                                 Keyed(body, index_type, key)),
                   accepted);
      EXPECT_EQ(ReportsUnder(accepted.diag.Diagnostics(), "7.8.4"), 0u)
          << index_type << " " << key;
    }
  }
}

TEST(IntegralIndexAssocArrayElaboration,
     AKeyInEveryPlaceOfAModuleIsCheckedForEachSpellingOfTheIndexType) {
  ExpectIntegralIndexChecked(kIntegralPlaces, kAssocPlaceSites);
}

TEST(IntegralIndexAssocArrayElaboration,
     AnArrayDeclaredLocallyOrReachedThroughAMemberAPackageAHandleOrAPath) {
  ExpectIntegralIndexChecked(kIntegralNames, kAssocNameSites);
}

TEST(IntegralIndexAssocArrayElaboration,
     AnArrayOfAPackageTheCompilationUnitOrAClassIsCheckedWhereItIsIndexed) {
  ExpectIntegralIndexChecked(kIntegralScopes, kAssocScopeSites);
}

std::string RealArrayKeySource(bool arrays) {
  auto key = [arrays](const char* array, const char* integral) {
    return std::string(arrays ? array : integral);
  };
  return "typedef real reals_t[2];\n"
         "package p;\n"
         "  typedef real preals_t[2];\n"
         "  int idata[int];\n"
         "  real pa[2];\n"
         "  preals_t pt;\n"
         "  int pn;\n"
         "  function void f(); idata[" +
         key("pa", "pn") +
         "] = 1; endfunction\n"
         "endpackage\n"
         "module top;\n"
         "  int idata[int];\n"
         "  real ma[2];\n"
         "  reals_t mt;\n"
         "  int mn;\n"
         "  initial begin\n"
         "    shortreal la[2];\n"
         "    reals_t lt;\n"
         "    int ln;\n"
         "    idata[" +
         key("ma", "mn") +
         "] = 2;\n"
         "    idata[" +
         key("mt", "mn") +
         "] = 3;\n"
         "    idata[" +
         key("la", "ln") +
         "] = 4;\n"
         "    idata[" +
         key("lt", "ln") +
         "] = 5;\n"
         "    p::idata[" +
         key("p::pa", "p::pn") +
         "] = 6;\n"
         "    p::idata[" +
         key("p::pt", "p::pn") +
         "] = 7;\n"
         "  end\n"
         "endmodule\n";
}

TEST(IntegralIndexAssocArrayElaboration,
     AnUnpackedArrayOfRealsHasNoCastToTheIndexTypeWhereverItIsDeclared) {
  ElabFixture f;
  const std::string kSrc = RealArrayKeySource(true);
  ElaborateSrc(kSrc, f);
  for (int site = 1; site <= 7; ++site) {
    const std::string kWhere = "] = " + std::to_string(site) + ";";
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "real or shortreal index is not allowed on "
                              "integral-indexed associative array 'idata'",
                              LineHolding(kSrc, kWhere), "7.8.4"))
        << kWhere;
  }
  ElabFixture accepted;
  ElaborateSrc(RealArrayKeySource(false), accepted);
  EXPECT_EQ(ReportsUnder(accepted.diag.Diagnostics(), "7.8.4"), 0u);
}

TEST(IntegralIndexAssocArrayElaboration, ARealMemberIsNoIntegralIndex) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  struct {real r; int i;} s;\n"
      "  int a[int];\n"
      "  int v;\n"
      "  initial begin\n"
      "    v = a[s.i];\n"
      "    v = a[s.r];\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "real or shortreal index is not allowed on "
                            "integral-indexed associative array 'a'",
                            7, "7.8.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
