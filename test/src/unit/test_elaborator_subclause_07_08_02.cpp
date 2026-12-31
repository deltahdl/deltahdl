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

TEST(StringIndexAssocArrayElaboration, AssocDimElaboratesStringIndex) {
  ElabFixture f;
  auto* design = Elaborate("module m; int aa [string]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto* mod = design->top_modules[0];
  ASSERT_GE(mod->variables.size(), 1u);
  EXPECT_TRUE(mod->variables[0].is_assoc);
  EXPECT_TRUE(mod->variables[0].is_string_index);
}

TEST(StringIndexAssocArrayElaboration, NotWildcardIndex) {
  ElabFixture f;
  auto* design = Elaborate("module m; int aa [string]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto& v = design->top_modules[0]->variables[0];
  EXPECT_FALSE(v.is_wildcard_index);
}

TEST(StringIndexAssocArrayElaboration, VectorElementType) {
  ElabFixture f;
  auto* design = Elaborate("module m; bit [7:0] aa [string]; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  auto& v = design->top_modules[0]->variables[0];
  EXPECT_TRUE(v.is_assoc);
  EXPECT_TRUE(v.is_string_index);
  EXPECT_EQ(v.width, 8u);
}

TEST(StringIndexAssocArrayElaboration, StringLiteralIndexNoError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  initial aa[\"key\"] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringIndexAssocArrayElaboration, StringVariableIndexNoError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  string s;\n"
      "  initial aa[s] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringIndexAssocArrayElaboration, IntegerLiteralIndexIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  initial aa[7] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            3, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration, IntegerVariableIndexIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int i;\n"
      "  initial aa[i] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            4, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration, EmptyStringLiteralIndexNoError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  initial aa[\"\"] = 1;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StringIndexAssocArrayElaboration, IntegerLiteralIndexInReadIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int x;\n"
      "  initial x = aa[7];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            4, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration, IntegerIndexInAForkArmIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int x;\n"
      "  initial begin\n"
      "    fork\n"
      "      x = aa[7];\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            6, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration,
     IntegerIndexInAnAssertionPassStatementIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int x;\n"
      "  logic ok;\n"
      "  initial assert (ok) x = aa[7];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            5, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration,
     IntegerIndexInAnAssertionFailStatementIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int x;\n"
      "  logic ok;\n"
      "  initial assert (ok) else x = aa[7];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            5, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration, IntegerIndexInARandcaseItemIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int x;\n"
      "  initial randcase 1: x = aa[7]; endcase\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            4, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration,
     IntegerIndexInARandsequenceCodeBlockIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int x;\n"
      "  initial begin\n"
      "    randsequence(main)\n"
      "      main : { x = aa[7]; };\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            6, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration,
     IntegerIndexInAForLoopInitializationIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int x;\n"
      "  int i;\n"
      "  initial for (x = aa[7]; i < 1; i = i + 1) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            5, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration, IntegerIndexInAForLoopStepIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int aa[string];\n"
      "  int x;\n"
      "  int i;\n"
      "  initial for (i = 0; i < 1; x = aa[7]) ;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "string-indexed associative array 'aa' shall be "
                            "indexed by a string or string literal",
                            5, "7.8.2"));
}

TEST(StringIndexAssocArrayElaboration, NonStringIndexExpressionRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  parameter int P = 1;\n"
      "  int s [string];\n"
      "  int i;\n"
      "  real r;\n"
      "  string t;\n"
      "  int a[2];\n"
      "  initial begin\n"
      "    s[i + 1] = 1;\n"
      "    s[r * 2] = 1;\n"
      "    s[i == 1] = 1;\n"
      "    s[P + 1] = 1;\n"
      "    s[t.substr(0, 1)] = 1;\n"
      "    s[a[0]] = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const uint32_t kLine : {9u, 10u, 11u, 12u, 14u}) {
    EXPECT_TRUE(ReportedError(diags,
                              "string-indexed associative array 's' shall be "
                              "indexed by a string or string literal",
                              kLine, "7.8.2"));
  }
  EXPECT_FALSE(ErrorOnLine(diags, 13));
}

TEST(StringIndexAssocArrayElaboration, NonStringSelectCastAndCallRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  class K; endclass\n"
      "  int s [string];\n"
      "  string t;\n"
      "  string sa [2];\n"
      "  int a [2];\n"
      "  real ra [2];\n"
      "  K ka [2];\n"
      "  wire [3:0] wv;\n"
      "  function string g(); return \"x\"; endfunction\n"
      "  initial begin\n"
      "    s[a[0]] = 1;\n"
      "    s[t[0]] = 1;\n"
      "    s[wv[1]] = 1;\n"
      "    s[ra[0]] = 1;\n"
      "    s[int'(3)] = 1;\n"
      "    s[-a[1]] = 1;\n"
      "    s[{a[0], a[1]}] = 1;\n"
      "    s[ka[0]] = 1;\n"
      "    s[sa[1]] = 1;\n"
      "    s[g()] = 1;\n"
      "    s[string'(a[0])] = 1;\n"
      "    s[{t, \"x\"}] = 1;\n"
      "    s[{a[0], \"x\", a[1]}] = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const char* const kReport =
      "string-indexed associative array 's' shall be indexed by a string or "
      "string literal";
  for (uint32_t line = 12; line <= 19; ++line) {
    EXPECT_TRUE(ReportedError(diags, kReport, line, "7.8.2"));
  }
  for (uint32_t line = 20; line <= 24; ++line) {
    EXPECT_FALSE(ReportedError(diags, kReport, line, "7.8.2"));
  }
}

constexpr const char* kStringPrelude = "typedef string str_t;\n";

constexpr const char* kStringPlaces =
    "module top;\n"
    "  int s[{I}];\n"
    "  int n;\n"
    "  real r;\n"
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

constexpr const char* kStringNames =
    "package p;\n"
    "  typedef string str_t;\n"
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
    "  string t;\n"
    "  initial s[{K}] = 1;  // @01\n"
    "endmodule\n"
    "module top;\n"
    "  int n;\n"
    "  real r;\n"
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

constexpr const char* kStringScopes =
    "package q;\n"
    "  typedef string str_t;\n"
    "  int s[{I}];\n"
    "  int n;\n"
    "  real r;\n"
    "  string t;\n"
    "  function void f(); s[{K}] = 1; endfunction  // @01\n"
    "endpackage\n"
    "int us[{I}];\n"
    "int n;\n"
    "real r;\n"
    "string t;\n"
    "function void uf(); us[{K}] = 2; endfunction  // @02\n"
    "class C;\n"
    "  int s[{I}];\n"
    "  int n;\n"
    "  real r;\n"
    "  string t;\n"
    "  function void g(); s[{K}] = 3; endfunction  // @03\n"
    "endclass\n"
    "module top;\n"
    "endmodule\n";

void ExpectStringIndexChecked(const char* body,
                              std::span<const IndexSite> sites) {
  for (const char* index_type : {"string", "str_t"}) {
    for (const char* key : {"7", "n", "r"}) {
      ElabFixture f;
      const std::string kSrc =
          std::string(kStringPrelude) + Keyed(body, index_type, key);
      ElaborateSrc(kSrc, f);
      for (const IndexSite& site : sites) {
        EXPECT_TRUE(ReportedError(
            f.diag.Diagnostics(),
            std::string("string-indexed associative array '") + site.array +
                "' shall be indexed by a string or string literal",
            LineHolding(kSrc, site.marker), "7.8.2"))
            << index_type << " " << key << " " << site.marker;
      }
    }
    for (const char* key : {"\"k\"", "t"}) {
      ElabFixture accepted;
      ElaborateSrc(WithoutReadsOutsideProcedures(std::string(kStringPrelude) +
                                                 Keyed(body, index_type, key)),
                   accepted);
      EXPECT_EQ(ReportsUnder(accepted.diag.Diagnostics(), "7.8.2"), 0u)
          << index_type << " " << key;
    }
  }
}

TEST(StringIndexAssocArrayElaboration,
     AKeyInEveryPlaceOfAModuleIsCheckedForEitherSpellingOfTheIndexType) {
  ExpectStringIndexChecked(kStringPlaces, kAssocPlaceSites);
}

TEST(StringIndexAssocArrayElaboration,
     AnArrayDeclaredLocallyOrReachedThroughAMemberAPackageAHandleOrAPath) {
  ExpectStringIndexChecked(kStringNames, kAssocNameSites);
}

TEST(StringIndexAssocArrayElaboration,
     AnArrayOfAPackageTheCompilationUnitOrAClassIsCheckedWhereItIsIndexed) {
  ExpectStringIndexChecked(kStringScopes, kAssocScopeSites);
}

std::string StringArrayKeySource(bool arrays) {
  auto key = [arrays](const char* array, const char* text) {
    return std::string(arrays ? array : text);
  };
  return "class Foo; int id; endclass\n"
         "typedef string strs_t[2];\n"
         "typedef string name_t;\n"
         "class P #(type T = string);\n"
         "  int sdata[string];\n"
         "  T k;\n"
         "  function void g(); sdata[k] = 0; endfunction\n"
         "endclass\n"
         "package p;\n"
         "  typedef string pstrs_t[2];\n"
         "  int sdata[string];\n"
         "  string pa[2];\n"
         "  pstrs_t pt;\n"
         "  string ps;\n"
         "  function void f(); sdata[" +
         key("pa", "ps") +
         "] = 1; endfunction\n"
         "endpackage\n"
         "class C;\n"
         "  int sdata[string];\n"
         "  string ca[2];\n"
         "  strs_t ct;\n"
         "  string cs;\n"
         "  function void g();\n"
         "    sdata[" +
         key("ca", "cs") +
         "] = 2;\n"
         "    sdata[" +
         key("ct", "cs") +
         "] = 3;\n"
         "  endfunction\n"
         "endclass\n"
         "module top;\n"
         "  int sdata[string];\n"
         "  string ma[2];\n"
         "  strs_t mt;\n"
         "  string ms;\n"
         "  Foo h;\n"
         "  mailbox mb;\n"
         "  name_t nm;\n"
         "  initial begin\n"
         "    string la[2];\n"
         "    strs_t lt;\n"
         "    string ls;\n"
         "    sdata[" +
         key("ma", "ms") +
         "] = 4;\n"
         "    sdata[" +
         key("mt", "ms") +
         "] = 5;\n"
         "    sdata[" +
         key("la", "ls") +
         "] = 6;\n"
         "    sdata[" +
         key("lt", "ls") +
         "] = 7;\n"
         "    p::sdata[" +
         key("p::pa", "p::ps") +
         "] = 8;\n"
         "    p::sdata[" +
         key("p::pt", "p::ps") +
         "] = 9;\n"
         "    sdata[" +
         key("h", "nm") +
         "] = 10;\n"
         "    sdata[" +
         key("mb", "nm") +
         "] = 11;\n"
         "  end\n"
         "endmodule\n";
}

TEST(StringIndexAssocArrayElaboration,
     AnArrayOfStringsOrAClassHandleIsNoStringWhereverItIsDeclared) {
  ElabFixture f;
  const std::string kSrc = StringArrayKeySource(true);
  ElaborateSrc(kSrc, f);
  for (int site = 1; site <= 11; ++site) {
    const std::string kWhere = "] = " + std::to_string(site) + ";";
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "string-indexed associative array 'sdata' shall "
                              "be indexed by a string or string literal",
                              LineHolding(kSrc, kWhere), "7.8.2"))
        << kWhere;
  }
  ElabFixture accepted;
  ElaborateSrc(StringArrayKeySource(false), accepted);
  EXPECT_EQ(ReportsUnder(accepted.diag.Diagnostics(), "7.8.2"), 0u);
}

TEST(StringIndexAssocArrayElaboration, MembersAndPartsThatAreNoStringRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  class C; endclass\n"
      "  typedef union packed { int a; bit [31:0] b; } u_t;\n"
      "  typedef struct { int k; } q_t;\n"
      "  typedef struct { u_t u; q_t q; C h; int p [2]; string t; } s_t;\n"
      "  int st [string];\n"
      "  s_t s;\n"
      "  s_t sa [2];\n"
      "  int a [2][2];\n"
      "  int v [4];\n"
      "  initial begin\n"
      "    st[s.u] = 1;\n"
      "    st[s.q] = 1;\n"
      "    st[s.q.k] = 1;\n"
      "    st[s.h] = 1;\n"
      "    st[s.p] = 1;\n"
      "    st[a[0]] = 1;\n"
      "    st[v[0:1]] = 1;\n"
      "    st[v[0][3:0]] = 1;\n"
      "    st[sa[0]] = 1;\n"
      "    st[s.t] = 1;\n"
      "    st[sa[1].t] = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "string-indexed associative array 'st' shall be indexed by a "
                 "string or string literal",
                 {12, 13, 14, 15, 16, 17, 18, 19, 20}, "7.8.2");
}

}  // namespace
