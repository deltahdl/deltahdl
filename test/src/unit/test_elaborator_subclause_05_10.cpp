#include <gtest/gtest.h>

#include <cstdint>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(StructLiteralElaboration, ModuleWithStructureLiteralElaborates) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct { int a; int b; } ab_t;\n"
             "  ab_t s;\n"
             "  initial s = '{0, 1};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, PositionalStructLiteral) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
             "  ab_t c;\n"
             "  initial c = '{8'hAA, 8'hBB};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, NamedMemberStructLiteral) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
             "  ab_t c;\n"
             "  initial c = '{a: 8'h11, b: 8'h22};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, DefaultStructLiteral) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
             "  ab_t c;\n"
             "  initial c = '{default: 8'hFF};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, TypePrefixedPattern) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] x; logic [7:0] y; } pt_t;\n"
             "  pt_t c;\n"
             "  initial c = pt_t'{x: 8'h05, y: 8'h0A};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, StructLiteralVarInit) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
             "  ab_t c = '{8'h55, 8'hAA};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, InvalidMemberName) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  struct packed { logic [7:0] a; logic [7:0] b; } s = "
      "'{nonexistent: 8'hFF};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'nonexistent' is not a member of the struct", 2,
                            "10.9.2"));
}

TEST(StructLiteralElaboration, DuplicateMemberKey) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  struct packed { logic [7:0] a; logic [7:0] b; } s = "
      "'{a: 8'h01, a: 8'h02};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "duplicate member key 'a' in pattern", 2,
                            "10.9.2"));
}

TEST(StructLiteralElaboration, NestedBracesArrayOfStructs) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab_t;\n"
             "  ab_t arr [0:1];\n"
             "  initial arr = '{'{8'h11, 8'h22}, '{8'h33, 8'h44}};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, CLikeFlatLiteralForArrayOfStructsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef struct { int a; shortreal b; } ab;\n"
      "  ab abarr[1:0] = '{1, 1.0, 2, 2.0};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern for an array of structures "
                            "shall nest a pattern per structure",
                            3, "5.10"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "assignment pattern has 4 elements", 3, "10.9.1"));
}

TEST(StructLiteralElaboration,
     FlatLiteralForStructArrayIsReportedAsAStructureLiteral) {
  ElabFixture f;
  ElaborateSrc(
      "module top();\n"
      "  typedef struct {\n"
      "    int a;\n"
      "    int b;\n"
      "  } ms_t;\n"
      "\n"
      "  /* C-like assignment is illegal */\n"
      "  ms_t ms[1:0] = '{0, 0, 1, 1};\n"
      "\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern for an array of structures "
                            "shall nest a pattern per structure",
                            8, "5.10"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "positional struct pattern has 4 elements", 8,
                             "10.9.2"));
}

TEST(StructLiteralElaboration, CountAgreeingFlatLiteralForStructArrayRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef struct { int a; int b; } ab;\n"
      "  ab abarr[1:0] = '{0, 0};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern for an array of structures "
                            "shall nest a pattern per structure",
                            3, "5.10"));
}

TEST(StructLiteralElaboration, StructVariablesPerElementOfStructArrayAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct { int a; int b; } ab;\n"
             "  ab s1 = '{1, 2};\n"
             "  ab s2 = '{3, 4};\n"
             "  ab abarr[1:0] = '{s1, s2};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, LiteralPerElementOfPackedStructArrayAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] a; logic [7:0] b; } ab;\n"
             "  ab abarr[1:0] = '{16'h0102, 16'h0304};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration,
     NestedPatternsForThreeElementStructArrayAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct { int a; int b; } ab;\n"
             "  ab abarr[2:0] = '{'{0, 1}, '{2, 3}, '{4, 5}};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, ReplicationStructLiteral) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct packed { logic [7:0] x; logic [7:0] y; logic "
             "[7:0] z; } xyz_t;\n"
             "  xyz_t s;\n"
             "  initial s = '{3{8'hAA}};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, ReplicationSupplyingTooManyMembersRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  struct { int a; int b; } s = '{3{1}};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "replication supplies 3 values, but struct has 2 "
                            "members",
                            2, "5.10"));
}

TEST(StructLiteralElaboration, ReplicationSupplyingTooFewMembersRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  struct { int X, Y, Z; } short_xyz = '{2{1}};\n"
      "  struct { int X, Y, Z; } exact_xyz = '{3{1}};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "replication supplies 2 values, but struct has 3 "
                            "members",
                            2, "5.10"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "replication supplies", 3, "5.10"));
}

TEST(StructLiteralElaboration, UntypedLiteralWithoutAssignmentContextRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef struct { int a; int b; } ab;\n"
      "  ab c;\n"
      "  initial begin\n"
      "    if (c == '{0, 0}) c.a = 1;\n"
      "    $display(\"%p\", '{1, 2});\n"
      "    if (c == ab'{0, 0}) c.a = 1;\n"
      "    $display(\"%p\", ab'{1, 2});\n"
      "  end\n"
      "endmodule\n",
      f);
  constexpr std::string_view kMessage =
      "assignment pattern without a type prefix outside an assignment-like "
      "context";
  for (uint32_t line : {5u, 6u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, line, "10.9"))
        << line;
  }
  for (uint32_t line : {7u, 8u}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kMessage, line, "10.9"))
        << line;
  }
}

TEST(StructLiteralElaboration,
     ReplicationOfSeveralItemsFillingMembersAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  struct { int a; int b; int c; int d; } s = '{2{1, 2}};\n"
             "endmodule\n"));
}

TEST(StructLiteralElaboration, FlatLiteralOutsideModuleDeclarationRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef struct { int a; shortreal b; } ab;\n"
      "  ab abarr [1:0];\n"
      "  initial abarr = '{1, 1.0, 2, 2.0};\n"
      "  initial begin\n"
      "    ab local_arr [1:0] = '{1, 1.0, 2, 2.0};\n"
      "  end\n"
      "endmodule\n",
      f);
  const char* const kMessage =
      "assignment pattern for an array of structures shall nest a pattern per "
      "structure";
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 4, "5.10"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kMessage, 6, "5.10"));
}

TEST(StructLiteralElaboration, FlatLiteralForTypedefArrayOfStructsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef struct { int a; shortreal b; } ab;\n"
      "  typedef ab ab2_t [1:0];\n"
      "  ab2_t abarr = '{1, 1.0, 2, 2.0};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "assignment pattern for an array of structures "
                            "shall nest a pattern per structure",
                            4, "5.10"));
}

TEST(StructLiteralElaboration, ReplicationFillingAnArrayMemberAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  struct { int a; int b[4]; } s = '{1, '{2{2, 3}}};\n"
             "endmodule\n"));
}

constexpr const char* kOnePatternPerStructure =
    "assignment pattern for an array of structures shall nest a pattern per "
    "structure";

TEST(StructLiteralElaboration, AnElementThatIsNoStructureIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef struct { int a; shortreal b; } ab;\n"
      "  int i; real r; string s; var [31:0] v;\n"
      "  ab a1[1:0] = '{1.0, 2.0};\n"
      "  ab a2[1:0] = '{\"a\", \"b\"};\n"
      "  ab a3[1:0] = '{'0, '1};\n"
      "  ab a4[1:0] = '{i, i};\n"
      "  ab a5[1:0] = '{r, r};\n"
      "  ab a6[1:0] = '{s, s};\n"
      "  ab a7[1:0] = '{v, v};\n"
      "  ab a8[1:0] = '{1ns, 2ns};\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(), kOnePatternPerStructure,
                 {4, 5, 6, 7, 8, 9, 10, 11}, "5.10");
}

TEST(StructLiteralElaboration, AnElementThatIsAStructureIsAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  typedef struct { int a; shortreal b; } ab;\n"
             "  localparam ab P = '{1, 2.0};\n"
             "  var type(P) v;\n"
             "  ab x;\n"
             "  ab a1[1:0] = '{P, P};\n"
             "  ab a2[1:0] = '{x, v};\n"
             "endmodule\n"));
}

}  // namespace
