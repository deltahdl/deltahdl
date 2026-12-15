#include <gtest/gtest.h>

#include <cstdint>
#include <iterator>
#include <string_view>
#include <utility>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(PackedStructValidation, PackedStructSigned_Allowed) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct packed signed { int a; byte b; } ok_t;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedStructValidation, PackedStructUnsigned_Allowed) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct packed unsigned { logic [7:0] a; } ok_t;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedStructValidation, PackedStructRealMember_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { real r; logic [7:0] a; } s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "type of member 'r' is not allowed in a packed "
                            "structure",
                            2, "7.2.1"));
}

TEST(PackedStructValidation, PackedStructStringMember_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { string s; logic [7:0] a; } ps;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "type of member 's' is not allowed in a packed "
                            "structure",
                            2, "7.2.1"));
}

TEST(PackedStructValidation, PackedStructChandleMember_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { chandle c; logic [7:0] a; } ps;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "type of member 'c' is not allowed in a packed "
                            "structure",
                            2, "7.2.1"));
}

TEST(PackedStructValidation, PackedStructLogicMember_Allowed) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { logic [7:0] a; logic [7:0] b; } s;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedStructValidation, PackedStructBitMember_Allowed) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { bit [7:0] a; bit [7:0] b; } s;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedStructValidation, PackedStructIntegerTypes_Allowed) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { byte a; shortint b; int c; longint d; } s;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedStructValidation, PackedStructTimeInteger_Allowed) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed unsigned { time a; integer b; logic [31:0] c; } s;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedStructValidation, PackedStructShortrealMember_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { shortreal sr; logic [7:0] a; } ps;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "type of member 'sr' is not allowed in a packed "
                            "structure",
                            2, "7.2.1"));
}

TEST(PackedStructValidation, PackedStructRealtimeMember_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { realtime rt; logic [7:0] a; } ps;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "type of member 'rt' is not allowed in a packed "
                            "structure",
                            2, "7.2.1"));
}

TEST(PackedStructValidation, PackedStructEventMember_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { event e; logic [7:0] a; } ps;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "type of member 'e' is not allowed in a packed "
                            "structure",
                            2, "7.2.1"));
}

TEST(PackedStructValidation, PackedStructUnpackedArrayMember_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { logic [7:0] mem [4]; logic [7:0] a; } s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array member 'mem' is not allowed in a "
                            "packed structure",
                            2, "7.2.1"));
}

TEST(PackedStructValidation, PackedStructRegMember_Allowed) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { reg [7:0] a; reg [7:0] b; } s;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackedStructValidation, PackedStructEnumMember_Allowed) {
  EXPECT_TRUE(
      ElabOk("module top;\n"
             "  typedef enum logic [1:0] { A, B, C } abc_e;\n"
             "  struct packed { abc_e x; logic [5:0] data; } s;\n"
             "endmodule\n"));
}

TEST(PackedStructValidation, NestedPackedStruct_Allowed) {
  EXPECT_TRUE(
      ElabOk("module top;\n"
             "  typedef struct packed {\n"
             "    struct packed { logic [7:0] x; logic [7:0] y; } coord;\n"
             "    logic [7:0] color;\n"
             "  } pixel_t;\n"
             "  pixel_t p;\n"
             "endmodule\n"));
}

TEST(PackedStructValidation, PackedStructPackedUnionMember_Allowed) {
  EXPECT_TRUE(
      ElabOk("module top;\n"
             "  typedef struct packed {\n"
             "    logic [7:0] tag;\n"
             "    union packed { logic [7:0] a; logic [7:0] b; } u;\n"
             "  } msg_t;\n"
             "  msg_t m;\n"
             "endmodule\n"));
}

TEST(PackedStructTyping, AllTwoStateMembers_StructIsTwoState) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  struct packed { bit [7:0] a; byte b; } s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_FALSE(design->top_modules.empty());
  auto* mod = design->top_modules[0];
  ASSERT_FALSE(mod->variables.empty());
  EXPECT_FALSE(mod->variables[0].is_4state);
}

TEST(PackedStructTyping, NoGaps_TotalWidthEqualsSumOfMemberWidths) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  struct packed { bit [7:0] a; bit [15:0] b; bit [3:0] c; } s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_FALSE(design->top_modules.empty());
  auto* mod = design->top_modules[0];
  ASSERT_FALSE(mod->variables.empty());
  EXPECT_EQ(mod->variables[0].width, 28u);
}

TEST(PackedStructTyping, AnyFourStateMember_StructIsFourState) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  struct packed { bit [7:0] a; logic [7:0] b; } s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_FALSE(design->top_modules.empty());
  auto* mod = design->top_modules[0];
  ASSERT_FALSE(mod->variables.empty());
  EXPECT_TRUE(mod->variables[0].is_4state);
}

TEST(PackedStructValidation, PackedStructRealMemberNames7_2_1) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { real r; logic [7:0] a; } s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "type of member 'r' is not allowed in a packed "
                            "structure",
                            2, "7.2.1"));
}

TEST(PackedStructTyping, NamedNestedAndEnumMembersDecideTheState) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  typedef logic [3:0] nib_t;\n"
      "  typedef bit [3:0] bnib_t;\n"
      "  typedef enum logic [1:0] { A, B } e_t;\n"
      "  struct packed { nib_t a; bit b; } named4;\n"
      "  struct packed { bnib_t a; bit b; } named2;\n"
      "  struct packed { struct packed { logic l; } in; bit b; } nested4;\n"
      "  struct packed { e_t e; bit b; } enum4;\n"
      "  union { nib_t a; int i; } union4;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_FALSE(design->top_modules.empty());
  const auto& vars = design->top_modules[0]->variables;
  auto is_4state = [&vars](std::string_view name) {
    for (const auto& v : vars) {
      if (v.name == name) return v.is_4state;
    }
    ADD_FAILURE() << "no variable " << name;
    return false;
  };
  EXPECT_TRUE(is_4state("named4"));
  EXPECT_FALSE(is_4state("named2"));
  EXPECT_TRUE(is_4state("nested4"));
  EXPECT_TRUE(is_4state("enum4"));
  EXPECT_TRUE(is_4state("union4"));
}

TEST(PackedStructValidation, MemberTypesAreJudgedThroughNamesAndNesting) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  class C; endclass\n"
      "  typedef real r_t;\n"
      "  typedef struct { int a; } us_t;\n"
      "  struct packed { r_t x; bit b; } a;\n"
      "  struct packed { us_t u; bit b; } b;\n"
      "  struct packed { struct { int a; } in; bit b; } c;\n"
      "  struct { struct packed { real r; } in; } d;\n"
      "  struct packed { struct packed { bit x; } p; "
      "union packed { bit [1:0] y; bit [1:0] z; } q; "
      "union soft { bit [1:0] s; bit t; } r; enum bit { A } e; } ok;\n"
      "  struct { C h; int i = 1; } cls;\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(
      ReportedError(diags, "type of member 'x' is not allowed", 5, "7.2.1"));
  EXPECT_TRUE(
      ReportedError(diags, "type of member 'u' is not allowed", 6, "7.2.1"));
  EXPECT_TRUE(
      ReportedError(diags, "type of member 'in' is not allowed", 7, "7.2.1"));
  EXPECT_TRUE(
      ReportedError(diags, "type of member 'r' is not allowed", 8, "7.2.1"));
  for (const auto& d : diags) {
    EXPECT_NE(d.loc.line, 9u) << d.message;
    EXPECT_NE(d.loc.line, 10u) << d.message;
  }
}

TEST(PackedStructValidation, ClassHandleMemberIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class C; endclass\n"
      "typedef C CT;\n"
      "module t;\n"
      "  struct packed { C h; bit b; } s1;\n"
      "  struct packed { CT h; bit b; } s2;\n"
      "  struct packed { bit [3:0] h; bit b; } s3;\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (uint32_t line : {4u, 5u}) {
    EXPECT_TRUE(ReportedError(
        diags, "type of member 'h' is not allowed in a packed structure", line,
        "7.2.1"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(PackedStructValidation,
     VariableSizeArrayVirtualInterfaceAndUnpackedUnionMembersAreReported) {
  ElabFixture f;
  ElaborateSrc(
      "interface I; endinterface\n"
      "typedef union { bit a; bit b; } UU;\n"
      "module t;\n"
      "  struct packed { bit d []; bit b; } s1;\n"
      "  struct packed { bit q [$]; bit b; } s2;\n"
      "  struct packed { bit a [int]; bit b; } s3;\n"
      "  struct packed { bit a [string]; bit b; } s4;\n"
      "  struct packed { bit a [*]; bit b; } s5;\n"
      "  struct packed { virtual I vi; bit b; } s6;\n"
      "  struct packed { union { bit a; bit b; } u; bit b; } s7;\n"
      "  struct packed { UU u; bit b; } s8;\n"
      "  struct packed { union packed { bit a; bit b; } u; bit b; } s9;\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const std::pair<uint32_t, const char*> kReports[] = {
      {4, "unpacked array member 'd' is not allowed in a packed structure"},
      {5, "unpacked array member 'q' is not allowed in a packed structure"},
      {6, "unpacked array member 'a' is not allowed in a packed structure"},
      {7, "unpacked array member 'a' is not allowed in a packed structure"},
      {8, "unpacked array member 'a' is not allowed in a packed structure"},
      {9, "type of member 'vi' is not allowed in a packed structure"},
      {10, "type of member 'u' is not allowed in a packed structure"},
      {11, "type of member 'u' is not allowed in a packed structure"},
  };
  for (const auto& [kLine, kMessage] : kReports) {
    EXPECT_TRUE(ReportedError(diags, kMessage, kLine, "7.2.1")) << kLine;
  }
  EXPECT_EQ(f.diag.ErrorCount(), std::size(kReports));
}

TEST(PackedStructValidation,
     AMemberNamedByItsPackagesOwnUnpackedTypedefIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "package pk;\n"
      "  typedef struct { int a; } us;\n"
      "  typedef struct packed { bit [3:0] a; } pp;\n"
      "  typedef logic [2:0] v_t;\n"
      "  typedef struct packed { pp m; v_t n; } ok;\n"
      "  typedef struct packed { us m; bit b; } bad;\n"
      "endpackage\n"
      "module top;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "type of member 'm' is not allowed in a packed structure", 6, "7.2.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

constexpr std::string_view kClassInPackedStruct =
    "type of member 'h' is not allowed in a packed structure";

TEST(PackedStructValidation, ClassHandleMemberReportedThroughEveryName) {
  ElabFixture f;
  ElaborateSrc(
      "class C; endclass\n"
      "typedef C CT;\n"
      "typedef CT CT2;\n"
      "class P #(int W = 1); endclass\n"
      "class O; class N; endclass endclass\n"
      "package pk; class Q; endclass endpackage\n"
      "package qk; class R; endclass endpackage\n"
      "module t;\n"
      "  import qk::*;\n"
      "  parameter type T = C;\n"
      "  struct packed { CT2 h; bit b; } s1;\n"
      "  struct packed { pk::Q h; bit b; } s2;\n"
      "  struct packed { R h; bit b; } s3;\n"
      "  struct packed { P #(4) h; bit b; } s4;\n"
      "  struct packed { O::N h; bit b; } s5;\n"
      "  struct packed { T h; bit b; } s6;\n"
      "  struct packed { bit [3:0] h; bit b; } ok;\n"
      "endmodule\n"
      "class G #(type T = bit);\n"
      "  typedef T alias_t;\n"
      "  typedef struct packed { alias_t a; bit b; } s_t;\n"
      "endclass\n",
      f);
  for (uint32_t line = 11; line <= 16; ++line) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kClassInPackedStruct, line,
                              "7.2.1"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 6u);
}

TEST(PackedStructValidation,
     ClassHandleMemberReportedThroughAHeaderTypeParameter) {
  ElabFixture f;
  ElaborateSrc(
      "class C; endclass\n"
      "module child #(parameter type T = int);\n"
      "  struct packed { T h; bit b; } s;\n"
      "endmodule\n"
      "module top;\n"
      "  child #(.T(C)) u();\n"
      "  child v();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kClassInPackedStruct, 3, "7.2.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(PackedStructValidation, ClassHandleMemberReportedWhereverDeclared) {
  ElabFixture f;
  ElaborateSrc(
      "class C; endclass\n"
      "typedef struct packed { C h; bit b; } cu_t;\n"
      "struct packed { C h; bit b; } cu_v;\n"
      "function automatic void uf;\n"
      "  struct packed { C h; bit b; } v;\n"
      "endfunction\n"
      "package pk;\n"
      "  class Q; endclass\n"
      "  typedef struct packed { Q h; bit b; } own_t;\n"
      "  typedef struct packed { C h; bit b; } cu_t;\n"
      "  struct packed { Q h; bit b; } v;\n"
      "endpackage\n"
      "interface ifc;\n"
      "  struct packed { C h; bit b; } v;\n"
      "endinterface\n"
      "program pr;\n"
      "  struct packed { C h; bit b; } v;\n"
      "endprogram\n"
      "checker ck;\n"
      "  struct packed { C h; bit b; } v;\n"
      "endchecker\n"
      "class K;\n"
      "  struct packed { C h; bit b; } p;\n"
      "  typedef struct packed { C h; bit b; } t;\n"
      "endclass\n"
      "module top;\n"
      "  ifc ii(); pr p(); ck c();\n"
      "  class L;\n"
      "    struct packed { C h; bit b; } p;\n"
      "  endclass\n"
      "  if (1) begin : g\n"
      "    struct packed { C h; bit b; } v;\n"
      "  end\n"
      "  function automatic void f;\n"
      "    typedef struct packed { C h; bit b; } t;\n"
      "    struct packed { C h; bit b; } v;\n"
      "  endfunction\n"
      "  task automatic tk;\n"
      "    struct packed { C h; bit b; } v;\n"
      "  endtask\n"
      "  initial begin\n"
      "    struct packed { C h; bit b; } v;\n"
      "  end\n"
      "  struct packed { C h; bit b; } m;\n"
      "  struct packed { bit [7:0] h; bit b; } ok;\n"
      "endmodule\n",
      f);
  for (uint32_t line :
       {2, 3, 5, 9, 10, 11, 14, 17, 20, 23, 24, 29, 32, 35, 36, 39, 42, 44}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kClassInPackedStruct, line,
                              "7.2.1"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 18u);
}

TEST(PackedStructValidation, MemberNamedByATypedefOfAnUnpackedArrayIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "typedef byte fx_t [4];\n"
      "typedef bit da_t [];\n"
      "typedef bit q_t [$];\n"
      "typedef bit aa_t [int];\n"
      "typedef bit [3:0] nib_t;\n"
      "typedef fx_t fx2_t;\n"
      "module t;\n"
      "  struct packed { fx_t a; bit b; } s1;\n"
      "  struct packed { da_t a; bit b; } s2;\n"
      "  struct packed { q_t a; bit b; } s3;\n"
      "  struct packed { aa_t a; bit b; } s4;\n"
      "  struct packed { fx2_t a; bit b; } s5;\n"
      "  union soft { fx_t a; bit [7:0] b; } u1;\n"
      "  union tagged packed { da_t a; bit [7:0] b; } u2;\n"
      "  union tagged packed { aa_t a; bit [7:0] b; } u3;\n"
      "  struct packed { nib_t a; bit b; } ok;\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (uint32_t line = 8; line <= 12; ++line) {
    EXPECT_TRUE(ReportedError(
        diags, "unpacked array member 'a' is not allowed in a packed structure",
        line, "7.2.1"))
        << line;
  }
  for (uint32_t line = 13; line <= 15; ++line) {
    EXPECT_TRUE(ReportedError(
        diags, "unpacked array member 'a' is not allowed in a packed union",
        line, "7.2.1"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 8u);
}

}  // namespace
