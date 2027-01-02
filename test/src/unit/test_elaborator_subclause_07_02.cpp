#include <gtest/gtest.h>

#include <string>

#include "common/arena.h"
#include "elaborator/type_eval.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

TEST(StructDeclarationValidation, VoidMemberInUnpackedStruct_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct { void v; int a; } s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "void member is only allowed in tagged unions", 2,
                            "7.2"));
}

TEST(StructDeclarationValidation, VoidMemberInPackedStruct_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { void v; logic [7:0] a; } s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "void member is only allowed in tagged unions", 2,
                            "7.2"));
}

TEST(StructDeclarationValidation, RandInPackedStruct_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { rand logic [7:0] a; logic [7:0] b; } s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "random qualifier is only allowed in unpacked "
                            "structures",
                            2, "7.2"));
}

TEST(StructDeclarationValidation, RandcInPackedStruct_Rejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct packed { randc bit [3:0] x; bit [3:0] y; } s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "random qualifier is only allowed in unpacked "
                            "structures",
                            2, "7.2"));
}

TEST(StructDeclarationValidation, RandInUnpackedStruct_Allowed) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct { rand int a; int b; } s;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructDeclarationValidation, RandcInUnpackedStruct_Allowed) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct { randc bit [7:0] x; } s;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructDeclarationValidation, UnpackedStructAcceptsAnyDataType) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  struct {\n"
      "    real r;\n"
      "    string s;\n"
      "    logic [31:0] v;\n"
      "    byte arr [4];\n"
      "    int i;\n"
      "  } mixed;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructDeclarationValidation, UnpackedStructEnumMemberAccepted) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  typedef enum logic [1:0] { A, B, C } abc_e;\n"
      "  struct { abc_e sel; int payload; } s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructDeclarationValidation, UnpackedStructNestedStructMemberAccepted) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  struct {\n"
      "    struct { int x; int y; } point;\n"
      "    int id;\n"
      "  } s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructDeclarationValidation, VoidMemberInTaggedUnion_Allowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  union tagged { void v; int a; } u;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructDeclarationValidation, SoftUnionWithPackedDim_Allowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  union soft { logic [7:0] a; logic [7:0] b; } [3:0] u;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructDeclarationValidation, BareStructWithRealMemberClassifiedUnpacked) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  struct { real voltage; int count; } s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructDeclarationValidation, PackedDimOnStructWithoutPackedRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct { logic [7:0] a; logic [7:0] b; } [3:0] s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "packed dimension on struct requires the packed "
                            "keyword",
                            2, "7.2"));
}

TEST(StructDeclarationValidation, PackedDimOnPackedStructAllowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  struct packed { logic [7:0] a; logic [7:0] b; } [3:0] s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructDeclarationValidation, PackedDimOnPlainUnionRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  union { logic [7:0] a; logic [7:0] b; } [3:0] u;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "packed dimension on union requires the packed "
                            "keyword",
                            2, "7.2"));
}

TEST(StructDeclarationValidation, VoidMemberInPlainUnionRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  union { void v; int a; } u;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "void member is only allowed in tagged unions", 2,
                            "7.2"));
}

TEST(StructDeclarationValidation, RealMemberIsSixtyFourBitsWide) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  typedef struct { int a; real b; } ab;\n"
      "  ab s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  const auto* s = FindVar(design, "t", "s");
  ASSERT_NE(s, nullptr);
  EXPECT_EQ(s->width, 96u);
}

TEST(StructDeclarationValidation,
     ShortrealAndRealtimeMembersAreFloatAndDouble) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  typedef struct { shortreal s; realtime t; } st;\n"
      "  st v;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  const auto* v = FindVar(design, "t", "v");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->width, 96u);
}

TEST(StructDeclarationValidation,
     NoLayoutForAnEndlessChainOrAMemberlessStruct) {
  Arena arena;
  DataType to_b;
  to_b.kind = DataTypeKind::kNamed;
  to_b.type_name = "b_t";
  DataType to_a;
  to_a.kind = DataTypeKind::kNamed;
  to_a.type_name = "a_t";
  const TypedefMap kCycle{{"a_t", to_b}, {"b_t", to_a}};
  EXPECT_EQ(ResolvedAggregateType(to_a, kCycle, {}, arena), nullptr);

  DataType memberless;
  memberless.kind = DataTypeKind::kStruct;
  EXPECT_EQ(ResolvedAggregateType(memberless, kCycle, {}, arena), nullptr);
}

TEST(StructDeclarationValidation, AggregatesNestedInPlaceAreJudged) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  struct { union { chandle c; int i; } u; } a;\n"
      "  struct { union { void v; int i; } u; } d;\n"
      "  struct { struct packed { rand bit x; } p; } r;\n"
      "  struct { union tagged { void v; int i; } u; } ok;\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(
      diags, "chandle type can only be used in tagged unions", 2, "7.3.2"));
  EXPECT_TRUE(ReportedError(
      diags, "void member is only allowed in tagged unions", 3, "7.2"));
  EXPECT_TRUE(ReportedError(
      diags, "random qualifier is only allowed in unpacked structures", 4,
      "7.2"));
  for (const auto& d : diags) EXPECT_NE(d.loc.line, 5u) << d.message;
}

TEST(StructDeclarationValidation, AggregatesWrittenInsideTheModuleAreJudged) {
  ElabFixture f;
  ElaborateSrc(
      "module top(input struct packed { real r; } p);\n"
      "  class C; union { chandle h; int i; } u; endclass\n"
      "  function struct packed { int a = 1; } f(); endfunction\n"
      "  initial begin\n"
      "    struct { union { void v; int i; } u; } s;\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(
      ReportedError(diags, "type of member 'r' is not allowed", 1, "7.2.1"));
  EXPECT_TRUE(ReportedError(
      diags, "chandle type can only be used in tagged unions", 2, "7.3.2"));
  EXPECT_TRUE(ReportedError(
      diags, "a member of a packed structure cannot carry a default value", 3,
      "7.2.2"));
  EXPECT_TRUE(ReportedError(
      diags, "void member is only allowed in tagged unions", 5, "7.2"));
}

TEST(StructDeclarationValidation, AggregatesInPackagesAndTheUnitAreJudged) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  typedef struct packed { real r; } bad_t;\n"
      "  union { chandle h; int i; } pu;\n"
      "  typedef struct { int a = 1; } dflt_t;\n"
      "endpackage\n"
      "struct { union { void v; int i; } u; } cu_var;\n"
      "module top; endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(
      ReportedError(diags, "type of member 'r' is not allowed", 2, "7.2.1"));
  EXPECT_TRUE(ReportedError(
      diags, "chandle type can only be used in tagged unions", 3, "7.3.2"));
  EXPECT_TRUE(ReportedError(
      diags, "void member is only allowed in tagged unions", 6, "7.2"));
  for (const auto& d : diags) EXPECT_NE(d.loc.line, 4u) << d.message;
}

TEST(StructureDeclarationElaboration, RandomQualifierInEveryUnionIsReported) {
  for (const char* decl : {
           "  union {rand int a; int b;} u;\n",
           "  union tagged {randc bit [1:0] a; int b;} u;\n",
           "  union packed {rand bit [7:0] a; bit [7:0] b;} u;\n",
           "  union soft {rand bit [7:0] a; bit [7:0] b;} u;\n",
       }) {
    std::string src = std::string("module t;\n") + decl + "endmodule\n";
    SCOPED_TRACE(src);
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "random qualifier is only allowed in unpacked "
                              "structures",
                              2, "7.2"));
  }
}

TEST(StructureDeclarationElaboration,
     RandomQualifierInANestedUnpackedStructure) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  struct {struct {rand int x;} n; rand int y;} s;\n"
      "  class C; rand struct {rand bit [3:0] a; bit [3:0] b;} s; endclass\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(StructureDeclarationElaboration, TaggedUnionDimensionNeedsPackedOrSoft) {
  std::string src =
      "module t;\n"
      "  union tagged {bit [3:0] a; void b;} [1:0] u;\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "packed dimension on union requires the packed "
                            "keyword",
                            2, "7.2"));
  ElabFixture g;
  ElaborateSrc(
      "module t;\n"
      "  union tagged packed {bit [3:0] a; bit [3:0] b;} [1:0] u;\n"
      "  union soft {bit [3:0] a; bit [3:0] b;} [1:0] w;\n"
      "endmodule\n",
      g);
  EXPECT_FALSE(g.diag.HasErrors());
}

TEST(MissingMemberOutsideProcedures, AnAssignedOneIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef struct packed {logic hi, lo;} two;
  two v, x;
  wire two w;
  assign v.mid = 1;
  assign w.mid = 1;
  initial x.mid = 1;
  initial #1 $display("%b", x.mid);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 5,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 6,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 7,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 8,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(MissingMemberOutsideProcedures, OneOfAUwireIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef struct packed {logic hi, lo;} two;
  uwire two s;
  assign s.mid = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 4,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(MissingMemberOutsideProcedures, EachItemThatReadsOrDrivesOneIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module sub(input logic i, output logic o);
  assign o = i;
endmodule
module t;
  typedef struct packed {logic hi, lo;} two;
  two x, y; wire two z;
  wire a, g, h;
  assign a = x.mid;
  wire d = x.mid;
  logic e = x.mid;
  sub u(.i(x.mid), .o(h));
  sub v(.i(a), .o(y.mid));
  buf k(g, x.mid);
  buf l(z.mid, h);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 8,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 9,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 10,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 11,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 12,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 13,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 14,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 7u);
}

TEST(MissingMemberOutsideProcedures, OneInAGenerateBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef struct packed {logic hi, lo;} two;
  two x, y;
  if (1) begin : g
    wire a;
    assign a = x.mid;
    assign y.mid = 1;
    logic e = x.mid;
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 6,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 7,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 8,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(MissingMemberOutsideProcedures, OneOfANetIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef struct packed {logic hi, lo;} two;
  nettype two nt;
  wire two w;
  nt n;
  logic a, b;
  initial a = w.mid;
  initial b = n.mid;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 7,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'nt' has no member named 'mid'", 8,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(MissingMemberOutsideProcedures, OneInADeclarationIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef struct packed {logic hi, lo;} two;
  two m;
  sequence s;
    @(posedge m.hi) m.mid;
  endsequence
  property p;
    @(posedge m.hi) m.mid;
  endproperty
  assert property (@(posedge m.hi) m.mid);
  covergroup cg @(posedge m.hi);
    coverpoint m.mid;
  endgroup
  clocking cb @(posedge m.hi);
    input c = m.mid;
  endclocking
  class C;
    logic q = m.mid;
  endclass
  always @(m.mid) ;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 5,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 8,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 10,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 12,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 15,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 18,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 20,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 7u);
}

TEST(MissingMemberOutsideProcedures, OneInAnAssertionIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef struct packed {logic hi, lo;} two;
  two m;
  logic clk, a;
  always @(posedge clk) begin
    assert property (a |-> m.mid);
    cover property (@(posedge m.mid) a);
  end assert property (@(posedge clk) disable iff (m.mid) a);
  assert property (@(posedge clk) a) else m.mid = 1;
  cover sequence (@(posedge clk) a ##1 m.mid);
  covergroup cg with function sample(two s);
    coverpoint s.mid;
    coverpoint s.hi iff (m.mid);
  endgroup
  if (1) begin : g
    assert property (@(posedge clk) m.mid);
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 6,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 7,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 8,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 9,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 10,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 12,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 13,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 16,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 8u);
}

TEST(MissingMemberOutsideProcedures, OneInAnInterfaceOrProgramIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  typedef struct packed {logic hi, lo;} two;
  two z;
  wire a;
  assign a = z.mid;
endinterface
program pr;
  typedef struct packed {logic hi, lo;} two;
  two z;
  logic b = z.mid;
endprogram
module t;
  bus i();
  pr q();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 5,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 10,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(MissingMemberOutsideProcedures, TheMembersInDeclarationsAreAccepted) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  typedef struct packed {logic hi, lo;} two;
  two m;
  sequence s;
    @(posedge m.hi) m.lo;
  endsequence
  property p;
    @(posedge m.hi) m.lo;
  endproperty
  assert property (@(posedge m.hi) m.lo);
  covergroup cg @(posedge m.hi);
    coverpoint m.lo;
  endgroup
  clocking cb @(posedge m.hi);
    input c = m.lo;
  endclocking
  class C;
    logic q = m.lo;
  endclass
  always @(m.lo) ;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(MissingMemberOutsideProcedures,
     TheMembersInAnInterfaceOrProgramAreAccepted) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  typedef struct packed {logic hi, lo;} two;
  two z;
  wire a;
  assign a = z.hi;
endinterface
program pr;
  typedef struct packed {logic hi, lo;} two;
  two z;
  logic b = z.hi;
endprogram
module t;
  bus i();
  pr q();
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(MissingMemberBehindAPath, EachOneIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed { logic [1:0] a; logic b; } two;
typedef struct { two s; two v[2]; } outer;
module low;
  uwire two w;
  two x;
  outer y;
  if (1) begin : g
    two z;
  end
endmodule
module mid;
  low l();
endmodule
module t;
  low m();
  mid n();
  logic c;
  assign m.w.nosuch = 1;
  initial begin
    m.x.nosuch = 1;
    n.l.x.nosuch = 1;
    t.n.l.x.nosuch = 1;
    m.g.z.nosuch = 1;
    m.y.s.nosuch = 1;
    m.y.v[1].nosuch = 1;
    c = m.x.nosuch;
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'nosuch'", 18,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'nosuch'", 20,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'nosuch'", 21,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'nosuch'", 22,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'nosuch'", 23,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'nosuch'", 24,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'nosuch'", 25,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'nosuch'", 26,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 8u);
}

TEST(MissingMemberOfOuterData, OneOfANetOfTheUnitIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed { logic a; logic b; } two;
wire two y;
module t;
  initial $display("%b", y.mid);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 4,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(MissingMemberBehindAPath, AnotherTypeOfTheNameDoesNotGiveIt) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed { logic [3:0] a, b; } S;
module low;
  S s = 8'hab;
  typedef struct packed { logic [3:0] c, d; } S;
  S own = 8'hcd;
endmodule
module t;
  low m();
  initial begin
    m.s.c = 1;
    m.own.a = 1;
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'S' has no member named 'c'", 10,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'S' has no member named 'a'", 11,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(MemberOfATypeParameter, TheBodysComesBeforeATypedefOutside) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed { logic a; } T;
typedef struct packed { logic b; } U;
module low;
  parameter type T = U;
  struct packed { T f; } s;
  initial s.f.b = 1;
endmodule
module t;
  low m();
  initial #1 m.s.f.b = 0;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(MissingMemberBehindAPath, AnUnnamedStructureIsCalledByItsVariable) {
  ElabFixture f;
  ElaborateSrc(R"(module low;
  struct packed { logic a; } v[2];
endmodule
module t;
  low m();
  struct packed { logic a; } w[2];
  initial begin
    m.v[1].nosuch = 1;
    w[1].nosuch = 1;
  end
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the structure of 'v' has no member named 'nosuch'",
                            8, "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the structure of 'w' has no member named 'nosuch'",
                            9, "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(MissingMemberOfOuterData, OneOfANetIsReportedInAMethod) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed { logic a; logic b; } two;
module t;
  wire two y;
  class C;
    function logic f();
      return y.mid;
    endfunction
  endclass
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 6,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(MissingMemberOfOuterData, OneOfANetIsReportedInAFunctionOfTheUnit) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed { logic a; logic b; } two;
wire two y;
function logic f();
  return y.mid;
endfunction
module t;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 4,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
