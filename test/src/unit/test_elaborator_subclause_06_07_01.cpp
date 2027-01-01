#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "common/source_loc.h"
#include "elaborator/net_data_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

const RtlirNet* FindNet(const RtlirDesign* design, std::string_view name) {
  for (const auto& net : design->top_modules[0]->nets) {
    if (net.name == name) return &net;
  }
  return nullptr;
}

TEST(NetDataType, LogicIsValid) {
  ElabFixture f;
  auto* design = ElaborateSrc("module m; wire logic [7:0] w; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, PackedStructIsValid) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire struct packed { logic ecc; logic [7:0] data; } memsig;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, TypedefToLogicIsValid) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef logic [31:0] addressT;\n"
      "  wire addressT w1;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, TypedefToTwoStateBitIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef bit [7:0] byteT;\n"
      "  wire byteT w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 3, "6.7.1"));
}

TEST(NetDataType, TypedefChainEndingInATwoStateTypeIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef bit [7:0] byteT;\n"
      "  typedef byteT wordT;\n"
      "  wire wordT w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 4, "6.7.1"));
}

TEST(NetDataType, TypedefToRealIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef real realT;\n"
      "  wire realT w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 3, "6.7.1"));
}

TEST(NetDataType, TypedefToEnumWithTwoStateBaseIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef enum bit [1:0] { RED, GREEN, BLUE } colorT;\n"
      "  wire colorT w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 3, "6.7.1"));
}

TEST(NetDataType, TypedefToEnumWithFourStateBaseIsValid) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef enum logic [1:0] { RED, GREEN, BLUE } colorT;\n"
      "  wire colorT w;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, TypedefToAllTwoStatePackedStructIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { bit [3:0] lo; bit [3:0] hi; } wordT;\n"
      "  wire wordT w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 3, "6.7.1"));
}

TEST(NetDataType, TypedefToMixedStatePackedStructIsValid) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [3:0] lo; bit [3:0] hi; } wordT;\n"
      "  wire wordT w;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, FixedUnpackedArrayOfLogicIsValid) {
  ElabFixture f;
  ElaborateSrc("module m; wire logic w [0:3]; endmodule\n", f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, UnpackedStructNetIsValid) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct { logic [7:0] a; logic [7:0] b; } t;\n"
      "  wire t w;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, UnpackedUnionNetIsValid) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef union { logic [7:0] a; logic [7:0] b; } t;\n"
      "  wire t w;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, TwoStateBitIsRejected) {
  ElabFixture f;
  ElaborateSrc("module m; wire bit [3:0] b; endmodule\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 1, "6.7.1"));
}

TEST(NetDataType, UnpackedStructNetWithRealMemberIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire struct { logic [7:0] a; real r; } w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unpacked struct/union net member must be a valid net data type", 2,
      "6.7.1"));
}

TEST(NetDataType, RealIsRejected) {
  ElabFixture f;
  ElaborateSrc("module m; wire real r; endmodule\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 1, "6.7.1"));
}

TEST(NetDataType, UnpackedArrayOfRealIsRejected) {
  ElabFixture f;
  ElaborateSrc("module m; wire real arr [0:3]; endmodule\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 1, "6.7.1"));
}

TEST(NetDataType, TwoStatePackedStructIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire struct packed { bit [3:0] lo; bit [3:0] hi; } s;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 2, "6.7.1"));
}

TEST(NetDataType, EnumWithNoBaseIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire enum { RED, GREEN, BLUE } e;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 2, "6.7.1"));
}

TEST(NetDataType, EnumWithFourStateBaseIsValid) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire enum logic [1:0] { RED, GREEN, BLUE } e;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, EnumWithTwoStateBaseIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire enum bit [1:0] { RED, GREEN, BLUE } e;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 2, "6.7.1"));
}

TEST(NetDataType, MixedStatePackedStructIsValid) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire struct packed { logic [3:0] lo; bit [3:0] hi; } s;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, ImplicitNetIsSingleBit) {
  ElabFixture f;
  auto* design = ElaborateSrc("module m; wire w; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* net = FindNet(design, "w");
  ASSERT_NE(net, nullptr);
  EXPECT_EQ(net->width, 1u);
}

TEST(NetDataType, ImplicitNetWithRangeMatchesExplicitLogic) {
  ElabFixture f;
  auto* design = ElaborateSrc("module m; wire [15:0] ww; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* net = FindNet(design, "ww");
  ASSERT_NE(net, nullptr);
  EXPECT_EQ(net->width, 16u);
}

TEST(NetDataType, ImplicitSignedNetIsLogic) {
  ElabFixture f;
  auto* design = ElaborateSrc("module m; wire signed w; endmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* net = FindNet(design, "w");
  ASSERT_NE(net, nullptr);
  EXPECT_EQ(net->width, 1u);
  EXPECT_TRUE(net->is_signed);
}

TEST(InterconnectNet, AssignmentExpressionIsRejected) {
  ElabFixture f;
  ElaborateSrc("module m; interconnect w = 1'b0; endmodule\n", f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "an interconnect net cannot be given a value where it is declared", 1,
      "10.3.1"));
}

TEST(InterconnectNet, PlainInterconnectIsAccepted) {
  ElabFixture f;
  ElaborateSrc("module m; interconnect w; endmodule\n", f);
  EXPECT_FALSE(f.has_errors);
}

TEST(InterconnectNet, SingleDelayIsAccepted) {
  ElabFixture f;
  ElaborateSrc("module m; interconnect #5 w; endmodule\n", f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, TypedefStructNetCarriesItsAggregate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [7:0] opcode; logic [23:0] imm; } "
      "instruction_t;\n"
      "  wire instruction_t w;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* net = FindNet(design, "w");
  ASSERT_NE(net, nullptr);
  EXPECT_EQ(net->width, 32u);
  ASSERT_NE(net->dtype, nullptr);
  ASSERT_EQ(net->dtype->struct_members.size(), 2u);
  EXPECT_EQ(net->dtype->struct_members[0].name, "opcode");
  EXPECT_EQ(net->dtype->struct_members[1].name, "imm");
}

TEST(NetDataType, ImportedAndAnonymousStructNetsCarryTheirAggregates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "package A;\n"
      "  typedef struct packed { logic [7:0] opcode; logic [23:0] imm; } "
      "instruction_t;\n"
      "endpackage\n"
      "module m;\n"
      "  import A::instruction_t;\n"
      "  wire instruction_t w;\n"
      "  wire struct packed { logic ecc; logic [7:0] data; } memsig;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* w = FindNet(design, "w");
  ASSERT_NE(w, nullptr);
  ASSERT_NE(w->dtype, nullptr);
  EXPECT_EQ(w->dtype->struct_members.size(), 2u);
  auto* memsig = FindNet(design, "memsig");
  ASSERT_NE(memsig, nullptr);
  EXPECT_EQ(memsig->width, 9u);
  ASSERT_NE(memsig->dtype, nullptr);
  ASSERT_EQ(memsig->dtype->struct_members.size(), 2u);
  EXPECT_EQ(memsig->dtype->struct_members[0].name, "ecc");
}

TEST(NetDataType, StructNetCarriesItsAggregateUnderAPackedDimensionAlone) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [7:0] opcode; logic [23:0] imm; } "
      "instruction_t;\n"
      "  wire instruction_t u [2];\n"
      "  wire instruction_t [1:0] v;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* u = FindNet(design, "u");
  ASSERT_NE(u, nullptr);
  EXPECT_EQ(u->dtype, nullptr);
  auto* v = FindNet(design, "v");
  ASSERT_NE(v, nullptr);
  ASSERT_NE(v->dtype, nullptr);
  EXPECT_NE(v->dtype->packed_dim_left, nullptr);
  EXPECT_EQ(v->dtype->struct_members.size(), 2u);
}

void ExpectNetDimensionReported(const std::string& items) {
  ElabFixture f;
  const std::string kSrc = "module m;\n" + items + "\nendmodule\n";
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a net's unpacked dimension must be fixed-size",
                            LineHolding(kSrc, "wire logic w"), "6.7"));
}

TEST(NetDataType, DynamicDimensionOnANetIsRejected) {
  ExpectNetDimensionReported("  wire logic w[];");
}

TEST(NetDataType, QueueDimensionOnANetIsRejected) {
  ExpectNetDimensionReported("  wire logic w[$];");
}

TEST(NetDataType, AssociativeDimensionOnANetIsRejected) {
  ExpectNetDimensionReported("  wire logic w[int];");
}

TEST(NetDataType, WildcardAssociativeDimensionOnANetIsRejected) {
  ExpectNetDimensionReported("  wire logic w[*];");
}

TEST(NetDataType, TypedefIndexedDimensionOnANetIsRejected) {
  ExpectNetDimensionReported("  typedef int k_t;\n  wire logic w[k_t];");
}

TEST(NetDataType, ClassIndexedDimensionOnANetIsRejected) {
  ExpectNetDimensionReported("  class K; endclass\n  wire logic w[K];");
}

TEST(NetDataType, QueueDimensionOnANettypeNetIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  nettype logic [3:0] nt;\n"
      "  nt w[$];\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a net's unpacked dimension must be fixed-size", 3,
                            "6.7"));
}

TEST(NetDataType, TypedefOfADynamicArrayIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef logic da_t[];\n"
      "  wire da_t w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be a fixed-size array", 3,
                            "6.7.1"));
}

TEST(NetDataType, ParameterSizedDimensionAndFixedArrayTypedefAreValid) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  parameter int N = 3;\n"
      "  typedef logic fa_t[2];\n"
      "  wire logic w[N];\n"
      "  wire fa_t v;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, UnpackedStructNetWithATwoStateMemberIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire struct { logic [3:0] a; bit b; } w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unpacked struct/union net member must be a valid net data type", 2,
      "6.7.1"));
}

TEST(NetDataType, UnpackedStructNetWithATypedefTwoStateMemberIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int i_t;\n"
      "  wire struct { logic [3:0] a; i_t b; } w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unpacked struct/union net member must be a valid net data type", 3,
      "6.7.1"));
}

TEST(NetDataType, UnpackedUnionNetWithATwoStatePackedStructMemberIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire union { logic [7:0] a; struct packed { bit [7:0] x; } b; } w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "unpacked struct/union net member must be a valid net data type", 2,
      "6.7.1"));
}

TEST(NetDataType, UnpackedStructNetWithFourStateNamedAndNestedMembersIsValid) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef logic [3:0] n_t;\n"
      "  wire struct { n_t a; struct { logic c; } s; } w;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, PackedStructNetWithTwoStateTypedefMembersIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef bit [3:0] nib_t;\n"
      "  wire struct packed { nib_t a; bit b; } w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 3, "6.7.1"));
}

TEST(NetDataType, PackedStructNetWithATwoStateNestedStructIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire struct packed { struct packed { bit x; } s; int b; } w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 2, "6.7.1"));
}

TEST(NetDataType, PackedStructNetWithATwoStateEnumMemberIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef enum bit [1:0] { A, B } e_t;\n"
      "  wire struct packed { e_t e; bit b; } w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 3, "6.7.1"));
}

TEST(NetDataType, PackedStructNetWithFourStateNamedOrNestedMembersIsValid) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef logic [3:0] nib_t;\n"
      "  wire struct packed { nib_t a; bit b; } w;\n"
      "  wire struct packed { struct packed { logic x; } s; int b; } v;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetDataType, TwoStateSoftUnionNetIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  wire union soft { bit [3:0] a; bit [1:0] b; } w;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "net data type must be 4-state", 2, "6.7.1"));
}

TEST(NetDataType, TypesResolvingToNothingAreNotReported) {
  ElabFixture f;
  DataType to_b;
  to_b.kind = DataTypeKind::kNamed;
  to_b.type_name = "b_t";
  DataType to_a = to_b;
  to_a.type_name = "a_t";
  DataType to_missing = to_b;
  to_missing.type_name = "missing_t";
  StructMember missing;
  missing.type_kind = DataTypeKind::kNamed;
  missing.type_name = "missing_t";
  StructMember dangling = missing;
  dangling.type_name = "dangling_t";
  DataType packed_missing;
  packed_missing.kind = DataTypeKind::kStruct;
  packed_missing.is_packed = true;
  packed_missing.struct_members = {missing};
  DataType packed_dangling = packed_missing;
  packed_dangling.struct_members = {dangling};
  DataType unpacked;
  unpacked.kind = DataTypeKind::kStruct;
  unpacked.struct_members = {missing, dangling};
  const TypedefMap kTable{
      {"a_t", to_b}, {"b_t", to_a}, {"dangling_t", to_missing}};

  for (const DataType* type :
       {&to_a, &packed_missing, &packed_dangling, &unpacked}) {
    ValidateNetDataTypeIs4State(*type,
                                {kTable, [](const DataType&) { return false; }},
                                f.diag, SourceLoc{});
  }
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(NetDataType, ClassCovergroupAndVirtualInterfaceNetsAreRejected) {
  const std::string kHead =
      "class C;\n"
      "endclass\n"
      "package p;\n"
      "  class D;\n"
      "  endclass\n"
      "endpackage\n"
      "interface I;\n"
      "endinterface\n"
      "class P #(int N = 1);\n"
      "endclass\n"
      "module m;\n"
      "  typedef C CT;\n"
      "  typedef struct { C c; } S;\n"
      "  typedef P#(2) P2;\n"
      "  typedef virtual I VI;\n"
      "  covergroup cg;\n"
      "  endgroup\n";
  for (const char* decl :
       {"  wire C w;\n", "  tri C w;\n", "  wire CT w;\n", "  wire p::D w;\n",
        "  wire C w [2];\n", "  wire P2 w;\n", "  wire semaphore w;\n",
        "  wire std::mailbox w;\n", "  wire cg w;\n", "  wire virtual I w;\n",
        "  wire virtual interface I w;\n", "  wire VI w;\n"}) {
    ElabFixture f;
    ElaborateSrc(kHead + decl + "endmodule\n", f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "net data type must be 4-state", 18, "6.7.1"))
        << decl;
  }
  for (const char* decl :
       {"  wire S w;\n", "  wire struct { logic a; CT c; } w;\n",
        "  wire struct { p::D d; } w;\n", "  wire struct { cg g; } w;\n"}) {
    ElabFixture f;
    ElaborateSrc(kHead + decl + "endmodule\n", f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "unpacked struct/union net member must be a valid net data type", 18,
        "6.7.1"))
        << decl;
  }
  ElabFixture f;
  ElaborateSrc(kHead +
                   "  typedef struct { logic c; } L;\n"
                   "  wire logic w;\n"
                   "  wire L v;\n"
                   "  C h;\n"
                   "  virtual I vi;\n"
                   "endmodule\n",
               f);
  EXPECT_FALSE(f.has_errors);
}

std::string WithNetType(std::string_view text, std::string_view type) {
  std::string src(text);
  src.replace(src.find("TYPE"), 4, type);
  return src;
}

TEST(NetDataType, ObjectTwoStateAndRealNetsAreRejectedInEveryPlace) {
  struct Place {
    std::string_view text;
    uint32_t line;
    bool is_port = false;
  };
  const std::string kPrelude =
      "interface I;\n"
      "endinterface\n"
      "class C;\n"
      "endclass\n"
      "typedef C CT;\n"
      "covergroup cg;\n"
      "endgroup\n";
  for (const Place& place : {
           Place{"module top;\n  wire TYPE w;\nendmodule\n", 9},
           Place{"interface host;\n  wire TYPE w;\nendinterface\n"
                 "module top;\n  host h();\nendmodule\n",
                 9},
           Place{"program host;\n  wire TYPE w;\nendprogram\n"
                 "module top;\n  host h();\nendmodule\n",
                 9},
           Place{"module top;\n  if (1) begin : g\n    wire TYPE w;\n  end\n"
                 "endmodule\n",
                 10},
           Place{"module top;\n  for (genvar k = 0; k < 1; k++) begin : g\n"
                 "    wire TYPE w;\n  end\nendmodule\n",
                 10},
           Place{"wire TYPE w;\nmodule top;\nendmodule\n", 8},
           Place{"package q;\n  wire TYPE w;\nendpackage\n"
                 "module top;\nendmodule\n",
                 9},
           Place{"module top(input wire TYPE w);\nendmodule\n", 8, true},
           Place{"module top(input TYPE w);\nendmodule\n", 8, true},
           Place{"module top(w);\n  input wire TYPE w;\nendmodule\n", 8, true},
           Place{"interface host(input wire TYPE w);\nendinterface\n"
                 "module top;\n  host h();\nendmodule\n",
                 8, true},
           Place{"program host(input wire TYPE w);\nendprogram\n"
                 "module top;\n  host h();\nendmodule\n",
                 8, true},
       }) {
    for (std::string_view type :
         {"C", "CT", "cg", "virtual I", "semaphore", "bit", "real"}) {
      ElabFixture f;
      ElaborateSrc(kPrelude + WithNetType(place.text, type), f);
      const bool kPortOfVirtualInterface = place.is_port && type == "virtual I";
      EXPECT_TRUE(
          kPortOfVirtualInterface
              ? ReportedError(f.diag.Diagnostics(),
                              "virtual interface cannot be used as a port type",
                              place.line, "25.9")
              : ReportedError(f.diag.Diagnostics(),
                              "net data type must be 4-state", place.line,
                              "6.7.1"))
          << type << " in\n"
          << place.text;
    }
    ElabFixture f;
    ElaborateSrc(kPrelude + WithNetType(place.text, "logic [1:0]"), f);
    EXPECT_FALSE(f.has_errors) << place.text;
  }
}

TEST(NetDataType, PackageOwnClassAndCovergroupNetsAreRejected) {
  ElabFixture f;
  ElaborateSrc(
      "package q;\n"
      "  class D;\n"
      "  endclass\n"
      "  covergroup cg;\n"
      "  endgroup\n"
      "  typedef D DT;\n"
      "  wire D a;\n"
      "  wire cg b;\n"
      "  wire DT c;\n"
      "  wire q::D e;\n"
      "  wire logic [1:0] g;\n"
      "endpackage\n"
      "module top;\n"
      "endmodule\n",
      f);
  for (uint32_t line : {7U, 8U, 9U, 10U}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "net data type must be 4-state", line, "6.7.1"));
  }
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 11));
}

struct PortForm {
  std::string_view port;
  bool in_body;
  bool is_legal;
};

constexpr PortForm kPortForms[] = {
    {"input bit x", false, false},        {"input int x", false, false},
    {"input real x", false, false},       {"inout int x", false, false},
    {"output wire int x", false, false},  {"input wire int x", true, false},
    {"inout int x", true, false},         {"inout real x", true, false},
    {"input var int x", false, true},     {"output int x", false, true},
    {"input logic [3:0] x", false, true}, {"input var int x", true, true},
    {"inout logic [31:0] x", true, true},
};

TEST(NetDataType, APortThatIsANetTakesAFourStateTypeInEveryDesignElement) {
  for (std::string_view kind : {"module", "interface", "program"}) {
    for (const PortForm& form : kPortForms) {
      const std::string kPort(form.port);
      const std::string kSrc =
          std::string(kind) + " host(\n" +
          (form.in_body ? "  x);\n  " + kPort + ";\n" : "  " + kPort + ");\n") +
          "end" + std::string(kind) + "\nmodule top;\n  host h();\nendmodule\n";
      SCOPED_TRACE(kSrc);
      ElabFixture f;
      ElaborateSrc(kSrc, f, "top");
      EXPECT_EQ(f.diag.ErrorCount(), form.is_legal ? 0U : 1U);
      EXPECT_EQ(ReportedError(f.diag.Diagnostics(),
                              "net data type must be 4-state", 2, "6.7.1"),
                !form.is_legal);
    }
  }
}

}  // namespace
