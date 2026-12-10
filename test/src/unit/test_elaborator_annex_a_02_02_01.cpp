#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string_view>
#include <utility>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

TEST(NetAndVariableTypeElaboration, IntegerVectorTypeLogic) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic [7:0] x;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, IntegerAtomTypesElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  byte b;\n"
      "  shortint s;\n"
      "  int i;\n"
      "  longint l;\n"
      "  integer n;\n"
      "  time t;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, NonIntegerTypesElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  real r;\n"
      "  shortreal s;\n"
      "  realtime t;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, NetTypesElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  wire w;\n"
      "  tri t;\n"
      "  wand wa;\n"
      "  wor wo;\n"
      "  uwire u;\n"
      "  supply0 s0;\n"
      "  supply1 s1;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, SigningExplicitElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic signed   [7:0] s;\n"
      "  integer unsigned u;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, StructUnionElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [3:0] a; logic [3:0] b; } s_t;\n"
      "  s_t s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, UnionTaggedElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef union tagged { int v; void none; } u_t;\n"
      "  u_t u;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, StringChandleEventElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  string s;\n"
      "  chandle h;\n"
      "  event e;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, VarDataTypeElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m(input var int x);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, StructMemberAttributeInstanceCrossLink) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct packed {\n"
      "    (* keep *) logic [3:0] a;\n"
      "    logic [3:0] b;\n"
      "  } s_t;\n"
      "  s_t s;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration,
     PackedDimensionConstantExpressionCrossLink) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  parameter N = 8;\n"
      "  logic [N-1:0] x;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, TypeReferenceElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int x;\n"
      "  var type(x) y;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, EnumBaseTypeElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef enum logic [2:0] { A = 0, B = 1, C = 4 } e_t;\n"
      "  e_t x;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, EnumNameRangeElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef enum bit [1:0] { S[3] } e_t;\n"
      "  e_t x;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, ConstDeclarationElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  const int W = 8;\n"
      "  logic [W-1:0] data;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(NetAndVariableTypeElaboration, TypeNamedThroughTheUnitScopeIsTheUnits) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "typedef logic [3:0] T;\n"
      "class C;\n"
      "  typedef int U;\n"
      "endclass\n"
      "module m;\n"
      "  typedef byte T;\n"
      "  $unit::T a;\n"
      "  $unit::C::U b;\n"
      "  T c;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  for (const auto& [kName, kWidth] :
       {std::pair<std::string_view, uint32_t>{"a", 4}, {"b", 32}, {"c", 8}}) {
    const RtlirVariable* var = FindVar(design, "m", kName);
    ASSERT_NE(var, nullptr) << kName;
    EXPECT_EQ(var->width, kWidth) << kName;
  }
}

TEST(NetAndVariableTypeElaboration, NettypeOfAUnitClassOrDynamicArrayRejected) {
  ElabFixture f;
  Elaborate(
      "class C;\n"
      "endclass\n"
      "typedef real DA[];\n"
      "module m;\n"
      "  nettype $unit::C nc;\n"
      "  nettype $unit::DA nd;\n"
      "endmodule\n",
      f);
  for (const auto& [kName, kLine] :
       {std::pair<std::string_view, int>{"nc", 5}, {"nd", 6}}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              std::format("data type of user-defined nettype "
                                          "'{}' is not a legal nettype data "
                                          "type",
                                          kName),
                              kLine, "6.6.7"));
  }
}

TEST(NetAndVariableTypeElaboration, APackedDimensionAfterABodyPortsNettype) {
  ElabFixture f;
  Elaborate(
      "module m(p, q);\n"
      "  nettype logic [3:0] nt;\n"
      "  input nt [1:0] p;\n"
      "  input nt q;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a net of nettype 'nt' takes the nettype's data "
                            "type, and no packed dimension follows its name",
                            3, "A.2.2.1"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "a net of nettype 'nt' takes", 4, "A.2.2.1"));
}

TEST(NetAndVariableTypeElaboration, APackedDimensionAfterAnAnsiPortsNettype) {
  ElabFixture f;
  Elaborate(
      "package P;\n"
      "  nettype logic [3:0] pnt;\n"
      "endpackage\n"
      "module n(input P::pnt [1:0] a,\n"
      "         input P::pnt b);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "a net of nettype 'P::pnt' takes the nettype's "
                            "data type, and no packed dimension follows its "
                            "name",
                            4, "A.2.2.1"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "a net of nettype 'P::pnt' takes", 5, "A.2.2.1"));
}

TEST(NetAndVariableTypeElaboration,
     DISABLED_EnumBaseTypedefOfAClassTypeElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C; typedef bit [3:0] t; endclass\n"
      "module m;\n"
      "  typedef C::t ct;\n"
      "  enum ct {A} e;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
