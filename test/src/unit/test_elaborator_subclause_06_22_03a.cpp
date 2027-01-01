#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "elaborator/type_eval.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(AssignmentCompatibleElaboration, FunctionReturnAcceptsIntegralValue) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  function int f();\n"
      "    return 5;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentCompatibleElaboration, FunctionReturnRejectsIncompatibleValue) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  function string f();\n"
      "    return 5;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "return expression in function 'f' is not "
                            "assignment-compatible with the function's return "
                            "type",
                            3, "12.8"));
}

TEST(AssignmentCompatibleElaboration,
     FunctionReturnAcceptsRealValueIntoIntegral) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  function int f();\n"
      "    return 3.5;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentCompatibleElaboration,
     FunctionReturnAcceptsIntegralValueIntoReal) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  function real f();\n"
      "    return 5;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentCompatibleElaboration,
     FunctionReturnRejectsStringValueIntoIntegral) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  function int f();\n"
      "    string s;\n"
      "    return s;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "return expression in function 'f' is not "
                            "assignment-compatible with the function's return "
                            "type",
                            4, "12.8"));
}

TEST(AssignmentCompatibleElaboration,
     FunctionReturnAcceptsSizedSignedVectorType) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  function bit signed [31:0] f();\n"
      "    return 5;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentCompatibleElaboration, AssignRealToInt) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  real r;\n"
      "  int i;\n"
      "  initial i = r;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentCompatibleElaboration, IntAndBitSignedAreInterchangeable) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module top;\n"
      "  int x;\n"
      "  bit signed [31:0] y;\n"
      "  initial begin\n"
      "    x = y;\n"
      "    y = x;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentCompatibleElaboration, EquivalentTypesAreCompatible) {
  DataType a;
  a.kind = DataTypeKind::kLogic;
  DataType b;
  b.kind = DataTypeKind::kReg;
  EXPECT_TRUE(TypesEquivalent(a, b));
  EXPECT_TRUE(IsAssignmentCompatible(a, b));
}

TEST(AssignmentCompatibleElaboration, IntegralCompatibilityIsSymmetric) {
  DataType i;
  i.kind = DataTypeKind::kInt;
  i.is_signed = true;
  DataType l;
  l.kind = DataTypeKind::kLogic;
  EXPECT_TRUE(IsAssignmentCompatible(i, l));
  EXPECT_TRUE(IsAssignmentCompatible(l, i));

  DataType byte_t;
  byte_t.kind = DataTypeKind::kByte;
  DataType shortint_t;
  shortint_t.kind = DataTypeKind::kShortint;
  EXPECT_TRUE(IsAssignmentCompatible(byte_t, shortint_t));
  EXPECT_TRUE(IsAssignmentCompatible(shortint_t, byte_t));
}

TEST(AssignmentCompatibleElaboration, RealAndIntegralNumericConversion) {
  DataType real_t;
  real_t.kind = DataTypeKind::kReal;
  DataType logic_t;
  logic_t.kind = DataTypeKind::kLogic;
  EXPECT_TRUE(IsAssignmentCompatible(real_t, logic_t));
  EXPECT_TRUE(IsAssignmentCompatible(logic_t, real_t));

  DataType shortreal_t;
  shortreal_t.kind = DataTypeKind::kShortreal;
  DataType realtime_t;
  realtime_t.kind = DataTypeKind::kRealtime;
  EXPECT_TRUE(IsAssignmentCompatible(real_t, shortreal_t));
  EXPECT_TRUE(IsAssignmentCompatible(realtime_t, shortreal_t));
}

TEST(AssignmentCompatibleElaboration, EnumToIntegralIsOneDirectional) {
  DataType enum_t;
  enum_t.kind = DataTypeKind::kEnum;
  DataType int_t;
  int_t.kind = DataTypeKind::kInt;
  int_t.is_signed = true;
  DataType logic_t;
  logic_t.kind = DataTypeKind::kLogic;
  EXPECT_TRUE(IsAssignmentCompatible(enum_t, int_t));
  EXPECT_TRUE(IsAssignmentCompatible(enum_t, logic_t));
  EXPECT_FALSE(IsAssignmentCompatible(int_t, enum_t));
  EXPECT_FALSE(IsAssignmentCompatible(logic_t, enum_t));
}

TEST(AssignmentCompatibleElaboration, UnrelatedTypesAreNotCompatible) {
  DataType int_t;
  int_t.kind = DataTypeKind::kInt;

  DataType string_t;
  string_t.kind = DataTypeKind::kString;
  EXPECT_FALSE(IsAssignmentCompatible(string_t, int_t));

  DataType chandle_t;
  chandle_t.kind = DataTypeKind::kChandle;
  EXPECT_FALSE(IsAssignmentCompatible(chandle_t, int_t));

  DataType event_t;
  event_t.kind = DataTypeKind::kEvent;
  EXPECT_FALSE(IsAssignmentCompatible(event_t, int_t));
}

constexpr std::string_view kCompatibilityTypes =
    "  typedef enum {A, B, C} e_t;\n"
    "  typedef struct packed {bit [3:0] h, l;} ps_t;\n"
    "  typedef struct {int a;} us_t;\n";

TEST(AssignmentCompatibleElaboration,
     IntegralRealAndEnumSourcesAreAssignmentCompatible) {
  ElabFixture f;
  ElaborateSrc(std::string("module t;\n") + std::string(kCompatibilityTypes) +
                   "  int i; bit [3:0] b; logic [99:0] w; ps_t p; e_t e;\n"
                   "  real r; shortreal sr; byte y;\n"
                   "  initial begin\n"
                   "    i = b; i = w; i = p; i = e; i = r; r = i; sr = i;\n"
                   "    y = i; p = i; b = r; r = e; w = sr;\n"
                   "  end\n"
                   "endmodule\n",
               f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentCompatibleElaboration,
     DISABLED_UnpackedAggregateAssignedToAnIntegralIsReported) {
  for (std::string_view use : {"i = z;", "i = s;"}) {
    std::string src = std::string("module t;\n") +
                      std::string(kCompatibilityTypes) +
                      "  int i; int z [2]; us_t s;\n"
                      "  initial " +
                      std::string(use) + "\nendmodule\n";
    SCOPED_TRACE(src);
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "assignment-compatible",
                              LineHolding(src, use), "6.22.3"));
  }
}

TEST(AssignmentCompatibleElaboration,
     DISABLED_PackedStructureReturnedFromAnIntegralFunctionIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef struct packed {bit [7:0] p; bit [7:0] q;} pq_t;\n"
      "  pq_t g = 16'hABCD;\n"
      "  function automatic int f(); return g; endfunction\n"
      "  function automatic int h(input pq_t a); return a; endfunction\n"
      "  function automatic int k();\n"
      "    struct packed {bit [7:0] p; bit [7:0] q;} FL;\n"
      "    FL = 16'h1234;\n"
      "    return FL;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentCompatibleElaboration, DifferentEnumerationsAreNotCompatible) {
  const std::string kTypes =
      "module t;\n  typedef enum {A, B} e_t;\n  typedef enum {X, Y} f_t;\n"
      "  function automatic e_t give();\n    ";
  const std::string kEnd = " v;\n    return v;\n  endfunction\nendmodule\n";
  EXPECT_TRUE(ElabOk(kTypes + "e_t" + kEnd));
  ElabFixture f;
  ElaborateSrc(kTypes + "f_t" + kEnd, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "return expression in function 'give' is not "
                            "assignment-compatible with the function's return "
                            "type",
                            6, "12.8"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(AssignmentCompatibleElaboration, AnEnumerationPortConvertsOnlyOutwards) {
  const std::string kHead =
      "module reads(input var enum {A, B} i);\nendmodule\n"
      "module gives(output var enum {P, Q} o);\nendmodule\n"
      "module t;\n  ";
  for (std::string_view type : {"int", "logic [31:0]", "byte", "real"}) {
    const std::string kVariable = std::string(type) + " v;\n  ";
    EXPECT_TRUE(ElabOk(kHead + kVariable + "gives u(.o(v));\nendmodule\n"))
        << type;
    ElabFixture f;
    ElaborateSrc(kHead + kVariable + "reads u(.i(v));\nendmodule\n", f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "not assignment compatible with port 'i'", 7,
                              "23.3.3"))
        << type;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << type;
  }
}

DataType PackedStructOfOneByte() {
  DataType type;
  type.kind = DataTypeKind::kStruct;
  type.is_packed = true;
  StructMember nibble;
  nibble.name = "h";
  nibble.type_kind = DataTypeKind::kByte;
  type.struct_members.push_back(nibble);
  return type;
}

TEST(AssignmentCompatibleElaboration, APackedStructureIsOneOfTheIntegralTypes) {
  const DataType kPacked = PackedStructOfOneByte();
  DataType unpacked = kPacked;
  unpacked.is_packed = false;
  for (DataTypeKind kind :
       {DataTypeKind::kInt, DataTypeKind::kLogic, DataTypeKind::kReal}) {
    DataType other;
    other.kind = kind;
    EXPECT_TRUE(IsAssignmentCompatible(kPacked, other));
    EXPECT_TRUE(IsAssignmentCompatible(other, kPacked));
    EXPECT_FALSE(IsAssignmentCompatible(unpacked, other));
    EXPECT_FALSE(IsAssignmentCompatible(other, unpacked));
  }
}

TEST(AssignmentCompatibleElaboration, NoNumberConvertsToAnEnumeration) {
  DataType enumeration;
  enumeration.kind = DataTypeKind::kEnum;
  for (DataTypeKind kind :
       {DataTypeKind::kInt, DataTypeKind::kLogic, DataTypeKind::kReal,
        DataTypeKind::kShortreal, DataTypeKind::kRealtime}) {
    DataType number;
    number.kind = kind;
    EXPECT_FALSE(IsAssignmentCompatible(number, enumeration));
    EXPECT_TRUE(IsAssignmentCompatible(enumeration, number));
  }
}

TEST(AssignmentCompatibleElaboration,
     PackedStructuresWithABoundThatNamesAParameterAreIntegral) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  localparam int N = 2;\n"
             "  typedef struct packed { bit [3:0] a; } [N-1:0] s_t;\n"
             "  typedef struct packed { bit [3:0] b; } [N-1:0] u_t;\n"
             "  function automatic u_t f(input s_t x);\n"
             "    return x;\n"
             "  endfunction\n"
             "endmodule\n"));
}

}  // namespace
