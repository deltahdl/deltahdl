#include <gtest/gtest.h>

#include <cstdint>
#include <deque>

#include "elaborator/type_eval.h"
#include "fixture_parser.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

TEST(MatchingTypesParsing, AnonymousPackedStructSameDecl) {
  auto r = Parse(
      "module m;\n"
      "  struct packed { int A; int B; } AB1, AB2;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);

  EXPECT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, MatchingTypesSameSigningModifier) {
  DataType a;
  a.kind = DataTypeKind::kByte;
  a.is_signed = true;
  DataType b;
  b.kind = DataTypeKind::kByte;
  b.is_signed = true;
  EXPECT_TRUE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchNamedSameType) {
  DataType a;
  a.kind = DataTypeKind::kNamed;
  a.type_name = "mytype";
  DataType b;
  b.kind = DataTypeKind::kNamed;
  b.type_name = "mytype";
  EXPECT_TRUE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchNamedDifferentType) {
  DataType a;
  a.kind = DataTypeKind::kNamed;
  a.type_name = "type_a";
  DataType b;
  b.kind = DataTypeKind::kNamed;
  b.type_name = "type_b";
  EXPECT_FALSE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchBuiltin) {
  DataType a;
  a.kind = DataTypeKind::kInt;
  DataType b;
  b.kind = DataTypeKind::kInt;
  EXPECT_TRUE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchDifferent) {
  DataType a;
  a.kind = DataTypeKind::kInt;
  DataType b;
  b.kind = DataTypeKind::kReal;
  EXPECT_FALSE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchSignedness) {
  DataType a;
  a.kind = DataTypeKind::kLogic;
  a.is_signed = true;
  DataType b;
  b.kind = DataTypeKind::kLogic;
  b.is_signed = false;
  EXPECT_FALSE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, MatchingTypesBuiltinTypedef) {
  auto r = Parse(
      "module m;\n"
      "  typedef bit node;\n"
      "  node n1;\n"
      "  bit n2;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, MatchingTypesNamedTypedefStruct) {
  auto r = Parse(
      "module m;\n"
      "  typedef struct packed {int A; int B;} AB_t;\n"
      "  AB_t x1;\n"
      "  AB_t x2;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, MatchingTypesSignedBitVector) {
  auto r = Parse(
      "module m;\n"
      "  typedef bit signed [7:0] BYTE;\n"
      "  BYTE b;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, MatchingTypesArrayTypedef) {
  auto r = Parse(
      "module m;\n"
      "  typedef byte MEM_BYTES [256];\n"
      "  MEM_BYTES mem;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, TypesMatchEventToEvent) {
  DataType a;
  a.kind = DataTypeKind::kEvent;
  DataType b;
  b.kind = DataTypeKind::kEvent;
  EXPECT_TRUE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchStringToString) {
  DataType a;
  a.kind = DataTypeKind::kString;
  DataType b;
  b.kind = DataTypeKind::kString;
  EXPECT_TRUE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchChandleToHandle) {
  DataType a;
  a.kind = DataTypeKind::kChandle;
  DataType b;
  b.kind = DataTypeKind::kChandle;
  EXPECT_TRUE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchRealToReal) {
  DataType a;
  a.kind = DataTypeKind::kReal;
  DataType b;
  b.kind = DataTypeKind::kReal;
  EXPECT_TRUE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchEnumToEnum) {
  DataType a;
  a.kind = DataTypeKind::kEnum;
  DataType b;
  b.kind = DataTypeKind::kEnum;
  EXPECT_TRUE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, TypesMatchStructToStruct) {
  DataType a;
  a.kind = DataTypeKind::kStruct;
  DataType b;
  b.kind = DataTypeKind::kStruct;
  EXPECT_TRUE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, BuiltinLogicDoesNotMatchBit) {
  DataType a;
  a.kind = DataTypeKind::kLogic;
  DataType b;
  b.kind = DataTypeKind::kBit;
  EXPECT_FALSE(TypesMatch(a, b));
}

TEST(MatchingTypesParsing, AnonymousEnumSameDeclParses) {
  auto r = Parse(
      "module m;\n"
      "  enum {RED, GREEN, BLUE} color1, color2;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, AnonymousUnionSameDeclParses) {
  auto r = Parse(
      "module m;\n"
      "  union packed {int i; logic [31:0] l;} u1, u2;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, TwoAnonymousStructDifferentDeclsParses) {
  auto r = Parse(
      "module m;\n"
      "  struct packed {int A; int B;} AB1;\n"
      "  struct packed {int A; int B;} AB3;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, TypedefEnumDeclParses) {
  auto r = Parse(
      "module m;\n"
      "  typedef enum {A, B, C} abc_t;\n"
      "  abc_t x;\n"
      "  abc_t y;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, TypedefUnionDeclParses) {
  auto r = Parse(
      "module m;\n"
      "  typedef union packed {int i; logic [31:0] l;} word_t;\n"
      "  word_t a;\n"
      "  word_t b;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_GE(r.cu->modules[0]->items.size(), 2u);
}

TEST(MatchingTypesParsing, ByteExplicitSignedMatchesDefault) {
  auto r = Parse(
      "module m;\n"
      "  byte b1;\n"
      "  byte signed b2;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto& items = r.cu->modules[0]->items;
  ASSERT_GE(items.size(), 2u);
  EXPECT_EQ(items[0]->data_type.is_signed, items[1]->data_type.is_signed);
}

TEST(MatchingTypesParsing, ByteExplicitUnsignedChangesDefault) {
  auto r = Parse(
      "module m;\n"
      "  byte b1;\n"
      "  byte unsigned b2;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto& items = r.cu->modules[0]->items;
  ASSERT_GE(items.size(), 2u);
  EXPECT_TRUE(items[0]->data_type.is_signed);
  EXPECT_FALSE(items[1]->data_type.is_signed);
}

TEST(MatchingTypesParsing, LogicExplicitUnsignedMatchesDefault) {
  auto r = Parse(
      "module m;\n"
      "  logic l1;\n"
      "  logic unsigned l2;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto& items = r.cu->modules[0]->items;
  ASSERT_GE(items.size(), 2u);
  EXPECT_EQ(items[0]->data_type.is_signed, items[1]->data_type.is_signed);
}

TEST(MatchingTypesParsing, PackageTypedefImportParses) {
  auto r = Parse(
      "package pkg;\n"
      "  typedef struct packed {int A;} s_t;\n"
      "endpackage\n"
      "module m;\n"
      "  import pkg::s_t;\n"
      "  s_t x;\n"
      "  s_t y;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

Expr* Number(std::deque<Expr>& made, uint64_t value) {
  Expr& e = made.emplace_back();
  e.kind = ExprKind::kIntegerLiteral;
  e.int_val = value;
  return &e;
}

Expr* Joined(std::deque<Expr>& made, TokenKind op, uint64_t left,
             uint64_t right) {
  Expr* lhs = Number(made, left);
  Expr* rhs = Number(made, right);
  Expr& e = made.emplace_back();
  e.kind = ExprKind::kBinary;
  e.op = op;
  e.lhs = lhs;
  e.rhs = rhs;
  return &e;
}

StructMember MemberOf(DataTypeKind kind) {
  StructMember member;
  member.type_kind = kind;
  member.name = "f";
  return member;
}

DataType StructOf(const StructMember& member) {
  DataType type;
  type.kind = DataTypeKind::kStruct;
  type.struct_members = {member};
  return type;
}

DataType IntArrayMember(Expr* dim) {
  StructMember member = MemberOf(DataTypeKind::kInt);
  member.unpacked_dims = {dim};
  return StructOf(member);
}

TEST(MatchingTypesParsing, OneDeclarationMatchesByTheBoundsOfItsMembers) {
  std::deque<Expr> made;
  Expr* sum = Joined(made, TokenKind::kPlus, 3, 1);
  Expr* same_sum = Joined(made, TokenKind::kPlus, 3, 1);
  Expr* four = Number(made, 4);
  Expr* one_to_four = Joined(made, TokenKind::kColon, 1, 4);
  Expr* zero_to_three = Joined(made, TokenKind::kColon, 0, 3);
  Expr* one_to_three = Joined(made, TokenKind::kColon, 1, 3);
  Expr* zero_to_four = Joined(made, TokenKind::kColon, 0, 4);
  EXPECT_TRUE(TypesMatch(IntArrayMember(sum), IntArrayMember(same_sum)));
  EXPECT_FALSE(TypesMatch(IntArrayMember(four), IntArrayMember(one_to_four)));
  EXPECT_FALSE(
      TypesMatch(IntArrayMember(zero_to_three), IntArrayMember(one_to_three)));
  EXPECT_FALSE(
      TypesMatch(IntArrayMember(zero_to_three), IntArrayMember(zero_to_four)));
}

TEST(MatchingTypesParsing, OneDeclarationMatchesByTheTypesOfItsMembers) {
  const StructMember kInt = MemberOf(DataTypeKind::kInt);
  const StructMember kReal = MemberOf(DataTypeKind::kReal);
  StructMember is_signed = kInt;
  is_signed.is_signed = true;
  EXPECT_FALSE(TypesMatch(StructOf(kInt), StructOf(kReal)));
  EXPECT_FALSE(TypesMatch(StructOf(kInt), StructOf(is_signed)));

  StructMember first = MemberOf(DataTypeKind::kNamed);
  StructMember second = first;
  first.type_name = "t1";
  second.type_name = "t2";
  EXPECT_FALSE(TypesMatch(StructOf(first), StructOf(second)));
  second.type_name = "t1";
  first.scope_name = "p";
  second.scope_name = "q";
  EXPECT_FALSE(TypesMatch(StructOf(first), StructOf(second)));

  const DataType kOfInt = StructOf(kInt);
  const DataType kOfReal = StructOf(kReal);
  const StructMember kPlain = MemberOf(DataTypeKind::kStruct);
  StructMember holds_int = kPlain;
  holds_int.nested_type = &kOfInt;
  StructMember holds_real = kPlain;
  holds_real.nested_type = &kOfReal;
  EXPECT_FALSE(TypesMatch(StructOf(holds_int), StructOf(kPlain)));
  EXPECT_FALSE(TypesMatch(StructOf(holds_int), StructOf(holds_real)));
  EXPECT_TRUE(TypesMatch(StructOf(holds_int), StructOf(holds_int)));
}

}  // namespace
