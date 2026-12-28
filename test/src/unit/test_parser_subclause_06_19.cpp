#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "elaborator/type_eval.h"
#include "fixture_parser.h"
#include "helpers_parser_verify.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(EnumerationParsing, EnumAnonymousDeclMembers) {
  auto r = Parse(
      "module m;\n"
      "  enum {IDLE, RUNNING, DONE} state;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  auto* item = FirstItem(r);
  ASSERT_NE(item, nullptr);
  EXPECT_EQ(item->data_type.kind, DataTypeKind::kEnum);
  EXPECT_EQ(item->name, "state");
  ASSERT_EQ(item->data_type.enum_members.size(), 3u);
  EXPECT_EQ(item->data_type.enum_members[0].name, "IDLE");
  EXPECT_EQ(item->data_type.enum_members[1].name, "RUNNING");
  EXPECT_EQ(item->data_type.enum_members[2].name, "DONE");
}

TEST(EnumerationParsing, EnumExplicitBaseTypeValues) {
  EXPECT_TRUE(
      ParseOk("module m;\n"
              "  enum bit [3:0] {BRONZE = 4'h3, SILVER, GOLD = 4'h5}"
              " medal;\n"
              "endmodule\n"));
}

TEST(DataTypeParsing, EnumIsIntegral) {
  EXPECT_TRUE(IsIntegralType(DataTypeKind::kEnum));
}

TEST(DataTypeParsing, EnumDefaultWidth32) {
  DataType dt;
  dt.kind = DataTypeKind::kEnum;
  EXPECT_EQ(EvalTypeWidth(dt), 32u);
}

TEST(DataTypeParsing, EnumMixedValues) {
  auto r = Parse(
      "module m;\n"
      "  enum {a=3, b=7, c} x;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& members = r.cu->modules[0]->items[0]->data_type.enum_members;
  ASSERT_EQ(members.size(), 3u);
  EXPECT_NE(members[0].value, nullptr);
  EXPECT_NE(members[1].value, nullptr);
  EXPECT_EQ(members[2].value, nullptr);
}

TEST(DataTypeParsing, Enum4StateBaseXZ) {
  auto r = Parse(
      "module m;\n"
      "  enum integer {IDLE=0, XX='x, S1=1, S2=2} state;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(EnumerationParsing, EnumTypeIdentifierBaseTypeAccepted) {
  auto r = Parse(
      "module m;\n"
      "  typedef logic [3:0] nibble_t;\n"
      "  enum nibble_t {A, B, C} state;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(EnumerationParsing, ABaseThatNamesNoTypeInReachIsReported) {
  struct WrittenBase {
    std::string source;
    uint32_t line;
  };
  const WrittenBase kBases[] = {
      {"module top;\n"
       "  typedef enum N {A, B} E;\n"
       "  E v;\n"
       "endmodule\n",
       2},
      {"module top;\n"
       "  int n;\n"
       "  typedef enum n {A, B} E;\n"
       "  E v;\n"
       "endmodule\n",
       3},
      {"module a;\n"
       "  typedef byte N;\n"
       "endmodule\n"
       "module top;\n"
       "  typedef enum N {A, B} E;\n"
       "  E v;\n"
       "endmodule\n",
       5},
      {"module a;\n"
       "  typedef byte n;\n"
       "endmodule\n"
       "module top;\n"
       "  int n;\n"
       "  typedef enum n {A, B} E;\n"
       "  E v;\n"
       "endmodule\n",
       6},
      {"package p;\n"
       "  typedef byte N;\n"
       "endpackage\n"
       "module top;\n"
       "  typedef enum N {A, B} E;\n"
       "  E v;\n"
       "endmodule\n",
       5},
      {"class C;\n"
       "  typedef byte N;\n"
       "endclass\n"
       "module top;\n"
       "  typedef enum N {A, B} E;\n"
       "  E v;\n"
       "endmodule\n",
       5},
  };
  for (const WrittenBase& base : kBases) {
    SCOPED_TRACE(base.source);
    auto r = Parse(base.source);
    EXPECT_TRUE(ReportedError(r.diags, "expected '{', got identifier",
                              base.line, "6.19"));
  }
}

}  // namespace
