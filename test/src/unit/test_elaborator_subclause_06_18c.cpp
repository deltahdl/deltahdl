#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(UserDefinedTypeElaboration, TypedefArrayIsNoElementForMemberChecks) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef string sa_t [2];\n"
      "  typedef enum {A, B} e_t;\n"
      "  typedef e_t ea_t [2];\n"
      "  initial begin\n"
      "    sa_t s;\n"
      "    ea_t e;\n"
      "    s.reverse();\n"
      "    e.reverse();\n"
      "    s[0].foo();\n"
      "    e[1].bar();\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(
      diags, "'foo' is not a built-in method of the string 's'", 10, "6.16"));
  EXPECT_TRUE(ReportedError(
      diags, "'bar' is not a built-in method of the enumeration 'e'", 11,
      "6.19.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(UserDefinedTypeElaboration, ClassTypedefArrayIsAnArrayOfHandles) {
  ElabFixture f;
  ElaborateSrc(
      "class C; endclass\n"
      "module m;\n"
      "  typedef C ca_t [2];\n"
      "  ca_t c;\n"
      "  initial begin\n"
      "    c.reverse();\n"
      "    c[0].baz();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'C' has no member named 'baz'", 7, "8.6"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(UserDefinedTypeElaboration,
     TypeOperatorTypedefInAGenerateBlockIsNoForwardTypedef) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int v;\n"
      "  typedef type(v) mt;\n"
      "  if (1) begin : g\n"
      "    typedef type(v) gt;\n"
      "    typedef gf;\n"
      "  end else begin : e\n"
      "    typedef type(v) et;\n"
      "    typedef ef;\n"
      "  end\n"
      "  case (1)\n"
      "    1: begin : c\n"
      "      typedef type(v) ct;\n"
      "      typedef cf;\n"
      "    end\n"
      "  endcase\n"
      "  for (genvar i = 0; i < 1; i++) begin : l\n"
      "    typedef type(v) lt;\n"
      "    typedef lf;\n"
      "  end\n"
      "endmodule\n",
      f);
  auto forward_reported = [&](std::string_view name, uint32_t line) {
    return ReportedError(f.diag.Diagnostics(),
                         std::format("forward typedef '{}' is never resolved "
                                     "by a definition in the same scope",
                                     name),
                         line, "6.18");
  };
  EXPECT_FALSE(forward_reported("mt", 3));
  EXPECT_FALSE(forward_reported("gt", 5));
  EXPECT_TRUE(forward_reported("gf", 6));
  EXPECT_FALSE(forward_reported("et", 8));
  EXPECT_TRUE(forward_reported("ef", 9));
  EXPECT_FALSE(forward_reported("ct", 13));
  EXPECT_TRUE(forward_reported("cf", 14));
  EXPECT_FALSE(forward_reported("lt", 18));
  EXPECT_TRUE(forward_reported("lf", 19));
}

}  // namespace
