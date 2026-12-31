#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string InClassOfSub(std::string_view members) {
  return std::string(
             "interface i; typedef logic [4:0] t; endinterface\n"
             "module sub(i p, input logic d);\n"
             "  class K;\n")
      .append(members)
      .append(
          "  endclass\n"
          "endmodule\n"
          "module top; i n(); logic d; sub s(n, d); sub r(n, d); endmodule\n");
}

void ExpectReported(std::string_view members, std::string_view message,
                    std::string_view marker) {
  const std::string kSrc = InClassOfSub(members);
  SCOPED_TRACE(kSrc);
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message,
                            LineHolding(kSrc, marker), "6.18"));
}

TEST(ClassInterfaceTypedefElaboration, ATypeTheInterfaceLacksIsReported) {
  constexpr std::string_view kMessage = "interface port 'p' names no type 'w'";
  ExpectReported("    typedef p.w u;\n", kMessage, "typedef p.w");
  ExpectReported("    class N;\n      typedef p.w u;\n    endclass\n", kMessage,
                 "typedef p.w");
}

TEST(ClassInterfaceTypedefElaboration, ANameThatIsNoInterfacePortIsReported) {
  ExpectReported("    typedef q.t u;\n",
                 "'q' is not an interface port of 'sub'", "typedef q.t");
  ExpectReported("    typedef d.t u;\n",
                 "'d' is not an interface port of 'sub'", "typedef d.t");
}

TEST(ClassInterfaceTypedefElaboration, ATypeTheInterfaceDeclaresIsAccepted) {
  EXPECT_TRUE(
      ElabOk(InClassOfSub("    typedef p.t u;\n    u v;\n"
                          "    class N;\n      typedef p.t t;\n"
                          "      t v;\n    endclass\n")));
}

TEST(ClassInterfaceTypedefElaboration,
     DISABLED_APackageAndTheUnitHaveNoInterfacePort) {
  for (const char* source : {
           R"(class K; typedef p.t w; endclass
module top; initial $display("ran"); endmodule
)",
           R"(package pk; typedef p.t w; endpackage
module top; initial $display("ran"); endmodule
)",
           R"(package pk; class K; typedef p.t w; endclass endpackage
module top; initial $display("ran"); endmodule
)",
       }) {
    SCOPED_TRACE(source);
    ElabFixture f;
    ElaborateSrc(source, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "'p' is not an interface port",
                              LineHolding(source, "typedef p.t"), "6.18"));
  }
}

}  // namespace
