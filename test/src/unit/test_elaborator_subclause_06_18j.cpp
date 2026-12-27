#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string DesignWith(std::string_view declared) {
  return std::string("interface i;\n")
      .append(declared)
      .append(
          "endinterface\n"
          "module sub(i p);\n"
          "  typedef p.t w;\n"
          "  w v;\n"
          "endmodule\n"
          "module top; i n(); sub s(n); endmodule\n");
}

TEST(ForwardTypeThroughPortElaboration, AForwardTypeNeverDefinedIsReported) {
  const std::string kSrc = DesignWith("  typedef t;\n");
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "forward typedef 't' is never resolved by a "
                            "definition in the same scope",
                            LineHolding(kSrc, "typedef t;"), "6.18"));
}

TEST(ForwardTypeThroughPortElaboration, AForwardTypeDefinedIsAccepted) {
  EXPECT_TRUE(ElabOk(DesignWith("  typedef t;\n  typedef logic [6:0] t;\n")));
  EXPECT_TRUE(ElabOk(DesignWith("  typedef logic [6:0] t;\n  typedef t;\n")));
}

}  // namespace
