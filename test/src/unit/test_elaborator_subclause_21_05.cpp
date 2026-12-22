#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string DumpIn(const std::string& call) {
  return "module t;\n"
         "  reg [7:0] mem [0:3];\n"
         "  initial " +
         call +
         ";\n"
         "endmodule\n";
}

void ExpectShapeReported(const std::string& arguments) {
  for (const char* task : {"$writememh", "$writememb"}) {
    ElabFixture f;
    ElaborateSrcAllowingParseErrors(DumpIn(std::string(task) + arguments), f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::string(task) +
            " takes a filename, a memory and an optional start address and "
            "finish address",
        3, "21.5"))
        << task << arguments;
  }
}

TEST(WritememArgumentList, NoArgumentIsReported) { ExpectShapeReported("()"); }

TEST(WritememArgumentList, AFilenameAloneIsReported) {
  ExpectShapeReported("(\"f\")");
}

TEST(WritememArgumentList, ArgumentsPastTheFinishAddressAreReported) {
  ExpectShapeReported("(\"f\", mem, 0, 3, 9)");
  ExpectShapeReported("(\"f\", mem, 0, 3, 9, 9)");
}

TEST(WritememArgumentList, AnEmptyArgumentIsReported) {
  ExpectShapeReported("(, mem)");
  ExpectShapeReported("(\"f\", , 0)");
  ExpectShapeReported("(\"f\", mem, , 1)");
}

TEST(WritememArgumentList, TwoThreeAndFourArgumentsAreAccepted) {
  for (const char* task : {"$writememh", "$writememb"}) {
    for (const char* arguments :
         {"(\"f\", mem)", "(\"f\", mem, 1)", "(\"f\", mem, 0, 3)"}) {
      ElabFixture f;
      Elaborate(DumpIn(std::string(task) + arguments), f);
      EXPECT_FALSE(f.has_errors) << task << arguments;
    }
  }
}

}  // namespace
