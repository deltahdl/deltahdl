#include <gtest/gtest.h>

#include <string>

#include "fixture_parser.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kOneArgument[] = {
    "$ln",   "$log10", "$exp",  "$sqrt",  "$floor", "$ceil",
    "$sin",  "$cos",   "$tan",  "$asin",  "$acos",  "$atan",
    "$sinh", "$cosh",  "$tanh", "$asinh", "$acosh", "$atanh"};

constexpr const char* kTwoArguments[] = {"$pow", "$atan2", "$hypot"};

std::string Assigning(const std::string& call) {
  return "module m;\n  real r;\n  initial r = " + call + ";\nendmodule\n";
}

bool ReportsCount(const std::string& call, const std::string& message) {
  return ReportedError(Parse(Assigning(call)).diags, message, 3, "20.8.2");
}

TEST(RealMathArguments, AFunctionOfOneArgumentTakesNoOtherNumber) {
  for (const std::string kName : kOneArgument) {
    SCOPED_TRACE(kName);
    const std::string kMessage = kName + " takes exactly one argument";
    EXPECT_TRUE(ReportsCount(kName + "()", kMessage));
    EXPECT_TRUE(ReportsCount(kName + "(1.0, 2.0)", kMessage));
    EXPECT_TRUE(ParseOk(Assigning(kName + "(1.0)")));
  }
}

TEST(RealMathArguments, AFunctionOfTwoArgumentsTakesNoOtherNumber) {
  for (const std::string kName : kTwoArguments) {
    SCOPED_TRACE(kName);
    const std::string kMessage = kName + " takes exactly two arguments";
    EXPECT_TRUE(ReportsCount(kName + "(1.0)", kMessage));
    EXPECT_TRUE(ReportsCount(kName + "(1.0, 2.0, 3.0)", kMessage));
    EXPECT_TRUE(ReportsCount(kName + "(1.0, )", kMessage));
    EXPECT_TRUE(ParseOk(Assigning(kName + "(1.0, 2.0)")));
  }
}

}  // namespace
