#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_parser.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(FormatSpecifications, UndefinedSpecifierInADisplayLiteralIsAnError) {
  auto r = Parse(
      "module t;\n"
      "  initial $display(\"%q\", 5);\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "undefined format specifier '%q' in a string literal argument",
      2, "21.2.1.1"));
}

TEST(FormatSpecifications, UndefinedSpecifierIsAnErrorInEveryFormatTask) {
  for (const char* call :
       {"$display(\"a %0d\", 1, \" %Q\", 2)", "$write(\"%y\", 1)",
        "$strobeh(\"%j\", 1)", "$monitor(\"%k\", v)", "$fdisplay(1, \"%n\", 1)",
        "$swrite(s, \"%r\", 1)", "$sformat(s, \"%w\", 1)",
        "s = $sformatf(\"%a\", 1)", "$error(\"%i\", 1)",
        "$fatal(1, \"%-3y\", 1)"}) {
    auto r = Parse(std::string("module t;\n"
                               "  string s; int v;\n"
                               "  initial ") +
                   call +
                   ";\n"
                   "endmodule\n");
    EXPECT_TRUE(
        ReportedError(r.diags, "undefined format specifier", 3, "21.2.1.1"))
        << call;
  }
}

TEST(FormatSpecifications, FlaggedIntegerSpecifierIsAnError) {
  auto r = Parse(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  initial $display(\"%-3d\", v);\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "undefined format specifier '%-3d' in a string "
                            "literal argument of $display",
                            3, "21.2.1.1"));
}

TEST(FormatSpecifications, DefinedSpecifiersAreAccepted) {
  auto r = Parse(
      "module t;\n"
      "  string s; real x; int v;\n"
      "  initial begin\n"
      "    $display(\"%h %x %d %o %b %c %l %v %m %p %s %t %u %z %e %f %g\",\n"
      "             v, v, v, v, v, v, v, v, s, v, v, v, x, x, x);\n"
      "    $display(\"%H %X %D %O %B %C %L %M %S %T %E %F %G\",\n"
      "             v, v, v, v, v, v, s, v, x, x, x);\n"
      "    $display(\"%0d %5d %10.3f %.2e %% 100%%\", v, v, x, x);\n"
      "    $display(\"%-10.3f|%+e|%#g|% f|%05.1f\", x, x, x, x, x);\n"
      "    $sformat(s, \"%d\", \"%q\");\n"
      "  end\n"
      "endmodule\n");
  EXPECT_FALSE(r.has_errors);
}

TEST(FormatSpecifications, ASpecifierIsReadFromTheCharactersOfTheLiteral) {
  EXPECT_FALSE(Parse("module t;\n"
                     "  initial $display(\"%\\144 \\\\%0d \\x25h\", 1, 2, 3);\n"
                     "endmodule\n")
                   .has_errors);
  auto r = Parse(
      "module t;\n"
      "  initial $display(\"\\045q\", 5);\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "undefined format specifier '%q' in a string "
                            "literal argument of $display",
                            2, "21.2.1.1"));
}

TEST(FormatSpecifications, ALiteralEndingInsideASpecificationIsAnError) {
  struct Call {
    std::string before;
    std::string after;
    std::string task;
  };
  for (const Call& call :
       {Call{.before = "$display(\"100", .after = "\", v)", .task = "$display"},
        Call{.before = "$fdisplay(1, \"100",
             .after = "\", v)",
             .task = "$fdisplay"},
        Call{.before = "$sformat(s, \"100",
             .after = "\", v)",
             .task = "$sformat"},
        Call{.before = "s = $sformatf(\"100",
             .after = "\", v)",
             .task = "$sformatf"},
        Call{.before = "$error(\"100", .after = "\", v)", .task = "$error"}}) {
    for (const std::string& specifier : std::vector<std::string>{
             "%", "%5", "%0", "%5.", "%5.2", "%-", "%#8.3"}) {
      auto r = Parse(
          "module t;\n"
          "  string s; int v;\n"
          "  initial " +
          call.before + specifier + call.after +
          ";\n"
          "endmodule\n");
      EXPECT_TRUE(ReportedError(r.diags,
                                "undefined format specifier '" + specifier +
                                    "' in a string literal argument of " +
                                    call.task,
                                3, "21.2.1.1"))
          << call.task << ' ' << specifier;
    }
  }
}

TEST(FormatSpecifications, OnlyAnUnpairedPercentSignIsLeftWithoutALetter) {
  auto r = Parse(
      "module t;\n"
      "  initial begin\n"
      "    $display(\"100%%\");\n"
      "    $display(\"%%%%\");\n"
      "    $display(\"%%%\");\n"
      "    $display(\"%5%\");\n"
      "  end\n"
      "endmodule\n");
  ExpectNoErrorOn(r.diags, {3, 4});
  EXPECT_TRUE(ReportedError(
      r.diags, "undefined format specifier '%' in a string literal argument", 5,
      "21.2.1.1"));
  EXPECT_TRUE(ReportedError(
      r.diags, "undefined format specifier '%5%' in a string literal argument",
      6, "21.2.1.1"));
}

TEST(FormatSpecifications, OnlyARealSpecifierTakesAPrecisionOrAFlag) {
  for (const std::string& specifier :
       std::vector<std::string>{"%5.2d", "%.3h", "%.2s", "%5.t", "%+d", "% d",
                                "%#h", "%0-8d", "%-m"}) {
    auto r = Parse(
        "module t;\n"
        "  int v;\n"
        "  initial $display(\"" +
        specifier +
        "\", v);\n"
        "endmodule\n");
    EXPECT_TRUE(ReportedError(r.diags,
                              "undefined format specifier '" + specifier +
                                  "' in a string literal argument of $display",
                              3, "21.2.1.1"))
        << specifier;
  }
  EXPECT_TRUE(ParseOk(
      "module t;\n"
      "  int v; real x;\n"
      "  initial begin\n"
      "    $display(\"%5d %012h %05b %12s %20t\", v, v, v, v, v);\n"
      "    $display(\"%5.2e %.3f %5.g %+G % F %#E\", x, x, x, x, x, x);\n"
      "  end\n"
      "endmodule\n"));
}

TEST(FormatSpecifications, FlagsOfARealSpecifierStandInAnyOrder) {
  EXPECT_TRUE(
      ParseOk("module t;\n"
              "  real x;\n"
              "  initial begin\n"
              "    $display(\"%0+8.2f %0 8.2f %0-8.2f\", x, x, x);\n"
              "    $display(\"%+08.2f % 08.2f %-08.2f %#0+ -9.1G\", x, x, x, "
              "x);\n"
              "  end\n"
              "endmodule\n"));
}

}  // namespace
