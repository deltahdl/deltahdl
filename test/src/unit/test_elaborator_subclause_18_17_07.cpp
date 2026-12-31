#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct ArgumentReport {
  uint32_t line;
  std::string_view message;
  std::string_view subclause;
};

void ExpectOnly(const std::string& src,
                const std::vector<ArgumentReport>& reports) {
  ElabFixture f;
  ElaborateSrc(src, f);
  std::string wanted;
  for (const ArgumentReport& report : reports) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), report.message, report.line,
                              report.subclause))
        << report.line << ": " << report.message;
    wanted += std::to_string(report.line);
    wanted += ": ";
    wanted += report.message;
    wanted += '\n';
  }
  EXPECT_EQ(ErrorsOf(f.diag.Diagnostics()), wanted);
}

TEST(RandsequenceProductionArguments, AnArgumentLeftOutOrLeftEmptyIsReported) {
  ExpectOnly(
      "module t;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : gen\n"
      "             gen(1)\n"
      "             gen(1, )\n"
      "             gen( , \"x\")\n"
      "             gen(1, \"x\")\n"
      "             opt\n"
      "             opt(2)\n"
      "             opt( , \"y\")\n"
      "             opt(2, ) ;\n"
      "      gen (int a, string s) : { $display(\"%0d %s\", a, s); } ;\n"
      "      opt (int a = 7, string s = \"z\") : { $display(\"%0d %s\", a, s); "
      "} ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{4, "missing argument 'a' in call to 'gen'", "13.5.3"},
       {4, "missing argument 's' in call to 'gen'", "13.5.3"},
       {5, "missing argument 's' in call to 'gen'", "13.5.3"},
       {6, "missing argument 's' in call to 'gen'", "13.5.3"},
       {7, "missing argument 'a' in call to 'gen'", "13.5.3"}});
}

TEST(RandsequenceProductionArguments,
     AnArgumentLeftOutOfAnItemByNameIsReported) {
  ExpectOnly(
      "module t;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : gen(.a(1))\n"
      "             gen(.s(\"x\"))\n"
      "             gen(.s(\"x\"), .a(1))\n"
      "             gen(1, .s(\"x\"))\n"
      "             opt(.s(\"y\"))\n"
      "             mix(.b(3))\n"
      "             mix(.a(3)) ;\n"
      "      gen (int a, string s) : { $display(\"%0d %s\", a, s); } ;\n"
      "      opt (int a = 7, string s = \"z\") : { $display(\"%0d %s\", a, s); "
      "} ;\n"
      "      mix (int a, int b = 5) : { $display(\"%0d %0d\", a, b); } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{4, "missing argument 's' in call to 'gen'", "13.5.3"},
       {5, "missing argument 'a' in call to 'gen'", "13.5.3"},
       {9, "missing argument 'a' in call to 'mix'", "13.5.3"}});
}

TEST(RandsequenceProductionArguments,
     AnArgumentOfAnItemNamedAndLeftEmptyIsReported) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : gen(.a(), .s(\"x\"))\n"
      "             gen(1, .s())\n"
      "             gen(.s(\"x\"), .a(1))\n"
      "             opt(.s(), .a())\n"
      "             opt(.a(1), .s()) ;\n"
      "      gen (int a, string s) : { total += a; } ;\n"
      "      opt (int a = 7, string s = \"z\") : { total += a; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{5, "missing argument 'a' in call to 'gen'", "13.5.3"},
       {6, "missing argument 's' in call to 'gen'", "13.5.3"}});
}

TEST(RandsequenceProductionArguments, ANameThatIsNoFormalIsReported) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : gen(.a(1), .s(\"x\"), .b(2))\n"
      "             gen(1, \"x\", .b(2))\n"
      "             bare(.b(2)) ;\n"
      "      gen (int a, string s) : { total += a; } ;\n"
      "      bare : { total += 1; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{5, "no parameter 'b' in 'gen'", "13.5.4"},
       {6, "no parameter 'b' in 'gen'", "13.5.4"},
       {7, "no parameter 'b' in 'bare'", "13.5.4"}});
}

TEST(RandsequenceProductionArguments,
     AnUnknownNameBesideFormalsWithDefaultsIsReported) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : opt(.b(2))\n"
      "             opt(.a(2))\n"
      "             two(.a(1), .c(2))\n"
      "             two(.a(1), .b(2))\n"
      "             bare ;\n"
      "      opt (int a = 7) : { total += a; } ;\n"
      "      two (int a = 1, int b = 2) : { total += a + b; } ;\n"
      "      bare : { total += 1; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{5, "no parameter 'b' in 'opt'", "13.5.4"},
       {7, "no parameter 'c' in 'two'", "13.5.4"}});
}

TEST(RandsequenceProductionArguments, AnArgumentPastTheLastFormalIsReported) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : gen(1, \"x\", 3)\n"
      "             gen(1, \"x\")\n"
      "             gen(1, .s(\"x\"))\n"
      "             gen(1, \"x\", 3, 4) ;\n"
      "      gen (int a, string s) : { total += a; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{5, "too many arguments to 'gen': expected 2, got 3", "13.5"},
       {8, "too many arguments to 'gen': expected 2, got 4", "13.5"}});
}

TEST(RandsequenceProductionArguments,
     AnArgumentPastAFormalWithADefaultIsReported) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : opt(1, 2)\n"
      "             opt(1)\n"
      "             opt(.a(1))\n"
      "             opt ;\n"
      "      opt (int a = 7) : { total += a; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{5, "too many arguments to 'opt': expected 1, got 2", "13.5"}});
}

TEST(RandsequenceProductionArguments,
     AnArgumentToAProductionWithoutFormalsIsReported) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : bare(1)\n"
      "             bare()\n"
      "             bare ;\n"
      "      bare : { total += 1; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{5, "too many arguments to 'bare': expected 0, got 1", "13.5"}});
}

TEST(RandsequenceProductionArguments, AnItemIsCheckedWhereverItStands) {
  ExpectOnly(
      "module t;\n"
      "  bit c;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : branch pick again mixed last ;\n"
      "      branch : if (c)\n"
      "                 gen(1)\n"
      "               else\n"
      "                 gen(2) ;\n"
      "      pick : case (c)\n"
      "               0 : gen(3) ;\n"
      "               default : gen(4) ;\n"
      "             endcase ;\n"
      "      again : repeat (2)\n"
      "                gen(5) ;\n"
      "      mixed : rand join\n"
      "                gen(6)\n"
      "                gen(7, \"x\")\n"
      "                gen(8) ;\n"
      "      last : gen(9, \"x\")\n"
      "           | gen(10) ;\n"
      "      gen (int a, string s) : { $display(\"%0d %s\", a, s); } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{7, "missing argument 's' in call to 'gen'", "13.5.3"},
       {9, "missing argument 's' in call to 'gen'", "13.5.3"},
       {11, "missing argument 's' in call to 'gen'", "13.5.3"},
       {12, "missing argument 's' in call to 'gen'", "13.5.3"},
       {15, "missing argument 's' in call to 'gen'", "13.5.3"},
       {17, "missing argument 's' in call to 'gen'", "13.5.3"},
       {19, "missing argument 's' in call to 'gen'", "13.5.3"},
       {21, "missing argument 's' in call to 'gen'", "13.5.3"}});
}

TEST(RandsequenceProductionArguments, AnItemThatGivesEveryArgumentIsAccepted) {
  ExpectOnly(
      "module t;\n"
      "  bit c;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence (main)\n"
      "      main : branch pick again mixed last ;\n"
      "      branch : if (c) gen(1, \"x\") else gen(.s(\"x\"), .a(2)) ;\n"
      "      pick : case (c)\n"
      "               0 : gen(3, .s(\"x\")) ;\n"
      "               default : gen(4, \"x\") ;\n"
      "             endcase ;\n"
      "      again : repeat (2) opt(5) ;\n"
      "      mixed : rand join gen(6, \"x\") opt opt( , .s(\"y\")) ;\n"
      "      last : gen(9, \"x\") | opt(.s(\"w\")) ;\n"
      "      gen (int a, string s) : { total += a; } ;\n"
      "      opt (int a = 7, string s = \"z\") : { total += a; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {});
}

TEST(RandsequenceTopProductionArguments,
     ANamedOneWithAFormalWithoutADefaultIsReported) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence (gen)\n"
      "      other : { total += 1; } ;\n"
      "      gen (int a, int b = 5, string s) : { total += a + b; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{4, "missing argument 'a' in call to 'gen'", "13.5.3"},
       {4, "missing argument 's' in call to 'gen'", "13.5.3"}});
}

TEST(RandsequenceTopProductionArguments,
     TheFirstOneWithAFormalWithoutADefaultIsReported) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence ()\n"
      "      gen (int a, int b = 5, string s) : { total += a + b; } ;\n"
      "      other (int c) : { total += c; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{4, "missing argument 'a' in call to 'gen'", "13.5.3"},
       {4, "missing argument 's' in call to 'gen'", "13.5.3"}});
}

TEST(RandsequenceTopProductionArguments,
     OneWithADefaultForEveryFormalIsAccepted) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  initial begin\n"
      "    randsequence (gen)\n"
      "      other (int c) : { total += c; } ;\n"
      "      gen (int a = 7, string s = \"z\") : other(a) ;\n"
      "    endsequence\n"
      "    randsequence ()\n"
      "      gen (int a = 7, string s = \"z\") : other(a) ;\n"
      "      other (int c) : { total += c; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {});
}

TEST(RandsequenceProductionArguments, AnItemInAGenerateBlockIsChecked) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  if (1) begin : g\n"
      "    initial begin\n"
      "      randsequence (main)\n"
      "        main : gen(1)\n"
      "               gen\n"
      "               gen(.b(2), .a(3)) ;\n"
      "        gen (int a) : { total += a; } ;\n"
      "      endsequence\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      {{7, "missing argument 'a' in call to 'gen'", "13.5.3"},
       {8, "no parameter 'b' in 'gen'", "13.5.4"}});
}

TEST(RandsequenceTopProductionArguments, OneInAGenerateBlockIsChecked) {
  ExpectOnly(
      "module t;\n"
      "  int total;\n"
      "  if (1) begin : g\n"
      "    initial begin\n"
      "      randsequence (gen)\n"
      "        gen (int a) : { total += a; } ;\n"
      "      endsequence\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      {{5, "missing argument 'a' in call to 'gen'", "13.5.3"}});
}

TEST(RandsequenceProductionArguments, AnItemInAnActionBlockIsChecked) {
  ExpectOnly(
      "module t;\n"
      "  bit clk;\n"
      "  int total;\n"
      "  assert property (@(posedge clk) 1) begin\n"
      "    randsequence (main)\n"
      "      main : gen ;\n"
      "      gen (int a) : { total += a; } ;\n"
      "    endsequence\n"
      "  end\n"
      "  assert property (@(posedge clk) 0) else begin\n"
      "    randsequence (main)\n"
      "      main : put ;\n"
      "      put (int b) : { total += b; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{6, "missing argument 'a' in call to 'gen'", "13.5.3"},
       {12, "missing argument 'b' in call to 'put'", "13.5.3"}});
}

TEST(RandsequenceProductionArguments,
     AnItemInTheActionBlockOfAnAssertionWithoutAClockIsChecked) {
  constexpr std::string_view kNoClock =
      "concurrent assertion has no leading clocking event: none is written, no "
      "default clocking is in scope and the property is no instance of a "
      "sequence or property declared with a unique leading clocking event";
  ExpectOnly(
      "module t;\n"
      "  bit x;\n"
      "  int total;\n"
      "  assert property (x) begin\n"
      "    randsequence (main)\n"
      "      main : gen ;\n"
      "      gen (int a) : { total += a; } ;\n"
      "    endsequence\n"
      "  end\n"
      "  assert property (x) else begin\n"
      "    randsequence (main)\n"
      "      main : put ;\n"
      "      put (int b) : { total += b; } ;\n"
      "    endsequence\n"
      "  end\n"
      "endmodule\n",
      {{4, kNoClock, "16.16"},
       {10, kNoClock, "16.16"},
       {6, "missing argument 'a' in call to 'gen'", "13.5.3"},
       {12, "missing argument 'b' in call to 'put'", "13.5.3"}});
}

}  // namespace
