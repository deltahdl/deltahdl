#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct ConstantPlace {
  std::string_view before;
  std::string_view opening;
  std::string_view closing;
};

std::string ReadsOf(std::string_view name) {
  return std::format(
      "  localparam int X = {0}[1];\n"
      "  initial begin\n"
      "    automatic int n = 0;\n"
      "    foreach ({0}[i]) n += {0}[i];\n"
      "    $display(\"%0d %0d %0d %0d %0d\", {0}[0], {0}[1], $size({0}), X,\n"
      "             n);\n"
      "  end\n",
      name);
}

constexpr std::string_view kReads = "3 4 2 4 7\n";

void ExpectReads(std::string_view name, const ConstantPlace& place) {
  const std::string kSrc =
      std::format("{}{}\n{}{}\n", place.before, place.opening, ReadsOf(name),
                  place.closing);
  SCOPED_TRACE(kSrc);
  SimFixture f;
  EXPECT_EQ(RunCapture(kSrc, f), kReads);
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnArrayTypedefSim, AModulesConstantTakesItsTypedefsDimensions) {
  const ConstantPlace kPlaces[] = {
      {"typedef int ft [2];\n", "module t #(parameter ft A = '{3, 4}) ();",
       "endmodule"},
      {"typedef int ft [2];\n", "module t #(localparam ft A = '{3, 4}) ();",
       "endmodule"},
      {"typedef int ft [2];\n", "module t;\n  localparam ft A = '{3, 4};",
       "endmodule"},
      {"typedef int ft [2];\n", "module t;\n  parameter ft A = '{3, 4};",
       "endmodule"},
      {"", "module t;\n  typedef int ft [2];\n  localparam ft A = '{3, 4};",
       "endmodule"},
      {"", "module t;\n  typedef int ft [2];\n  parameter ft A = '{3, 4};",
       "endmodule"},
      {"",
       "module t;\n  if (1) begin : g\n  typedef int ft [2];\n"
       "  localparam ft A = '{3, 4};",
       "  end\nendmodule"},
      {"",
       "module t;\n  typedef int ft [2];\n"
       "  for (genvar k = 0; k < 1; k++) begin : g\n"
       "  localparam ft A = '{3, 4};",
       "  end\nendmodule"},
  };
  for (const ConstantPlace& place : kPlaces) ExpectReads("A", place);
}

TEST(ConstantOfAnArrayTypedefSim, ANameThatStandsForTheTypedefGivesThemToo) {
  const ConstantPlace kPlaces[] = {
      {"typedef int it [2];\ntypedef it ft;\n",
       "module t #(parameter ft A = '{3, 4}) ();", "endmodule"},
      {"",
       "module t;\n  typedef int it [2];\n  typedef it ft;\n"
       "  localparam ft A = '{3, 4};",
       "endmodule"},
      {"",
       "module t;\n  typedef int ft [2];\n"
       "  localparam type(ft) A = '{3, 4};",
       "endmodule"},
      {"typedef int it [2];\n",
       "module t #(parameter type T = it, parameter T A = '{3, 4}) ();",
       "endmodule"},
      {"package pk;\n  typedef int ft [2];\nendpackage\n",
       "module t;\n  localparam pk::ft A = '{3, 4};", "endmodule"},
      {"package pk;\n  typedef int ft [2];\nendpackage\n",
       "module t;\n  import pk::ft;\n  localparam ft A = '{3, 4};",
       "endmodule"},
      {"package pk;\n  typedef int ft [2];\nendpackage\n",
       "module t\n  import pk::*;\n  #(parameter ft A = '{3, 4}) ();",
       "endmodule"},
  };
  for (const ConstantPlace& place : kPlaces) ExpectReads("A", place);
}

TEST(ConstantOfAnArrayTypedefSim, APackagesAndAUnitsConstantTakeThem) {
  const std::string_view kOwn =
      "  typedef int ft [2];\n  parameter ft A = '{3, 4};\n";
  const std::string_view kRenamed =
      "  typedef int it [2];\n  typedef it ft;\n"
      "  localparam ft A = '{3, 4};\n";
  for (std::string_view declared : {kOwn, kRenamed}) {
    const std::string kPackage =
        std::format("package pk;\n{}endpackage\n", declared);
    ExpectReads("A", {declared, "module t;", "endmodule"});
    ExpectReads("$unit::A", {declared, "module t;", "endmodule"});
    ExpectReads("pk::A", {kPackage, "module t;", "endmodule"});
    ExpectReads("A", {kPackage, "module t;\n  import pk::A;", "endmodule"});
    ExpectReads("A", {kPackage, "module t;\n  import pk::*;", "endmodule"});
  }
}

TEST(ConstantOfAnArrayTypedefSim, APackagesRenamedTypedefSizesItsVariable) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  typedef int it [2];\n"
                       "  typedef it ft;\n"
                       "  ft v = '{3, 4};\n"
                       "endpackage\n"
                       "module t;\n"
                       "  initial $display(\"%0d %0d\", pk::v[1],\n"
                       "                   $size(pk::v));\n"
                       "endmodule\n",
                       f),
            "4 2\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnArrayTypedefSim, TheWrittenDimensionsComeFirst) {
  const std::string_view kValue = "'{'{1, 2}, '{3, 4}, '{5, 6}}";
  const std::string_view kShown =
      "  initial $display(\"%0d %0d %0d %0d\", B[2][0], $size(B),\n"
      "                   $size(B, 2), $bits(B));\n"
      "endmodule\n";
  const std::string kSources[] = {
      std::format("module t;\n  typedef int ft [2];\n"
                  "  localparam ft B [3] = {};\n{}",
                  kValue, kShown),
      std::format("typedef int ft [2];\n"
                  "module t #(parameter ft B [3] = {}) ();\n{}",
                  kValue, kShown),
  };
  for (const std::string& src : kSources) {
    SCOPED_TRACE(src);
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "5 3 2 192\n");
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(ConstantOfAnArrayTypedefSim, AQueueADynamicAndAnAssociativeOneAreHeld) {
  const std::string_view kTypes =
      "  typedef int qt [$];\n"
      "  typedef int dt [];\n"
      "  typedef int at [string];\n";
  const std::string_view kShown =
      "  initial $display(\"%0d %0d %0d %0d %0d %0d\", Q.size(), Q[2],\n"
      "                   D.size(), D[1], M.num(), M[\"b\"]);\n"
      "endmodule\n";
  const std::string kSources[] = {
      std::format("module t;\n{}  localparam qt Q = '{{5, 6, 7}};\n"
                  "  localparam dt D = '{{8, 9}};\n"
                  "  localparam at M = '{{\"a\": 1, \"b\": 2}};\n{}",
                  kTypes, kShown),
      std::format("{}module t #(parameter qt Q = '{{5, 6, 7}},\n"
                  "            parameter dt D = '{{8, 9}},\n"
                  "            parameter at M = '{{\"a\": 1, \"b\": 2}}) ();\n"
                  "{}",
                  kTypes, kShown),
  };
  for (const std::string& src : kSources) {
    SCOPED_TRACE(src);
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "3 7 2 9 2 2\n");
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(ConstantOfAnArrayTypedefSim, AnOverrideReplacesEveryElement) {
  const std::string_view kChildren[] = {
      "module c #(parameter ft A = '{3, 4}) ();\n",
      "module c;\n  parameter ft A = '{3, 4};\n",
  };
  const std::string_view kInstances[] = {
      "  c #(.A('{7, 8})) u ();\n",
      "  localparam ft B = '{7, 8};\n  c #(.A(B)) u ();\n",
      "  c u ();\n  defparam u.A = '{7, 8};\n",
  };
  for (std::string_view child : kChildren) {
    for (std::string_view instance : kInstances) {
      const std::string kSrc = std::format(
          "typedef int ft [2];\n{}"
          "  initial $display(\"%0d %0d %0d\", A[0], A[1], $size(A));\n"
          "endmodule\n"
          "module t;\n{}endmodule\n",
          child, instance);
      SCOPED_TRACE(kSrc);
      SimFixture f;
      EXPECT_EQ(RunCapture(kSrc, f), "7 8 2\n");
      EXPECT_FALSE(f.has_errors);
    }
  }
}

TEST(ConstantOfAnArrayTypedefSim, ABodyConstantSizesAPortOfItsModule) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef int ft [2];\n"
                       "module t (o);\n"
                       "  localparam ft A = '{3, 4};\n"
                       "  output bit [A[1]-1:0] o;\n"
                       "  initial $display(\"%0d\", $bits(o));\n"
                       "endmodule\n",
                       f),
            "4\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(TypeNameScopeSim, AStreamedOperandHasTheTypeItsOwnModuleDeclares) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module b;\n"
                       "  typedef int t;\n"
                       "  t x, y;\n"
                       "  int r;\n"
                       "  initial begin\n"
                       "    x = 32'h11223344;\n"
                       "    r = {<< 8 {x}};\n"
                       "    {>> {y}} = 32'h55667788;\n"
                       "    $display(\"%h %h\", r, y);\n"
                       "  end\n"
                       "endmodule\n"
                       "module a;\n"
                       "  typedef int t [2];\n"
                       "  t p;\n"
                       "  bit [63:0] r;\n"
                       "  b i ();\n"
                       "  initial begin\n"
                       "    p = '{1, 2};\n"
                       "    #1 r = {>> {p}};\n"
                       "    $display(\"%h\", r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "44332211 55667788\n0000000100000002\n");
  EXPECT_FALSE(f.has_errors);
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
