#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_lowered_compilation_units.h"

using namespace delta;

namespace {

struct NearerPlace {
  std::string_view opening;
  std::string_view declaration_prefix;
  std::string_view body;
  std::string_view closing;
};

constexpr NearerPlace kNearerPlaces[] = {
    {.opening = "module m;\n  ",
     .declaration_prefix = "",
     .body = "  initial begin\n",
     .closing = "  end\nendmodule\n"},
    {.opening = "module m;\n  class C;\n    ",
     .declaration_prefix = "",
     .body = "    task f();\n",
     .closing = "    endtask\n  endclass\n  C o = new;\n  initial o.f();\n"
                "endmodule\n"},
    {.opening = "module m;\n  class C;\n    ",
     .declaration_prefix = "static ",
     .body = "    static task f();\n",
     .closing = "    endtask\n  endclass\n  initial C::f();\nendmodule\n"},
    {.opening = "module m;\n  task automatic f();\n    ",
     .declaration_prefix = "",
     .body = "",
     .closing = "  endtask\n  initial f();\nendmodule\n"},
};

struct UnitAndNearer {
  std::string_view unit;
  std::string_view nearer;
  std::string_view show;
};

void ExpectInEachPlace(const UnitAndNearer& names, std::string_view statement,
                       std::string_view expected) {
  for (const NearerPlace& place : kNearerPlaces) {
    std::string design(names.unit);
    design.append(place.opening)
        .append(place.declaration_prefix)
        .append(names.nearer)
        .append("\n")
        .append(place.body)
        .append(statement)
        .append("\n#1 $display(")
        .append(names.show)
        .append(");\n")
        .append(place.closing);
    SCOPED_TRACE(design);
    SimFixture f;
    EXPECT_EQ(RunCapture(design, f), expected);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

struct Written {
  std::string_view statement;
  std::string_view expected;
};

TEST(UnitPrefixPastANearerName, WritesTheUnitsVariable) {
  constexpr UnitAndNearer kNames = {.unit = "int x = 1;\n",
                                    .nearer = "int x = 7;",
                                    .show = "\"%0d %0d\", $unit::x, x"};
  for (const Written& write : {
           Written{.statement = "$unit::x = 5;", .expected = "5 7\n"},
           Written{.statement = "$unit::x <= 5;", .expected = "5 7\n"},
           Written{.statement = "$unit::x += 4;", .expected = "5 7\n"},
           Written{.statement = "$unit::x++;", .expected = "2 7\n"},
           Written{.statement = "--$unit::x;", .expected = "0 7\n"},
           Written{.statement = "$unit::x[3:1] = 3'd2;", .expected = "5 7\n"},
           Written{.statement = "$unit::x[2] = 1'b1;", .expected = "5 7\n"},
           Written{.statement = "$unit::x[2] <= 1'b1;", .expected = "5 7\n"},
           Written{.statement = "begin int y; {$unit::x, y} = "
                                "64'h5_0000_0006; end",
                   .expected = "5 7\n"},
           Written{.statement = "void'($cast($unit::x, 5));",
                   .expected = "5 7\n"},
       }) {
    ExpectInEachPlace(kNames, write.statement, write.expected);
  }
}

TEST(UnitPrefixPastANearerName, WritesTheUnitsArray) {
  constexpr UnitAndNearer kNames = {
      .unit = "int a[2] = '{1, 2};\n",
      .nearer = "int a[2] = '{7, 8};",
      .show = "\"%0d %0d %0d %0d\", $unit::a[0], $unit::a[1], a[0], a[1]"};
  for (const Written& write : {
           Written{.statement = "$unit::a[0] = 5;", .expected = "5 2 7 8\n"},
           Written{.statement = "$unit::a[1] <= 6;", .expected = "1 6 7 8\n"},
           Written{.statement = "$unit::a[1] += 4;", .expected = "1 6 7 8\n"},
           Written{.statement = "$unit::a = '{5, 6};", .expected = "5 6 7 8\n"},
           Written{.statement = "$unit::a <= '{5, 6};",
                   .expected = "5 6 7 8\n"},
           Written{.statement = "$unit::a[0:1] = '{5, 6};",
                   .expected = "5 6 7 8\n"},
       }) {
    ExpectInEachPlace(kNames, write.statement, write.expected);
  }
}

TEST(UnitPrefixPastANearerName, CopiesTheUnitsArray) {
  constexpr UnitAndNearer kNames = {
      .unit = "int a[2] = '{1, 2};\nparameter int P[2] = '{3, 4};\n",
      .nearer = "int a[2] = '{7, 8};",
      .show = "\"%0d %0d %0d %0d\", $unit::a[0], $unit::a[1], a[0], a[1]"};
  for (const Written& write : {
           Written{.statement = "begin int b[2]; b = $unit::a; $unit::a = "
                                "'{b[1], b[0]}; end",
                   .expected = "2 1 7 8\n"},
           Written{.statement = "begin int P[2]; P = $unit::P; $unit::a = P; "
                                "end",
                   .expected = "3 4 7 8\n"},
       }) {
    ExpectInEachPlace(kNames, write.statement, write.expected);
  }
}

TEST(UnitPrefixPastANearerName, WritesTheUnitsQueueAndAssociativeArray) {
  ExpectInEachPlace(
      {.unit = "int q[$];\n",
       .nearer = "int q[$] = '{7};",
       .show = "\"%0d %0d %0d\", $unit::q.size(), $unit::q[0], q.size()"},
      "$unit::q = '{5, 6};", "2 5 1\n");
  ExpectInEachPlace(
      {.unit = "int aa[string];\n",
       .nearer = "int aa[string];",
       .show = "\"%0d %0d %0d\", $unit::aa.num(), $unit::aa[\"k\"], aa.num()"},
      "$unit::aa[\"k\"] = 5;", "1 5 0\n");
}

TEST(UnitPrefixPastANearerName, WritesByTheUnitsDeclaredType) {
  ExpectInEachPlace(
      {.unit = "typedef struct {int p; int q;} unit_t;\n"
               "typedef struct {int q; int p;} near_t;\nunit_t s;\n",
       .nearer = "near_t s = '{q: 7, p: 8};",
       .show = "\"%0d %0d %0d\", $unit::s.p, $unit::s.q, s.p"},
      "$unit::s = '{p: 5, q: 6};", "5 6 8\n");
  ExpectInEachPlace({.unit = "string t = \"a\";\n",
                     .nearer = "int t = 7;",
                     .show = "\"%s %0d\", $unit::t, t"},
                    "$unit::t = \"abc\";", "abc 7\n");
  ExpectInEachPlace({.unit = "real r;\n",
                     .nearer = "int r = 7;",
                     .show = "\"%0.1f %0d\", $unit::r, r"},
                    "$unit::r = 2.5;", "2.5 7\n");
  ExpectInEachPlace({.unit = "class K; endclass\nK h;\n",
                     .nearer = "K h;",
                     .show = "\"%0d %0d\", $unit::h != null, h != null"},
                    "$unit::h = new;", "1 0\n");
}

TEST(UnitPrefixPastANearerName, ForcesTheUnitsVariable) {
  ExpectInEachPlace({.unit = "int x = 1;\n",
                     .nearer = "int x = 7;",
                     .show = "\"%0d %0d\", $unit::x, x"},
                    "force $unit::x = 5; $unit::x = 6;", "5 7\n");
}

TEST(UnitPrefixPastANearerName, AChangeOfTheUnitsVariableIsWaitedFor) {
  for (std::string_view waiting : {
           "initial begin @($unit::x); y = $unit::x; end",
           "initial begin wait ($unit::x == 5); y = $unit::x; end",
           "initial @* y = $unit::x;",
           "assign y = $unit::x;",
       }) {
    const std::string kDesign = std::string(
                                    "int x = 1;\n"
                                    "module m;\n"
                                    "  int x = 7, y;\n  ")
                                    .append(waiting)
                                    .append(
                                        "\n"
                                        "  initial begin\n"
                                        "    #1 x = 8;\n"
                                        "    #1 $display(\"%0d\", y);\n"
                                        "    $unit::x = 5;\n"
                                        "    #1 $display(\"%0d\", y);\n"
                                        "  end\n"
                                        "endmodule\n");
    SCOPED_TRACE(kDesign);
    SimFixture f;
    const bool kDrives = waiting.starts_with("assign");
    EXPECT_EQ(RunCapture(kDesign, f), kDrives ? "1\n5\n" : "0\n5\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(UnitPrefixPastANearerName, DrivesTheUnitsNet) {
  SimFixture f;
  EXPECT_EQ(RunCapture("wire w;\n"
                       "module m;\n"
                       "  wire w;\n"
                       "  assign $unit::w = 1'b1;\n"
                       "  initial #1 $display(\"%b %b\", $unit::w, w);\n"
                       "endmodule\n",
                       f),
            "1 z\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(UnitPrefixPastANearerName, EachUnitsOwnVariableIsReadAndWritten) {
  SimFixture f;
  ASSERT_NE(LowerUnits({"int x = 1;\n"
                        "module top;\n"
                        "  int x = 7, first, last, own;\n"
                        "  child c();\n"
                        "  initial begin\n"
                        "    first = $unit::x;\n"
                        "    $unit::x += 10;\n"
                        "    #1 last = $unit::x;\n"
                        "    own = x;\n"
                        "  end\n"
                        "endmodule\n",
                        "int x = 2;\n"
                        "module child;\n"
                        "  int x = 8, first, last, own;\n"
                        "  initial begin\n"
                        "    first = $unit::x;\n"
                        "    $unit::x += 20;\n"
                        "    #1 last = $unit::x;\n"
                        "    own = x;\n"
                        "  end\n"
                        "endmodule\n"},
                       f),
            nullptr);
  f.scheduler.Run();
  EXPECT_EQ(ValueOf(f, "first"), 1u);
  EXPECT_EQ(ValueOf(f, "last"), 11u);
  EXPECT_EQ(ValueOf(f, "own"), 7u);
  EXPECT_EQ(ValueOf(f, "c.first"), 2u);
  EXPECT_EQ(ValueOf(f, "c.last"), 22u);
  EXPECT_EQ(ValueOf(f, "c.own"), 8u);
}

TEST(UnitPrefixPastANearerName, EachUnitsOwnNetIsDriven) {
  SimFixture f;
  ASSERT_NE(LowerUnits({"wire [3:0] w;\n"
                        "module top;\n"
                        "  wire [3:0] w;\n"
                        "  logic [3:0] a, own;\n"
                        "  child c();\n"
                        "  assign $unit::w = 4'd1;\n"
                        "  assign w = 4'd3;\n"
                        "  initial #1 begin a = $unit::w; own = w; end\n"
                        "endmodule\n",
                        "wire [3:0] w;\n"
                        "module child;\n"
                        "  wire [3:0] w;\n"
                        "  logic [3:0] b, own;\n"
                        "  assign $unit::w = 4'd2;\n"
                        "  assign w = 4'd4;\n"
                        "  initial #1 begin b = $unit::w; own = w; end\n"
                        "endmodule\n"},
                       f),
            nullptr);
  f.scheduler.Run();
  EXPECT_EQ(ValueOf(f, "a"), 1u);
  EXPECT_EQ(ValueOf(f, "own"), 3u);
  EXPECT_EQ(ValueOf(f, "c.b"), 2u);
  EXPECT_EQ(ValueOf(f, "c.own"), 4u);
}

TEST(SeparateUnitsCovergroupSim, EachUnitsVariableHoldsItsOwnInstance) {
  SimFixture f;
  ASSERT_NE(LowerUnits({"int v = 1;\n"
                        "bit c;\n"
                        "covergroup cg @(posedge c);\n"
                        "  coverpoint v { bins b[] = {[0:1]}; }\n"
                        "endgroup\n"
                        "cg g = new;\n"
                        "module top;\n"
                        "  int sampled, untouched;\n"
                        "  child u();\n"
                        "  initial begin\n"
                        "    g.sample();\n"
                        "    sampled = int'(g.get_inst_coverage());\n"
                        "    v = 0; #2 untouched = "
                        "int'(g.get_inst_coverage());\n"
                        "  end\n"
                        "endmodule\n",
                        "int v = 3;\n"
                        "bit c;\n"
                        "covergroup cg @(posedge c);\n"
                        "  coverpoint v { bins b[] = {[0:3]}; }\n"
                        "endgroup\n"
                        "cg g = new;\n"
                        "module child;\n"
                        "  int sampled;\n"
                        "  initial begin\n"
                        "    #1 $unit::c = 1;\n"
                        "    #1 sampled = int'($unit::g.get_inst_coverage());\n"
                        "  end\n"
                        "endmodule\n"},
                       f),
            nullptr);
  f.scheduler.Run();
  EXPECT_EQ(ValueOf(f, "sampled"), 50u);
  EXPECT_EQ(ValueOf(f, "untouched"), 50u);
  EXPECT_EQ(ValueOf(f, "u.sampled"), 25u);
}

TEST(UnitTypedefBesideAModuleTypedef, TheModulesTypedefNamesItsOwnVariable) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; int v = 7; endclass\n"
                       "typedef C t;\n"
                       "module m;\n"
                       "  typedef int t;\n"
                       "  t x;\n"
                       "  C h;\n"
                       "  initial begin\n"
                       "    x = 5; h = new;\n"
                       "    $display(\"%0d %0d\", x, h.v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 7\n");
}

TEST(UnitTypedefBesideAModuleTypedef, AUnitVariableTakesTheUnitsTypedef) {
  SimFixture f;
  EXPECT_EQ(RunCapture("typedef logic [3:0] u;\n"
                       "typedef logic [5:0] t;\n"
                       "t x;\n"
                       "module mA; typedef u t; endmodule\n"
                       "module mB; typedef t u; endmodule\n"
                       "module top;\n"
                       "  mA a();\n"
                       "  mB b();\n"
                       "  initial $display(\"%0d\", $bits(x));\n"
                       "endmodule\n",
                       f),
            "6\n");
}

TEST(UnitPrefixPastANearerName, ReadsAndWritesAMemberBesideAnInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
two s = 2;
module low;
  logic b = 0;
endmodule
module t;
  low s();
  initial begin
    #1 $write("%b %b ", $unit::s.a, s.b);
    $unit::s.a = 0;
    $unit::s.b = 1;
    $display("%b", $unit::s);
  end
endmodule
)",
                       f),
            "1 0 01\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(UnitPrefixPastANearerName, ReadsAMemberBesideAGenerateBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct packed { logic a; logic b; } two;
two g = 2;
module t;
  if (1) begin : g
    logic b = 0;
  end
  initial #1 $display("%b %b", $unit::g.a, g.b);
endmodule
)",
                       f),
            "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
