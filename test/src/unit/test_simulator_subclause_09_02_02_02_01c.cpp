#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_lowered_compilation_units.h"
#include "helpers_named_reads.h"

using namespace delta;

namespace {

TEST(AlwaysCombUnitPrefixSim, OnlyTheUnitsObjectWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const UnitRead& read : kUnitReads) {
      ExpectRunsAt(procedure, read.named, "0\n2\n", read.unit);
    }
  }
}

constexpr UnitRead kUnitPartReads[] = {
    {.unit = "logic [3:0] v = 0;\n",
     .named = {.declarations = "logic [3:0] v = 0;",
               .read = "$unit::v[1]",
               .unrelated = "$unit::v[0] = 1",
               .related = "$unit::v[1] = 1"}},
    {.unit = "parameter int P = 2;\nlogic [3:0] v = 0;\n",
     .named = {.declarations = "localparam int P = 0; logic [3:0] v = 0;",
               .read = "$unit::v[$unit::P]",
               .unrelated = "$unit::v[0] = 1",
               .related = "$unit::v[2] = 1"}},
    {.unit = "logic [3:0] v = 0;\n",
     .named = {.declarations = "logic [3:0] v = 0;",
               .read = "$unit::v[3:2]",
               .unrelated = "$unit::v[1:0] = 3",
               .related = "$unit::v[2] = 1"}},
    {.unit = "int a[2];\n",
     .named = {.declarations = "int a[2];",
               .read = "$unit::a[1]",
               .unrelated = "$unit::a[0] = 1",
               .related = "$unit::a[1] = 1"}},
    {.unit = "typedef struct packed { logic a; logic b; } st;\nst s = 0;\n",
     .named = {.declarations = "st s = 0;",
               .read = "$unit::s.a",
               .unrelated = "$unit::s.b = 1",
               .related = "$unit::s.a = 1"}},
    {.unit = "int q[$] = '{0, 0};\n",
     .named = {.declarations = "int q[$] = '{0, 0};",
               .read = "$unit::q[1]",
               .unrelated = "$unit::q[0] = 1",
               .related = "$unit::q[1] = 1"}}};

TEST(AlwaysCombUnitPrefixSim, OnlyThePartOfTheUnitsObjectItReadsWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const UnitRead& read : kUnitPartReads) {
      ExpectRunsAt(procedure, read.named, "0\n2\n", read.unit);
    }
  }
}

struct WrittenBeside {
  std::string_view declarations;
  std::string_view body;
  std::string_view change;
};

constexpr WrittenBeside kWrittenBeside[] = {
    {.declarations = "int x = 1;", .body = "$unit::x = x;", .change = "x = 2;"},
    {.declarations = "int x = 1;",
     .body = "x = $unit::x;",
     .change = "$unit::x = 2;"},
    {.declarations = "int y;",
     .body = "begin int x; x = 3; y = $unit::x + x; end",
     .change = "$unit::x = 2;"},
    {.declarations = "int y; function int f(int x);"
                     " return x + $unit::x; endfunction",
     .body = "y = f(1);",
     .change = "$unit::x = 2;"},
    {.declarations = "int y; function int f(); int x; x = 3;"
                     " return x + $unit::x; endfunction",
     .body = "y = f();",
     .change = "$unit::x = 2;"},
    {.declarations = "int y, x; function int f(); x = 3;"
                     " return $unit::x; endfunction",
     .body = "y = f();",
     .change = "$unit::x = 2;"},
};

TEST(AlwaysCombUnitPrefixSim, ANearerNameWrittenOrDeclaredThereDoesNotHideIt) {
  for (std::string_view procedure : {"always_comb", "always_latch"}) {
    for (const WrittenBeside& beside : kWrittenBeside) {
      const std::string kSource = std::string("int x;\nmodule t;\n  ")
                                      .append(beside.declarations)
                                      .append("\n  ")
                                      .append(procedure)
                                      .append(" begin\n    ")
                                      .append(beside.body)
                                      .append(
                                          "\n    $display(\"%0t\", $time);\n"
                                          "  end\n  initial #1 ")
                                      .append(beside.change)
                                      .append("\nendmodule\n");
      SCOPED_TRACE(kSource);
      SimFixture f;
      EXPECT_EQ(RunCapture(kSource, f), "0\n1\n");
      EXPECT_FALSE(f.diag.HasErrors());
    }
  }
}

TEST(AlwaysCombUnitPrefixSim, AChangeOfTheUnitsNetWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("wire w;\n"
                       "module t;\n"
                       "  wire w;\n"
                       "  logic near = 0, far = 0, y;\n"
                       "  assign w = near;\n"
                       "  assign $unit::w = far;\n"
                       "  always_comb begin\n"
                       "    y = $unit::w;\n"
                       "    if ($time > 0) $display(\"%b at %0t\", y, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 near = 1;\n"
                       "    #1 far = 1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 at 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombUnitPrefixSim, EachUnitsOwnVariableWakesItsReaders) {
  SimFixture f;
  ASSERT_NE(LowerUnits({"int x = 1;\n"
                        "logic [3:0] v = 0;\n"
                        "module top;\n"
                        "  int x = 7, y;\n"
                        "  logic [3:0] v = 0;\n"
                        "  logic bit_of_v;\n"
                        "  child c();\n"
                        "  always_comb y = $unit::x;\n"
                        "  always_comb bit_of_v = $unit::v[1];\n"
                        "  initial #1 begin\n"
                        "    $unit::x = 5;\n"
                        "    $unit::v[1] = 1;\n"
                        "  end\n"
                        "endmodule\n",
                        "int x = 2;\n"
                        "logic [3:0] v = 0;\n"
                        "module child;\n"
                        "  int x = 8, y;\n"
                        "  logic [3:0] v = 0;\n"
                        "  logic bit_of_v;\n"
                        "  always_comb y = $unit::x;\n"
                        "  always_comb bit_of_v = $unit::v[2];\n"
                        "  initial #2 begin\n"
                        "    $unit::x = 6;\n"
                        "    $unit::v[2] = 1;\n"
                        "  end\n"
                        "endmodule\n"},
                       f),
            nullptr);
  f.scheduler.Run();
  EXPECT_EQ(ValueOf(f, "y"), 5u);
  EXPECT_EQ(ValueOf(f, "bit_of_v"), 1u);
  EXPECT_EQ(ValueOf(f, "c.y"), 6u);
  EXPECT_EQ(ValueOf(f, "c.bit_of_v"), 1u);
}

TEST(AlwaysCombCallOutputs, AnElementAMemberAndADefaultAreWritten) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int x = 1, y;\n"
                       "  int v [2];\n"
                       "  struct { int a; } s;\n"
                       "  function automatic void twice(input int i,\n"
                       "                                output int o = y);\n"
                       "    o = 2 * i;\n"
                       "  endfunction\n"
                       "  always_comb begin\n"
                       "    twice(x, v[1]);\n"
                       "    twice(x, s.a);\n"
                       "    twice(x, );\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 $display(\"%0d %0d %0d\", v[1], s.a, y);\n"
                       "    x = 5;\n"
                       "    #1 $display(\"%0d %0d %0d\", v[1], s.a, y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 2 2\n10 10 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
