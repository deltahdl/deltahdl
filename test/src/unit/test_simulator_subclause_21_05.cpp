#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_memload.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kMemories =
    "class C;\n"
    "  logic [7:0] m [0:1][0:1];\n"
    "  function new();\n"
    "    m[0][0] = 8'h1;\n"
    "    m[0][1] = 8'h2;\n"
    "    m[1][0] = 8'h3;\n"
    "    m[1][1] = 8'h4;\n"
    "  endfunction\n"
    "endclass\n"
    "module t;\n"
    "  typedef struct {\n"
    "    logic [7:0] a [0:1];\n"
    "    logic [3:0] b [0:1][0:1];\n"
    "  } s_t;\n"
    "  logic [7:0] mem [0:3];\n"
    "  logic [7:0] two [0:2][0:1];\n"
    "  logic [7:0] neg [-1:0];\n"
    "  s_t s;\n"
    "  int q [$];\n"
    "  logic [7:0] by_int [int];\n"
    "  logic [7:0] copy [int];\n"
    "  logic [7:0] by_wide [bit [79:0]];\n"
    "  logic [7:0] by_text [string];\n"
    "  logic [7:0] by_class [C];\n"
    "  logic [7:0] plain;\n"
    "  C c;\n"
    "  initial begin\n"
    "    c = new;\n"
    "    mem[0] = 8'h1a; mem[1] = 8'h2b; mem[2] = 8'h3c; mem[3] = 8'hx5;\n"
    "    two[0][0] = 8'h10; two[0][1] = 8'h11;\n"
    "    two[1][0] = 8'h20; two[1][1] = 8'h21;\n"
    "    two[2][0] = 8'h30; two[2][1] = 8'h31;\n"
    "    neg[-1] = 8'h5; neg[0] = 8'h6;\n"
    "    s.a[0] = 8'h7; s.a[1] = 8'h8;\n"
    "    s.b[0][0] = 4'h1; s.b[0][1] = 4'h2;\n"
    "    s.b[1][0] = 4'h3; s.b[1][1] = 4'h4;\n"
    "    q.push_back(9);\n"
    "    q.push_back(-1);\n"
    "    by_int[4] = 8'h44; by_int[-1] = 8'hff;\n"
    "    by_int[1] = 8'h11; by_int[2] = 8'h22;\n"
    "    by_wide[80'h10000000000000001] = 8'h77;\n"
    "  end\n"
    "endmodule\n";

struct Dumped {
  const char* call;
  const char* text;
};

void ExpectDumps(const std::vector<Dumped>& dumps) {
  SimFixture f;
  RunCapture(kMemories, f);
  for (const Dumped& dump : dumps)
    EXPECT_EQ(DumpedText(f, dump.call), dump.text) << dump.call;
  EXPECT_FALSE(f.diag.HasErrors());
}

struct Refused {
  const char* call;
  const char* message;
  const char* subclause;
};

void ExpectRefused(const std::vector<Refused>& calls) {
  for (const Refused& refused : calls) {
    SimFixture f;
    RunCapture(kMemories, f);
    EXPECT_EQ(DumpedText(f, refused.call), "") << refused.call;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), refused.message, 1,
                              refused.subclause))
        << refused.call;
  }
}

TEST(WritememWords, EachTaskWritesItsRadixFromTheLowestAddress) {
  ExpectDumps({
      {"$writememh(\"f\", mem)", "1a\n2b\n3c\nx5\n"},
      {"$writememb(\"f\", mem)", "00011010\n00101011\n00111100\nxxxx0101\n"},
      {"$writememh(\"f\", neg)", "05\n06\n"},
      {"$writememh(\"f\", q)", "00000009\nffffffff\n"},
  });
}

TEST(WritememWords, TheAddressesBoundAndOrderTheWords) {
  ExpectDumps({
      {"$writememh(\"f\", mem, 2)", "3c\nx5\n"},
      {"$writememh(\"f\", mem, 1, 2)", "2b\n3c\n"},
      {"$writememh(\"f\", mem, 2, 1)", "3c\n2b\n"},
      {"$writememh(\"f\", neg, 0, -1)", "06\n05\n"},
      {"$writememh(\"f\", two, 2, 1)", "30\n31\n20\n21\n"},
  });
}

TEST(WritememWords, APartOfAMemoryIsWrittenRowByRow) {
  ExpectDumps({
      {"$writememh(\"f\", two)", "10\n11\n20\n21\n30\n31\n"},
      {"$writememh(\"f\", two[1])", "20\n21\n"},
      {"$writememh(\"f\", two[1:2])", "20\n21\n30\n31\n"},
      {"$writememh(\"f\", two[1 +: 2])", "20\n21\n30\n31\n"},
      {"$writememh(\"f\", two[1][0:1])", "20\n21\n"},
      {"$writememh(\"f\", mem[1:2])", "2b\n3c\n"},
      {"$writememh(\"f\", mem[1:2], 2)", "3c\n"},
  });
}

TEST(WritememWords, APropertyAndAStructureMemberAreWritten) {
  ExpectDumps({
      {"$writememh(\"f\", c.m)", "01\n02\n03\n04\n"},
      {"$writememh(\"f\", c.m[1])", "03\n04\n"},
      {"$writememh(\"f\", s.a)", "07\n08\n"},
      {"$writememh(\"f\", s.b)", "1\n2\n3\n4\n"},
  });
}

TEST(WritememKeys, TheAddressesBoundAndOrderTheKeys) {
  ExpectDumps({
      {"$writememh(\"f\", by_int)", "@ffffffff\nff\n@1\n11\n@2\n22\n@4\n44\n"},
      {"$writememh(\"f\", by_int, 1, 2)", "@1\n11\n@2\n22\n"},
      {"$writememh(\"f\", by_int, 2, 1)", "@2\n22\n@1\n11\n"},
      {"$writememh(\"f\", by_int, 2)", "@2\n22\n@4\n44\n"},
      {"$writememb(\"f\", by_int, -1, 0)", "@ffffffff\n11111111\n"},
      {"$writememh(\"f\", by_wide)", "@10000000000000001\n77\n"},
  });
}

TEST(WritememKeys, ADumpWithANegativeKeyLoadsBack) {
  SimFixture f;
  RunCapture(kMemories, f);
  const std::string kDump = DumpedText(f, "$writememh(\"f\", by_int)");
  EXPECT_TRUE(LoadText(f, "$readmemh(\"f\", copy)", kDump));
  EXPECT_EQ(DumpedText(f, "$writememh(\"f\", copy)"), kDump);
  EXPECT_EQ(HexValuesOf(f, {"copy[-1]", "copy.num()"}), "ff 00000004");
}

TEST(WritememNames, ANameThatSelectsNoMemoryIsReported) {
  ExpectRefused({
      {"$writememh(\"f\", plain)",
       "$writememh: memory_name is not an unpacked array", "21.5"},
      {"$writememb(\"f\", mem[1])",
       "$writememb: memory_name resolves to a single element, not an array",
       "21.5"},
      {"$writememh(\"f\", two[0:1][0])",
       "$writememh: a higher-order dimension must be indexed, not sliced",
       "21.5"},
      {"$writememh(\"f\", by_text)",
       "$writememh: associative array index must be of an integral type",
       "21.5.3"},
      {"$writememb(\"f\", by_class)",
       "$writememb: associative array index must be of an integral type",
       "21.5.3"},
      {"$writememh(\"f\", mem[1:2], 0, 2)",
       "$writememh: start/finish address outside the slice bounds", "21.4"},
  });
}

TEST(WritememNames, APlainVariableIsRefusedBeforeTheFileIsOpened) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] r = 8'h5a;\n"
                       "  initial begin\n"
                       "    $writememh(\"f\", r);\n"
                       "    $display(\"alive\");\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "alive\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "$writememh: memory_name is not an unpacked array",
                            4, "21.5"));
}

}  // namespace
