#include <gtest/gtest.h>

#include <cstdint>
#include <limits>
#include <string>
#include <vector>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_memload.h"
#include "helpers_reported_error.h"
#include "simulator/assoc_index.h"

using namespace delta;

namespace {

constexpr const char* kMemories =
    "class C;\n"
    "  logic [7:0] m [0:1][0:1];\n"
    "  logic [7:0] n [-1:0];\n"
    "  function new();\n"
    "    m[0][0] = 8'h99;\n"
    "    m[0][1] = 8'h99;\n"
    "  endfunction\n"
    "endclass\n"
    "module t;\n"
    "  typedef struct {\n"
    "    logic [7:0] a [0:1];\n"
    "    logic [3:0] b [0:1][0:1];\n"
    "  } s_t;\n"
    "  typedef enum int {MINUS = -1, NONE = 0, FIVE = 5} e_t;\n"
    "  typedef enum logic [1:0] {KNOWN = 2'b00, HALF = 2'b1x} q_t;\n"
    "  typedef enum bit [1:0] {OFF, ON} g_t;\n"
    "  logic [7:0] mem [0:3];\n"
    "  logic [7:0] two [0:2][0:1];\n"
    "  logic [7:0] cube [0:1][0:2][0:2];\n"
    "  logic [7:0] neg [-2:1];\n"
    "  logic [7:0] turned [1:-2];\n"
    "  logic [99:0] wide [0:0];\n"
    "  int ints [0:2];\n"
    "  e_t en [0:2];\n"
    "  q_t half [0:1];\n"
    "  g_t [1:0] pair [0:1];\n"
    "  s_t s;\n"
    "  bit [7:0] q [$];\n"
    "  logic [7:0] d [];\n"
    "  logic [7:0] by_int [int];\n"
    "  logic [7:0] by_byte [byte];\n"
    "  logic [7:0] by_two [bit [1:0]];\n"
    "  logic [7:0] by_wide [bit [79:0]];\n"
    "  logic [7:0] by_any [*];\n"
    "  logic [7:0] by_text [string];\n"
    "  logic [7:0] by_class [C];\n"
    "  logic [7:0] plain;\n"
    "  logic [1:0] unknown;\n"
    "  C c;\n"
    "  initial begin\n"
    "    c = new;\n"
    "    q = '{8'd9, 8'd9, 8'd9};\n"
    "    d = new[2];\n"
    "  end\n"
    "endmodule\n";

struct Loaded {
  const char* call;
  const char* text;
  std::vector<std::string> shown;
  const char* values;
};

void ExpectLoads(const std::vector<Loaded>& loads) {
  for (const Loaded& load : loads) {
    SimFixture f;
    RunCapture(kMemories, f);
    EXPECT_TRUE(LoadText(f, load.call, load.text)) << load.call;
    EXPECT_EQ(HexValuesOf(f, load.shown), load.values)
        << load.call << " of " << load.text;
    EXPECT_FALSE(f.diag.HasErrors()) << load.call << " of " << load.text;
  }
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
    EXPECT_FALSE(LoadText(f, refused.call, "1 2 3 4")) << refused.call;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), refused.message, 1,
                              refused.subclause))
        << refused.call;
  }
}

struct Stopped {
  const char* call;
  const char* text;
  const char* message;
};

void ExpectStops(const std::vector<Stopped>& loads,
                 const std::vector<std::string>& shown, const char* values,
                 const char* subclause) {
  for (const Stopped& load : loads) {
    SimFixture f;
    RunCapture(kMemories, f);
    EXPECT_TRUE(LoadText(f, load.call, load.text)) << load.call;
    EXPECT_EQ(HexValuesOf(f, shown), values)
        << load.call << " of " << load.text;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), load.message, 1, subclause))
        << load.call << " of " << load.text;
  }
}

std::vector<std::string> FourWords() {
  return {"mem[0]", "mem[1]", "mem[2]", "mem[3]"};
}

std::vector<std::string> Rows() {
  return {"two[0][0]", "two[0][1]", "two[1][0]",
          "two[1][1]", "two[2][0]", "two[2][1]"};
}

std::vector<std::string> SignedWords() {
  return {"neg[-2]", "neg[-1]", "neg[0]", "neg[1]"};
}

std::vector<std::string> PropertyWords() {
  return {"c.m[0][0]", "c.m[0][1]", "c.m[1][0]", "c.m[1][1]"};
}

std::vector<std::string> MemberWords() {
  return {"s.b[0][0]", "s.b[0][1]", "s.b[1][0]", "s.b[1][1]"};
}

TEST(ReadmemMemorySlices, ASliceOfAHigherDimensionLoadsWholeRows) {
  ExpectLoads({
      {"$readmemh(\"f\", cube[0][1:2])",
       "1 2 3 4 5 6",
       {"cube[0][1][0]", "cube[0][1][2]", "cube[0][2][0]", "cube[0][2][2]",
        "cube[0][0][0]", "cube[1][1][0]"},
       "01 03 04 06 xx xx"},
      {"$readmemh(\"f\", two[1:2])", "1 2 3 4", Rows(), "xx xx 01 02 03 04"},
      {"$readmemb(\"f\", two[0:1])", "1 10 11", Rows(), "01 02 03 xx xx xx"},
  });
}

TEST(ReadmemMemorySlices, ASliceGivenByAPositionAndAWidthLoads) {
  ExpectLoads({
      {"$readmemh(\"f\", two[1 +: 2])", "1 2 3 4", Rows(), "xx xx 01 02 03 04"},
      {"$readmemh(\"f\", two[2 -: 2])", "1 2 3 4", Rows(), "xx xx 01 02 03 04"},
      {"$readmemb(\"f\", two[1 +: 1])", "11 10", Rows(), "xx xx 03 02 xx xx"},
      {"$readmemb(\"f\", mem[2 -: 2])", "11 10", FourWords(), "xx 03 02 xx"},
  });
}

TEST(ReadmemMemorySlices, AnUnknownBoundSelectsNoElement) {
  ExpectLoads({
      {"$readmemh(\"f\", mem[unknown:3])", "1 2", FourWords(), "xx xx xx xx"},
      {"$readmemh(\"f\", mem[0:unknown])", "1 2", FourWords(), "xx xx xx xx"},
  });
}

TEST(ReadmemMemorySlices, AddressesInsideTheSliceBoundTheLoad) {
  ExpectLoads({
      {"$readmemh(\"f\", mem[1:2], 2, 1)", "7 8", FourWords(), "xx 08 07 xx"},
      {"$readmemh(\"f\", mem[1:2], 2)", "7 8", FourWords(), "xx xx 07 xx"},
  });
}

TEST(ReadmemMemorySlices, AnAddressOutsideTheSliceIsReported) {
  constexpr const char* kFault =
      "$readmemh: start/finish address outside the slice bounds";
  ExpectRefused({
      {"$readmemh(\"f\", mem[1:2], 0)", kFault, "21.4"},
      {"$readmemh(\"f\", mem[1:2], 1, 3)", kFault, "21.4"},
      {"$readmemh(\"f\", two[1:2], 2, 0)", kFault, "21.4"},
  });
}

TEST(ReadmemMemoryNames, AMemoryWithNegativeBoundsLoadsInFull) {
  ExpectLoads({
      {"$readmemh(\"f\", neg)", "1 2 3 4", SignedWords(), "01 02 03 04"},
      {"$readmemb(\"f\", neg)", "1 10 11 100", SignedWords(), "01 02 03 04"},
      {"$readmemh(\"f\", turned)",
       "1 2 3 4",
       {"turned[-2]", "turned[-1]", "turned[0]", "turned[1]"},
       "01 02 03 04"},
      {"$readmemh(\"f\", neg, -1)", "1 2 3", SignedWords(), "xx 01 02 03"},
      {"$readmemh(\"f\", neg, -2, -1)", "1 2", SignedWords(), "01 02 xx xx"},
      {"$readmemb(\"f\", neg, 0, -2)", "1 10 11", SignedWords(), "03 02 01 xx"},
      {"$readmemh(\"f\", neg[-1:0])", "1 2", SignedWords(), "xx 01 02 xx"},
  });
}

TEST(ReadmemMemoryNames, AnArrayPropertyLoadsRowByRow) {
  ExpectLoads({
      {"$readmemh(\"f\", c.m)", "1 2 3 4", PropertyWords(), "01 02 03 04"},
      {"$readmemh(\"f\", c.m[1])", "5 6", PropertyWords(), "99 99 05 06"},
      {"$readmemh(\"f\", c.n)", "7 8", {"c.n[-1]", "c.n[0]"}, "07 08"},
  });
}

TEST(ReadmemMemoryNames, AStructureMemberLoads) {
  ExpectLoads({
      {"$readmemh(\"f\", s.a)", "1 2", {"s.a[0]", "s.a[1]"}, "01 02"},
      {"$readmemb(\"f\", s.b)", "1 10 11 100", MemberWords(), "1 2 3 4"},
      {"$readmemh(\"f\", s.b[1])", "5 6", MemberWords(), "x x 5 6"},
  });
}

TEST(ReadmemMemoryNames, AQueueAndADynamicArrayKeepTheirSize) {
  ExpectLoads({
      {"$readmemh(\"f\", q)",
       "1 2 3 4",
       {"q[0]", "q[1]", "q[2]", "q.size()"},
       "01 02 03 00000003"},
      {"$readmemh(\"f\", d, 1)",
       "5 6",
       {"d[0]", "d[1]", "d.size()"},
       "xx 05 00000002"},
  });
}

TEST(ReadmemMemoryNames, ANameThatSelectsNoArrayIsReported) {
  ExpectRefused({
      {"$readmemh(\"f\", plain)",
       "$readmemh: memory_name is not an unpacked array", "21.4"},
      {"$readmemb(\"f\", mem[1])",
       "$readmemb: memory_name resolves to a single element, not an array",
       "21.4"},
      {"$readmemh(\"f\", two[1][0])",
       "$readmemh: memory_name resolves to a single element, not an array",
       "21.4"},
      {"$readmemh(\"f\", two[0:1][0])",
       "$readmemh: a higher-order dimension must be indexed, not sliced",
       "21.4"},
      {"$readmemb(\"f\", cube[0:1][0][0:1])",
       "$readmemb: a higher-order dimension must be indexed, not sliced",
       "21.4"},
  });
}

TEST(ReadmemMemoryNames, AnAssociativeArrayWithoutAnIntegralIndexIsReported) {
  ExpectRefused({
      {"$readmemh(\"f\", by_text)",
       "$readmemh: associative array index must be of an integral type",
       "21.4.1"},
      {"$readmemb(\"f\", by_class)",
       "$readmemb: associative array index must be of an integral type",
       "21.4.1"},
  });
}

TEST(ReadmemMemoryNames, AnElementIsRefusedBeforeTheFileIsOpened) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  reg [7:0] mem [0:3];\n"
                       "  initial begin\n"
                       "    $readmemh(\"f\", mem[1]);\n"
                       "    $readmemb(\"f\", mem[0][0]);\n"
                       "    $display(\"%h\", mem[1]);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "xx\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the memory of $readmemh must be an unpacked array",
                            4, "21.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "$readmemh: memory_name resolves to a single element, not an array", 4,
      "21.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "$readmemb: memory_name resolves to a single element, not an array", 5,
      "21.4"));
}

TEST(ReadmemNumbers, ALeadingUnknownDigitPadsAWiderElement) {
  const std::string kUnknown = std::string(24, 'x') + "5";
  const std::string kFloating(25, 'z');
  ExpectLoads({
      {"$readmemh(\"f\", mem)", "x z 0x 3z", FourWords(), "xx zz 0x 3z"},
      {"$readmemh(\"f\", mem)", "X Z ? zX", FourWords(), "xx zz zz zx"},
      {"$readmemb(\"f\", mem)", "x z 0 1", FourWords(), "xx zz 00 01"},
      {"$readmemh(\"f\", wide)", "x5", {"wide[0]"}, kUnknown.c_str()},
      {"$readmemh(\"f\", wide)", "z", {"wide[0]"}, kFloating.c_str()},
  });
}

TEST(ReadmemNumbers, DigitsFillAnElementFromTheRight) {
  ExpectLoads({
      {"$readmemh(\"f\", mem)", "1_1 aB 1fe 7", FourWords(), "11 ab fe 07"},
      {"$readmemb(\"f\", mem)", "1_0 1000_0001 11 0", FourWords(),
       "02 81 03 00"},
      {"$readmemh(\"f\", wide)",
       "123456789_abcdef0123456789",
       {"wide[0]"},
       "123456789abcdef0123456789"},
  });
}

TEST(ReadmemNumbers, SpacesAndCommentsSeparateNumbers) {
  ExpectLoads({
      {"$readmemh(\"f\", mem)", "1/*2*/3//4\n5 /* 6", FourWords(),
       "01 03 05 xx"},
      {"$readmemh(\"f\", mem)", " \t1\r\n2\f3\v4 // 5", FourWords(),
       "01 02 03 04"},
      {"$readmemh(\"f\", mem)", "// 1\n/* 2 */", FourWords(), "xx xx xx xx"},
      {"$readmemh(\"f\", mem)", "", FourWords(), "xx xx xx xx"},
  });
}

TEST(ReadmemNumbers, ATokenThatIsNoNumberStopsTheLoad) {
  ExpectStops(
      {
          {"$readmemh(\"f\", mem)", "5 _1 6",
           "$readmemh: '_1' is not an unsized hexadecimal number"},
          {"$readmemh(\"f\", mem)", "5 _ 6",
           "$readmemh: '_' is not an unsized hexadecimal number"},
          {"$readmemh(\"f\", mem)", "5 1g 6",
           "$readmemh: '1g' is not an unsized hexadecimal number"},
          {"$readmemh(\"f\", mem)", "5 8'h1 6",
           "$readmemh: '8'h1' is not an unsized hexadecimal number"},
          {"$readmemh(\"f\", mem)", "5 1/2 6",
           "$readmemh: '1/2' is not an unsized hexadecimal number"},
          {"$readmemb(\"f\", mem)", "101 2 1",
           "$readmemb: '2' is not an unsized binary number"},
          {"$readmemb(\"f\", mem)", "101 _1 1",
           "$readmemb: '_1' is not an unsized binary number"},
      },
      FourWords(), "05 xx xx xx", "21.4");
}

TEST(ReadmemNumbers, AnAddressWithoutItsDigitsStopsTheLoad) {
  ExpectStops(
      {
          {"$readmemh(\"f\", mem)", "5 @ 1 6",
           "'@' is not followed directly by a hexadecimal address"},
          {"$readmemh(\"f\", mem)", "5 @x 6",
           "$readmemh: '@x': '@' is not followed directly by a hexadecimal "
           "address"},
          {"$readmemb(\"f\", mem)", "101 @_1 1",
           "$readmemb: '@_1': '@' is not followed directly by a hexadecimal "
           "address"},
      },
      FourWords(), "05 xx xx xx", "21.4");
}

std::vector<std::string> IntWords() {
  return {"ints[0]", "ints[1]", "ints[2]"};
}

TEST(ReadmemTwoStateElements, UnknownBitsLoadAsZero) {
  ExpectLoads({
      {"$readmemh(\"f\", ints)", "x 1z ffffffff", IntWords(),
       "00000000 00000010 ffffffff"},
      {"$readmemh(\"f\", ints)", "x00000001 z00000000000000002 3", IntWords(),
       "00000001 00000002 00000003"},
      {"$readmemh(\"f\", ints)", "0000000000000000000000001", IntWords(),
       "00000001 00000000 00000000"},
  });
}

TEST(ReadmemTwoStateElements, AValueWiderThanTheElementStopsTheLoad) {
  constexpr const char* kFault =
      "$readmemh: value out of range for the 2-state element type";
  ExpectStops(
      {
          {"$readmemh(\"f\", ints)", "1 100000000 2", kFault},
          {"$readmemh(\"f\", ints)", "1 10000000000000000 2", kFault},
      },
      IntWords(), "00000001 00000000 00000000", "21.4.2");
}

TEST(ReadmemEnumerations, EveryEnumeratorLoadsByItsValue) {
  ExpectLoads({
      {"$readmemh(\"f\", en)",
       "ffffffff 5 0",
       {"en[0]", "en[1]", "en[2]"},
       "ffffffff 00000005 00000000"},
      {"$readmemb(\"f\", half)",
       "1x 00",
       {"half[0] === 2'b1x", "half[1] === 2'b00"},
       "1 1"},
      {"$readmemh(\"f\", pair)", "5 4", {"pair[0]", "pair[1]"}, "5 4"},
  });
}

TEST(ReadmemEnumerations, AValueOfNoEnumeratorStopsTheLoad) {
  constexpr const char* kHexFault =
      "$readmemh: value out of range for the enumerated type";
  constexpr const char* kBinaryFault =
      "$readmemb: value out of range for the enumerated type";
  ExpectStops(
      {
          {"$readmemh(\"f\", en)", "5 7 5", kHexFault},
          {"$readmemh(\"f\", en)", "5 1ffffffff 5", kHexFault},
      },
      {"en[0]", "en[1]", "en[2]"}, "00000005 00000000 00000000", "21.4.2");
  ExpectStops(
      {
          {"$readmemb(\"f\", half)", "00 11", kBinaryFault},
          {"$readmemb(\"f\", half)", "00 1z", kBinaryFault},
      },
      {"half[0] === 2'b00", "half[1] === 2'bxx"}, "1 1", "21.4.2");
}

TEST(ReadmemAssociativeKeys, AnAddressIsConvertedToTheIndexType) {
  ExpectLoads({
      {"$readmemh(\"f\", by_int)",
       "@ffffffff 1 2",
       {"by_int[-1]", "by_int[0]", "by_int.num()"},
       "01 02 00000002"},
      {"$readmemh(\"f\", by_byte)",
       "@ff 1",
       {"by_byte[-1]", "by_byte.num()"},
       "01 00000001"},
      {"$readmemb(\"f\", by_wide)",
       "@ffffffffffffffff 1 10",
       {"by_wide[80'hffffffffffffffff]", "by_wide[80'h10000000000000000]",
        "by_wide.num()"},
       "01 02 00000002"},
      {"$readmemh(\"f\", by_any)",
       "@10000000000000001 7",
       {"by_any[68'h10000000000000001]", "by_any.num()"},
       "07 00000001"},
  });
}

TEST(ReadmemAssociativeKeys, AnAddressPastTheIndexTypeCreatesNoElement) {
  ExpectLoads({
      {"$readmemh(\"f\", by_byte)", "@100 1 2", {"by_byte.num()"}, "00000000"},
      {"$readmemh(\"f\", by_two)",
       "@3 1 2",
       {"by_two[3]", "by_two.num()"},
       "01 00000001"},
  });
}

TEST(ReadmemAssociativeKeys, TheTaskAddressesBoundTheKeys) {
  ExpectLoads({
      {"$readmemh(\"f\", by_int, 2, 1)",
       "1 2 3",
       {"by_int[2]", "by_int[1]", "by_int.num()"},
       "01 02 00000002"},
      {"$readmemh(\"f\", by_int, 1, 3)",
       "@2 7",
       {"by_int[2]", "by_int.num()"},
       "07 00000001"},
  });
}

constexpr const char* kOutsideRange =
    "file address outside the range given by the task";

TEST(ReadmemAssociativeKeys, AFileAddressOutsideTheTaskRangeIsReported) {
  ExpectStops(
      {
          {"$readmemh(\"f\", by_int, 1, 3)", "@9 7f", kOutsideRange},
          {"$readmemh(\"f\", by_int, 3, 1)", "@9 7f", kOutsideRange},
          {"$readmemb(\"f\", by_byte, 1)", "@100 1", kOutsideRange},
      },
      {"by_int.num()", "by_byte.num()"}, "00000000 00000000", "21.4");
}

TEST(ReadmemAddresses, TheTaskAddressesSelectWordsOfTheHighestDimension) {
  ExpectLoads({
      {"$readmemh(\"f\", two, 1)", "1 2 3 4 5", Rows(), "xx xx 01 02 03 04"},
      {"$readmemh(\"f\", two, 2, 1)", "1 2 3 4", Rows(), "xx xx 03 04 01 02"},
      {"$readmemh(\"f\", two)", "1 @2 5 6", Rows(), "01 xx xx xx 05 06"},
      {"$readmemh(\"f\", two)", "1 2 3", Rows(), "01 02 03 xx xx xx"},
  });
}

TEST(ReadmemAddresses, StoringStopsAtTheFinishAddress) {
  ExpectLoads({
      {"$readmemh(\"f\", mem, 1, 2)", "1 2 3 4", FourWords(), "xx 01 02 xx"},
      {"$readmemh(\"f\", mem, 1, 2)", "@2 7 8 9", FourWords(), "xx xx 07 xx"},
      {"$readmemh(\"f\", mem, 2, 1)", "@2 7 8 9", FourWords(), "xx 08 07 xx"},
      {"$readmemh(\"f\", mem, 1)", "@2 7 8 9", FourWords(), "xx xx 07 08"},
  });
}

TEST(ReadmemAddresses, AFileAddressOutsideTheTaskRangeStopsTheLoad) {
  ExpectStops(
      {
          {"$readmemh(\"f\", mem, 1, 2)", "@0 1", kOutsideRange},
          {"$readmemh(\"f\", mem, 1, 2)", "@3 1", kOutsideRange},
          {"$readmemh(\"f\", mem, 2, 1)", "@3 1", kOutsideRange},
          {"$readmemh(\"f\", mem, 2, 1)", "@0 1", kOutsideRange},
          {"$readmemh(\"f\", mem, 1)", "@9 1", kOutsideRange},
      },
      FourWords(), "xx xx xx xx", "21.4");
}

TEST(ReadmemAddresses, AWideFileAddressIsNotANegativeOne) {
  std::vector<Stopped> loads;
  for (const char* call :
       {"$readmemh(\"f\", neg, -2, 1)", "$readmemb(\"f\", neg, -2, 1)"}) {
    for (const char* text : {"@FFFFFFFFFFFFFFFF 1", "@FFFFFFFFFFFFFFFE 1",
                             "@10000000000000005 1"}) {
      loads.push_back({call, text, kOutsideRange});
    }
  }
  ExpectStops(loads, SignedWords(), "xx xx xx xx", "21.4");
}

TEST(ReadmemAddresses, AFileAddressOutsideTheHighestDimensionStopsTheLoad) {
  ExpectStops(
      {
          {"$readmemh(\"f\", two)", "@3 1",
           "file address outside the highest dimension's range"},
      },
      Rows(), "xx xx xx xx xx xx", "21.4.3");
}

TEST(ReadmemAddresses, OnlyAWordCountThatDiffersFromTheRangeWarns) {
  struct Counted {
    const char* text;
    bool warns;
  };
  for (const Counted& counted :
       {Counted{"1 2", true}, Counted{"1 2 3", false}, Counted{"1 2 3 4", true},
        Counted{"@0 1", false}}) {
    SimFixture f;
    RunCapture(kMemories, f);
    EXPECT_TRUE(LoadText(f, "$readmemh(\"f\", mem, 0, 2)", counted.text));
    EXPECT_EQ(static_cast<bool>(ReportedWarning(
                  f.diag.Diagnostics(),
                  "$readmemh: number of data words differs from the address "
                  "range",
                  1, "21.4")),
              counted.warns)
        << counted.text;
  }
}

TEST(ReadmemAddresses, AStepCrossesTheWordBoundaryInBothDirections) {
  SimFixture f;
  constexpr int64_t kHighest = std::numeric_limits<int64_t>::max();
  constexpr int64_t kLowest = std::numeric_limits<int64_t>::min();
  const AssocIndex kPastHighest = AssocIndex::Of(
      MakeLogic4VecVal(f.arena, 64, uint64_t{1} << 63U), true, 64, false);

  EXPECT_EQ(AssocIndex(kHighest).Stepped(false), kPastHighest);
  EXPECT_EQ(kPastHighest.Stepped(true), AssocIndex(kHighest));
  EXPECT_EQ(AssocIndex(-1).Stepped(false), AssocIndex(0));
  EXPECT_EQ(AssocIndex(0).Stepped(true), AssocIndex(-1));
  EXPECT_TRUE(AssocIndex(kLowest).Stepped(true) < AssocIndex(kLowest));
  EXPECT_EQ(AssocIndex(kLowest).Stepped(true).Stepped(false),
            AssocIndex(kLowest));
}

}  // namespace
