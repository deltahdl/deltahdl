#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kFirst =
    "  typedef union tagged { void Invalid; int Valid; } v_t;\n"
    "  function automatic void first();\n"
    "    v_t v;\n"
    "    v = tagged Valid 5;\n"
    "  endfunction\n";

std::string PrintedAfterFirst(std::string_view items) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n" + std::string(kFirst) + std::string(items) + "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  return out;
}

void ExpectTheSameBeforeAndAfterFirst(std::string_view second,
                                      std::string_view ending) {
  const std::string kOut =
      PrintedAfterFirst(std::string(second) +
                        "  initial begin second(); first(); second(); end\n");
  const std::string kHalf = kOut.substr(0, kOut.size() / 2);
  EXPECT_EQ(kOut, kHalf + kHalf);
  EXPECT_TRUE(kHalf.ends_with(ending)) << kOut;
}

TEST(TaggedLocalSim, AnUntaggedUnionTakesNoTagOfAnEarlierLocal) {
  EXPECT_EQ(
      PrintedAfterFirst("  typedef union { int Other; int Valid; } plain_t;\n"
                        "  function automatic void second();\n"
                        "    plain_t v;\n"
                        "    v.Other = 7;\n"
                        "    $display(\"%p %0d\", v, v.Other);\n"
                        "  endfunction\n"
                        "  initial begin first(); second(); end\n"),
      "'{Other:7} 7\n");
}

TEST(TaggedLocalSim, AnotherTaggedUnionTakesNoTagOfAnEarlierLocal) {
  ExpectTheSameBeforeAndAfterFirst(
      "  typedef union tagged { int Count; int Total; } c_t;\n"
      "  function automatic void second();\n"
      "    c_t v;\n"
      "    $display(\"%p\", v);\n"
      "    if (v matches tagged Total .n) $display(\"holds %0d\", n);\n"
      "    else $display(\"none\");\n"
      "    v = tagged Total 3;\n"
      "    $display(\"%p\", v);\n"
      "  endfunction\n",
      "none\n'{Total:3}\n");
}

TEST(TaggedLocalSim, ALocalGivenNoValueTakesNoTagOfAnEarlierLocal) {
  ExpectTheSameBeforeAndAfterFirst(
      "  function automatic void second();\n"
      "    v_t v;\n"
      "    $display(\"%p\", v);\n"
      "    if (v matches tagged Valid .n) $display(\"holds %0d\", n);\n"
      "    else $display(\"none\");\n"
      "  endfunction\n",
      "none\n");
}

TEST(TaggedLocalSim, AFormalAndABlocksLocalStartWithoutAnEarlierTag) {
  EXPECT_EQ(
      PrintedAfterFirst(
          "  task automatic give(output v_t v);\n"
          "    if (v matches tagged Valid .n) $display(\"holds %0d\", n);\n"
          "    else $display(\"none\");\n"
          "  endtask\n"
          "  v_t a;\n"
          "  initial begin\n"
          "    first();\n"
          "    give(a);\n"
          "    repeat (2) begin : blk\n"
          "      automatic v_t v;\n"
          "      if (v matches tagged Valid .n) $display(\"holds %0d\", n);\n"
          "      else $display(\"none\");\n"
          "      v = tagged Valid 6;\n"
          "      $display(\"%p\", v);\n"
          "    end\n"
          "  end\n"),
      "none\nnone\n'{Valid:6}\nnone\n'{Valid:6}\n");
}

TEST(TaggedLocalSim, AFormalLeftToItsDefaultTakesNoEarlierActualsTag) {
  EXPECT_EQ(
      PrintedAfterFirst(
          "  v_t none = tagged Invalid;\n"
          "  task automatic look(input v_t v = none);\n"
          "    if (v matches tagged Valid .n) $display(\"holds %0d\", n);\n"
          "    else $display(\"none\");\n"
          "  endtask\n"
          "  initial begin look(tagged Valid 5); look(); end\n"),
      "holds 5\nnone\n");
}

TEST(TaggedLocalSim, AnElementOfALocalArrayTakesNoTagOfAnEarlierArray) {
  EXPECT_EQ(
      PrintedAfterFirst(
          "  function automatic void fill();\n"
          "    v_t a [2];\n"
          "    v_t d [];\n"
          "    d = new[1];\n"
          "    a[1] = tagged Valid 5;\n"
          "    d[0] = tagged Valid 6;\n"
          "    $display(\"%p %p\", a[1], d[0]);\n"
          "  endfunction\n"
          "  function automatic void look();\n"
          "    v_t a [2];\n"
          "    v_t d [];\n"
          "    d = new[1];\n"
          "    if (a[1] matches tagged Valid .n) $display(\"holds %0d\", n);\n"
          "    else $display(\"none\");\n"
          "    if (d[0] matches tagged Valid .n) $display(\"holds %0d\", n);\n"
          "    else $display(\"none\");\n"
          "  endfunction\n"
          "  initial begin fill(); look(); end\n"),
      "'{Valid:5} '{Valid:6}\nnone\nnone\n");
}

TEST(TaggedLocalSim, ACallThatRunsWithinAnotherLeavesTheOutersTag) {
  EXPECT_EQ(PrintedAfterFirst("  function automatic void down(int n);\n"
                              "    v_t v;\n"
                              "    if (n == 0) v = tagged Invalid;\n"
                              "    else begin\n"
                              "      v = tagged Valid (n);\n"
                              "      down(n - 1);\n"
                              "      $display(\"%p\", v);\n"
                              "    end\n"
                              "  endfunction\n"
                              "  initial down(2);\n"),
            "'{Valid:1}\n'{Valid:2}\n");
}

TEST(TaggedLocalSim, AStaticLocalKeepsItsTagBesideAnothersOfItsName) {
  EXPECT_EQ(PrintedAfterFirst(
                "  function automatic void count();\n"
                "    static v_t v;\n"
                "    if (v matches tagged Valid .n) v = tagged Valid (n + 1);\n"
                "    else v = tagged Valid 1;\n"
                "    $display(\"%p\", v);\n"
                "  endfunction\n"
                "  function automatic void other();\n"
                "    v_t v;\n"
                "    v = tagged Invalid;\n"
                "  endfunction\n"
                "  initial begin count(); other(); count(); end\n"),
            "'{Valid:1}\n'{Valid:2}\n");
}

TEST(TaggedLocalSim, AStaticTasksOutputFormalKeepsItsTagWithItsValue) {
  EXPECT_EQ(
      PrintedAfterFirst("  task static give(input bit set, output v_t v);\n"
                        "    if (set) v = tagged Valid 5;\n"
                        "  endtask\n"
                        "  v_t a, b;\n"
                        "  initial begin\n"
                        "    give(1, a);\n"
                        "    give(0, b);\n"
                        "    $display(\"%p %p\", a, b);\n"
                        "  end\n"),
      "'{Valid:5} '{Valid:5}\n");
}

TEST(TaggedLocalSim, AModulesVariableKeepsItsTagBesideALocalOfItsName) {
  EXPECT_EQ(PrintedAfterFirst("  v_t v;\n"
                              "  initial begin\n"
                              "    v = tagged Invalid;\n"
                              "    first();\n"
                              "    if (v matches tagged Invalid)\n"
                              "      $display(\"kept\");\n"
                              "    else $display(\"lost\");\n"
                              "  end\n"),
            "kept\n");
}

TEST(TaggedLocalSim, APatternIdentifierLeavesTheTagOfTheVariableItHides) {
  EXPECT_EQ(PrintedAfterFirst(
                "  typedef union tagged { v_t In; int Out; } o_t;\n"
                "  o_t o;\n"
                "  v_t v;\n"
                "  initial begin\n"
                "    v = tagged Invalid;\n"
                "    o = tagged In (tagged Valid 5);\n"
                "    if (o matches tagged In .v) $display(\"%p\", v);\n"
                "    if (v matches tagged Invalid) $display(\"kept\");\n"
                "    else $display(\"lost\");\n"
                "  end\n"),
            "'{Valid:5}\nkept\n");
}

}  // namespace
