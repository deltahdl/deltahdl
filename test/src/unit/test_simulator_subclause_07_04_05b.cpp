#include <gtest/gtest.h>

#include <format>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_net_body_places.h"

using namespace delta;

namespace {

void ExpectPrintedWhereADynamicArrayIsBuilt(std::string_view body,
                                            std::string_view printed) {
  for (const NetBodyPlace& place : kNetBodyPlaces) {
    if (place.name == "loop generate block") continue;
    SCOPED_TRACE(place.name);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::format("{}{}{}{}{}", place.head, place.open, body,
                                     place.close, place.tail),
                         f),
              printed);
  }
}

TEST(ArrayRowIndexing, AnIndexIntoARowOfADynamicArrayNamesItsDeclaredIndex) {
  ExpectPrintedWhereADynamicArrayIsBuilt(
      "  int e [][2:3][0:1];\n"
      "  int d [][1:0][0:2];\n"
      "  initial begin\n"
      "    automatic int i = 3;\n"
      "    e = new[1];\n"
      "    e[0][3][1] = 5;\n"
      "    e[0][2][0] = 6;\n"
      "    e[0][i][0] = 4;\n"
      "    d = new[1];\n"
      "    d[0][1][0] = 7;\n"
      "    $display(\"%0d %0d %0d\", e[0][3][1], e[0][2][0], e[0][i][0]);\n"
      "    $display(\"%p\", e);\n"
      "    $display(\"%p\", d);\n"
      "  end\n",
      "5 6 4\n'{'{'{6, 0}, '{4, 5}}}\n'{'{'{7, 0, 0}, '{0, 0, 0}}}\n");
}

TEST(ArrayRowIndexing,
     AnIndexIntoARowOfAQueueOrAssociativeArrayNamesItsDeclaredIndex) {
  ExpectPrintedInEveryNetBodyPlace(
      "",
      "  int q [$][2:3][0:1];\n"
      "  int a [int][2:3][0:1];\n"
      "  initial begin\n"
      "    q.push_back('{'{0, 0}, '{0, 0}});\n"
      "    q[0][3][1] = 8;\n"
      "    a[4][3][1] = 9;\n"
      "    a[4][2][0] = 1;\n"
      "    $display(\"%0d %0d %0d\", q[0][3][1], a[4][3][1], a[4][2][0]);\n"
      "  end\n",
      "8 9 1\n");
}

TEST(ArrayRowIndexing, AnIndexIntoANestedRowNamesEachLevelsDeclaredIndex) {
  ExpectPrintedWhereADynamicArrayIsBuilt(
      "  int n [][1:0][2:3][0:1];\n"
      "  initial begin\n"
      "    n = new[1];\n"
      "    n[0][0][3][1] = 6;\n"
      "    $display(\"%0d %p\", n[0][0][3][1], n);\n"
      "  end\n",
      "6 '{'{'{'{0, 0}, '{0, 0}}, '{'{0, 0}, '{0, 6}}}}\n");
}

}  // namespace
