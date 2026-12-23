#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kArrayPackage =
    "package a;\n"
    "  typedef int e_t [2];\n"
    "  typedef e_t f_t;\n"
    "endpackage\n";

struct Chain {
  std::string_view declared;
  std::string_view type;
};

constexpr Chain kArrayChains[] = {
    {.declared = "typedef int e_t [3:2];", .type = "a::f_t"},
    {.declared = "typedef a::f_t e_t;", .type = "e_t"},
    {.declared = "typedef a::f_t g_t;", .type = "g_t"},
    {.declared = "typedef int h_t [2]; typedef h_t g_t;", .type = "g_t"},
};

void ExpectPrints(const std::string& src, std::string_view shown) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), shown) << src;
  EXPECT_FALSE(f.has_errors) << src;
}

TEST(TypedefThroughTwoPackages, APropertyTakesItsDimensionsWhereTheyAreNamed) {
  for (std::string_view own : {"typedef int e_t [3:2];", "typedef int h_t;"}) {
    ExpectPrints(std::format("{}package p;\n"
                             "  {}\n"
                             "  class C; a::f_t v; endclass\n"
                             "endpackage\n"
                             "module t;\n"
                             "  initial begin\n"
                             "    static p::C c = new;\n"
                             "    c.v[0] = 4; c.v[1] = 5;\n"
                             "    $display(\"%0d %0d\", c.v[0], c.v[1]);\n"
                             "  end\n"
                             "endmodule\n",
                             kArrayPackage, own),
                 "4 5\n");
  }
}

TEST(TypedefThroughTwoPackages, AMethodsQueueHoldsArraysOfThoseDimensions) {
  for (const Chain& chain : kArrayChains) {
    ExpectPrints(std::format("{}package p;\n"
                             "  {}\n"
                             "  class C;\n"
                             "    function int get();\n"
                             "      {} q [$];\n"
                             "      q.push_back('{{4, 5}});\n"
                             "      return q[0][1];\n"
                             "    endfunction\n"
                             "  endclass\n"
                             "endpackage\n"
                             "module t;\n"
                             "  initial begin\n"
                             "    static p::C c = new;\n"
                             "    $display(\"%0d\", c.get());\n"
                             "  end\n"
                             "endmodule\n",
                             kArrayPackage, chain.declared, chain.type),
                 "5\n");
  }
}

TEST(TypedefThroughTwoPackages, APackagesQueueHoldsArraysOfThoseDimensions) {
  for (const Chain& chain : kArrayChains) {
    ExpectPrints(
        std::format("{}package p;\n"
                    "  {}\n"
                    "  {} q [$];\n"
                    "endpackage\n"
                    "module t;\n"
                    "  int v [2] = '{{4, 5}};\n"
                    "  initial begin\n"
                    "    p::q.push_back(v);\n"
                    "    $display(\"%0d %0d\", p::q[0][0], p::q[0][1]);\n"
                    "  end\n"
                    "endmodule\n",
                    kArrayPackage, chain.declared, chain.type),
        "4 5\n");
  }
}

TEST(TypedefThroughTwoPackages, APropertysSelectFollowsTheRangeNamedThere) {
  for (std::string_view own :
       {"typedef logic [7:0] b_t;", "typedef int h_t;"}) {
    ExpectPrints(std::format("package a;\n"
                             "  typedef logic [0:7] b_t;\n"
                             "  typedef b_t w_t;\n"
                             "endpackage\n"
                             "package p;\n"
                             "  {}\n"
                             "  class C; a::w_t v; endclass\n"
                             "endpackage\n"
                             "module t;\n"
                             "  initial begin\n"
                             "    static p::C c = new;\n"
                             "    c.v = 8'h80;\n"
                             "    $display(\"%b %b\", c.v[0], c.v[7]);\n"
                             "  end\n"
                             "endmodule\n",
                             own),
                 "1 0\n");
  }
}

TEST(TypedefThroughTwoPackages, ATypeArgumentMatchesTheTypeItStandsFor) {
  for (std::string_view type : {"a::f_t", "p::e_t"}) {
    ExpectPrints(std::format("package a;\n"
                             "  typedef int e_t;\n"
                             "  typedef e_t f_t;\n"
                             "endpackage\n"
                             "package p;\n"
                             "  typedef a::f_t e_t;\n"
                             "endpackage\n"
                             "class G #(type T = bit);\n"
                             "  static int count = 0;\n"
                             "  function new(); count++; endfunction\n"
                             "endclass\n"
                             "module t;\n"
                             "  G #({}) x = new;\n"
                             "  G #(int) y = new;\n"
                             "  G #(byte) z = new;\n"
                             "  initial #1 $display(\"%0d %0d\",\n"
                             "                      G#(int)::count,\n"
                             "                      G#(byte)::count);\n"
                             "endmodule\n",
                             type),
                 "2 1\n");
  }
}

}  // namespace
