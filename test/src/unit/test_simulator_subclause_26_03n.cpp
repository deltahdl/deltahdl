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

TEST(PackageHandles, APackagesContainersReachTheirObjectsInAndOutOfIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  class C; int v; endclass\n"
                 "  C q [$], aa [string], fa [2], h;\n"
                 "  function void fill(C x);\n"
                 "    q.push_back(x); q[0].v = 5;\n"
                 "    aa[\"k\"] = x; aa[\"k\"].v += 2;\n"
                 "    fa[1] = x; fa[1].v++;\n"
                 "    h = x; h.v *= 2;\n"
                 "  endfunction\n"
                 "endpackage\n"
                 "module t;\n"
                 "  import p::*;\n"
                 "  C x = new;\n"
                 "  initial begin\n"
                 "    fill(x); $display(\"%0d\", x.v);\n"
                 "    q[0].v = 9; $display(\"%0d\", h.v);\n"
                 "    p::q[0].v = 10; p::aa[\"k\"].v += 1; p::fa[1].v++;\n"
                 "    $display(\"%0d %0d\", x.v, aa[\"k\"].v);\n"
                 "    p::aa[\"k\"] = new; p::aa[\"k\"].v = 3;\n"
                 "    $display(\"%0d %0d\", p::aa[\"k\"].v, x.v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "16\n9\n12 12\n3 12\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackageHandles, ASubroutineSeesThePropertyItsHandlesClassDeclares) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  class P; int v; endclass\n"
                       "  class D extends P; int v; endclass\n"
                       "  P h;\n"
                       "  function void set(D d); h = d; h.v = 5; endfunction\n"
                       "  function int get(); return h.v; endfunction\n"
                       "endpackage\n"
                       "module t;\n"
                       "  p::D d = new;\n"
                       "  initial begin\n"
                       "    d.v = 1; p::set(d);\n"
                       "    $display(\"%0d %0d\", d.v, p::get());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackageHandles, AVariableOfThePackageIsNotAModulesHandleOfItsName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  int h = 5, g = 4;\n"
                       "  function int pick(logic c);\n"
                       "    return c ? h : g;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module t;\n"
                       "  class C; int v; endclass\n"
                       "  C h;\n"
                       "  initial $display(\"%0d\", p::pick(1'bx));\n"
                       "endmodule\n",
                       f),
            "4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PackageHandles, DISABLED_APropertyTakesTheClassItsPackagesTypedefNames) {
  struct Design {
    const char* source;
    const char* output;
  };
  const Design kDesigns[] = {
      {"package p;\n"
       "  class k; int w = 6; endclass\n"
       "  typedef k t;\n"
       "  class c; t v = new; endclass\n"
       "endpackage\n"
       "package q;\n"
       "  class k; int w = 7; endclass\n"
       "  typedef k t;\n"
       "  class d; t v = new; endclass\n"
       "endpackage\n"
       "module top;\n"
       "  p::c a = new;\n"
       "  q::d b = new;\n"
       "  initial $display(\"%0d %0d\", a.v.w, b.v.w);\n"
       "endmodule\n",
       "6 7\n"},
  };
  for (const Design& design : kDesigns) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

}  // namespace
