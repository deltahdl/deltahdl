#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectEachPrints(std::string_view source, const char* printed) {
  constexpr std::string_view kWritten = "always_comb";
  for (std::string_view procedure : {"always_comb", "always_latch"}) {
    std::string src(source);
    for (auto at = src.find(kWritten); at != std::string::npos;
         at = src.find(kWritten, at + procedure.size())) {
      src.replace(at, kWritten.size(), procedure);
    }
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), printed) << src;
    EXPECT_FALSE(f.diag.HasErrors()) << src;
  }
}

TEST(AlwaysCombBlockCallSim, AFunctionTheModuleReachesWakesABlocksProcedure) {
  ExpectEachPrints(
      "package p;\n"
      "  int pg = 1;\n"
      "  function int pf(int x); return x + pg; endfunction\n"
      "endpackage\n"
      "package q;\n"
      "  int qg = 1;\n"
      "  function int qf(int x); return x + qg; endfunction\n"
      "endpackage\n"
      "module m;\n"
      "  import q::*;\n"
      "  int g = 1, a = 10;\n"
      "  function int f(int x); return x + g; endfunction\n"
      "  if (1) begin : b\n"
      "    int y, z, w;\n"
      "    always_comb y = f(a);\n"
      "    always_comb z = p::pf(a);\n"
      "    always_comb w = qf(a);\n"
      "  end\n"
      "  initial begin\n"
      "    #1 g = 5; p::pg = 6; q::qg = 7;\n"
      "    #1 $display(\"%0d %0d %0d\", b.y, b.z, b.w);\n"
      "  end\n"
      "endmodule\n",
      "15 16 17\n");
}

TEST(AlwaysCombBlockCallSim, AFunctionOfEachKindOfBlockWakesItsProcedure) {
  ExpectEachPrints(
      "module m;\n"
      "  int g = 1, a = 10;\n"
      "  if (1) begin : b\n"
      "    int y;\n"
      "    function int f(int x); return x + g; endfunction\n"
      "    always_comb y = f(a);\n"
      "  end\n"
      "  case (2)\n"
      "    2: begin : c\n"
      "      int y;\n"
      "      function int f(int x); return x * g; endfunction\n"
      "      always_comb y = f(a);\n"
      "    end\n"
      "  endcase\n"
      "  for (genvar i = 0; i < 2; i++) begin : l\n"
      "    int h = 1, y;\n"
      "    function int f(int x); return x + h + i; endfunction\n"
      "    always_comb y = f(a);\n"
      "  end\n"
      "  initial begin\n"
      "    #1 g = 5; l[1].h = 7;\n"
      "    #1 $display(\"%0d %0d %0d %0d\", b.y, c.y, l[0].y, l[1].y);\n"
      "  end\n"
      "endmodule\n",
      "15 50 11 18\n");
}

TEST(AlwaysCombBlockCallSim, TheNearestFunctionOfTheNameIsSearched) {
  ExpectEachPrints(
      "module m;\n"
      "  int g = 1, k = 1, a = 10;\n"
      "  function int f(int x); return x + k; endfunction\n"
      "  if (1) begin : o\n"
      "    function int f(int x); return x + g; endfunction\n"
      "    if (1) begin : i\n"
      "      int y;\n"
      "      always_comb begin\n"
      "        y = f(a);\n"
      "        $display(\"%0d at %0t\", y, $time);\n"
      "      end\n"
      "    end\n"
      "  end\n"
      "  initial begin\n"
      "    #1 k = 9;\n"
      "    #1 g = 5;\n"
      "  end\n"
      "endmodule\n",
      "11 at 0\n15 at 2\n");
}

TEST(AlwaysCombBlockCallSim, ANearerVariableOfTheNameDoesNotWake) {
  ExpectEachPrints(
      "module m;\n"
      "  int g = 1, a = 10;\n"
      "  function int f(int x); return x + g; endfunction\n"
      "  if (1) begin : o\n"
      "    int h = 1;\n"
      "    function int e(int x); return x + h; endfunction\n"
      "    if (1) begin : i\n"
      "      int g = 100, h = 100, y;\n"
      "      always_comb begin\n"
      "        y = f(a) + e(a);\n"
      "        $display(\"%0d at %0t\", y, $time);\n"
      "      end\n"
      "      initial begin #1 g = 200; h = 200; end\n"
      "    end\n"
      "  end\n"
      "  initial begin\n"
      "    #2 g = 5;\n"
      "    #1 o.h = 6;\n"
      "  end\n"
      "endmodule\n",
      "22 at 0\n26 at 2\n31 at 3\n");
}

constexpr std::string_view kImportedBeside[] = {
    "module m;\n"
    "  import p::*;\n"
    "  int a = 10;\n"
    "  function int f(int x); return x + g; endfunction\n"
    "  if (1) begin : b\n"
    "    int g = 100, y;\n"
    "    always_comb begin\n"
    "      y = f(a);\n"
    "      $display(\"%0d at %0t\", y, $time);\n"
    "    end\n"
    "    initial #1 g = 200;\n"
    "  end\n"
    "  initial #2 p::g = 5;\n"
    "endmodule\n",
    "module m;\n"
    "  int a = 10;\n"
    "  if (1) begin : o\n"
    "    import p::*;\n"
    "    function int f(int x); return x + g; endfunction\n"
    "    if (1) begin : i\n"
    "      int g = 100, y;\n"
    "      always_comb begin\n"
    "        y = f(a);\n"
    "        $display(\"%0d at %0t\", y, $time);\n"
    "      end\n"
    "      initial #1 g = 200;\n"
    "    end\n"
    "  end\n"
    "  initial #2 p::g = 5;\n"
    "endmodule\n",
    "module m;\n"
    "  int g = 1, a = 10;\n"
    "  function int f(int x); return x + g; endfunction\n"
    "  if (1) begin : b\n"
    "    import p::*;\n"
    "    int y;\n"
    "    always_comb begin\n"
    "      y = f(a);\n"
    "      $display(\"%0d at %0t\", y, $time);\n"
    "    end\n"
    "    initial #1 p::g = 200;\n"
    "  end\n"
    "  initial #2 g = 5;\n"
    "endmodule\n",
    "module m;\n"
    "  int g = 1, a = 10;\n"
    "  if (1) begin : b\n"
    "    import p::pf;\n"
    "    int g = 100, y;\n"
    "    always_comb begin\n"
    "      y = pf(a);\n"
    "      $display(\"%0d at %0t\", y, $time);\n"
    "    end\n"
    "    initial #1 g = 200;\n"
    "  end\n"
    "  initial #2 p::g = 5;\n"
    "endmodule\n"};

TEST(AlwaysCombBlockCallSim, AnImportedNameIsThePackagesOwn) {
  for (std::string_view reader : kImportedBeside) {
    ExpectEachPrints(
        "package p;\n"
        "  int g = 1;\n"
        "  function int pf(int x); return x + g; endfunction\n"
        "endpackage\n" +
            std::string(reader),
        "11 at 0\n15 at 2\n");
  }
}

TEST(AlwaysCombBlockCallSim, AFunctionCalledThroughOthersWakes) {
  ExpectEachPrints(
      "module m;\n"
      "  int g = 1, h = 1, a = 10;\n"
      "  function int f(int x); return x + g; endfunction\n"
      "  if (1) begin : o\n"
      "    function int e(int x); return f(x) + h; endfunction\n"
      "    if (1) begin : i\n"
      "      int g = 100, y;\n"
      "      function int d(int x); return e(x) * 2; endfunction\n"
      "      always_comb begin\n"
      "        y = d(a);\n"
      "        $display(\"%0d at %0t\", y, $time);\n"
      "      end\n"
      "      initial #1 g = 200;\n"
      "    end\n"
      "  end\n"
      "  initial begin\n"
      "    #2 g = 5;\n"
      "    #1 h = 7;\n"
      "  end\n"
      "endmodule\n",
      "24 at 0\n32 at 2\n44 at 3\n");
}

TEST(AlwaysCombBlockCallSim, AFunctionCalledTwiceOrRecursivelyWakes) {
  ExpectEachPrints(
      "module m;\n"
      "  int g = 1, h = 1, a = 2, y, z;\n"
      "  function int f(int x); return x + g; endfunction\n"
      "  function automatic int r(int n);\n"
      "    return n == 0 ? h : r(n - 1) + 1;\n"
      "  endfunction\n"
      "  always_comb begin\n"
      "    y = f(a) + f(1);\n"
      "    z = r(a);\n"
      "    $display(\"%0d %0d at %0t\", y, z, $time);\n"
      "  end\n"
      "  initial begin\n"
      "    #1 g = 5;\n"
      "    #1 h = 7;\n"
      "  end\n"
      "endmodule\n",
      "5 3 at 0\n13 3 at 1\n13 9 at 2\n");
}

TEST(AlwaysCombBlockCallSim, OnlyThePartAnOuterFunctionReadsWakes) {
  ExpectEachPrints(
      "module m;\n"
      "  int a = 10;\n"
      "  localparam int P = 3;\n"
      "  logic [3:0] v = 0, w = 0;\n"
      "  function int e(int x); return x + w[P]; endfunction\n"
      "  for (genvar i = 1; i < 2; i++) begin : l\n"
      "    function int f(int x); return x + i + v[i]; endfunction\n"
      "    if (1) begin : n\n"
      "      localparam int P = 0;\n"
      "      logic [3:0] w = 0;\n"
      "      int i = 50, y;\n"
      "      always_comb begin\n"
      "        y = f(e(a));\n"
      "        $display(\"%0d at %0t\", y, $time);\n"
      "      end\n"
      "      initial begin #1 i = 60; w = 15; end\n"
      "    end\n"
      "  end\n"
      "  initial begin\n"
      "    #2 v[1] = 1;\n"
      "    #1 v[0] = 1; w[0] = 1;\n"
      "    #1 w[3] = 1;\n"
      "  end\n"
      "endmodule\n",
      "11 at 0\n12 at 2\n13 at 4\n");
}

TEST(AlwaysCombBlockCallSim, ANameReadAboveItsBlocksOwnIsTheOuterOne) {
  ExpectEachPrints(
      "module m;\n"
      "  int g = 1, a = 10;\n"
      "  if (1) begin : b\n"
      "    function int f(int x); return x + g; endfunction\n"
      "    int g = 100, y;\n"
      "    always_comb begin\n"
      "      y = f(a);\n"
      "      $display(\"%0d at %0t\", y, $time);\n"
      "    end\n"
      "    initial #1 g = 200;\n"
      "  end\n"
      "  initial #2 g = 5;\n"
      "endmodule\n",
      "11 at 0\n15 at 2\n");
}

TEST(AlwaysCombBlockCallSim, AStaticDeferredAssertionOfABlockRunsAgain) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  int g = 0, a = 1;\n"
                       "  if (1) begin : b\n"
                       "    function bit apart(int x); return x != g; "
                       "endfunction\n"
                       "    assert #0 (apart(a)) else $display(\"fails at "
                       "%0t\", $time);\n"
                       "  end\n"
                       "  initial #1 g = 1;\n"
                       "endmodule\n",
                       f),
            "fails at 1\n");
}

TEST(AlwaysCombBlockCallSim, AnElementOfAnEmptyRowOfAnArrayOfQueuesReadsZero) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  int aq [2][$];\n"
                       "  int y;\n"
                       "  always_comb y = aq[0][0] + 3;\n"
                       "  initial #1 $display(\"%0d\", y);\n"
                       "endmodule\n",
                       f),
            "3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct NestedChange {
  std::string_view declared;
  std::string_view setup;
  std::string_view read;
  std::string_view change;
};

constexpr NestedChange kNestedChanges[] = {
    {"int q [$][$];", "q.push_back('{2})", "q[0][0]", "q[0].push_front(9)"},
    {"int q [$][$];", "q.push_back('{2})", "q[0].size() == 1 ? 2 : 9",
     "q[0].push_back(3)"},
    {"int q [$][$]; int i = 0;", "q.push_back('{2})", "q[0][0]",
     "q[i].push_front(9)"},
    {"int q [$][$];", "q.push_back('{2})", "q[0][0]", "q[0][0] = 9"},
    {"int q [$][$];", "q.push_back('{2})", "q[0][0]", "q[0] = '{9, 6}"},
    {"int d [][];", "d = '{'{2, 6}}", "d[0][0]", "d[0] = '{9}"},
    {"int m [$][2];", "m.push_back('{2, 6})", "m[0][0]", "m[0] = '{9, 6}"},
    {"int m [$][2];", "m.push_back('{2, 6})", "m[0][0]", "m[0][0] = 9"},
    {"int r [$][$][$];", "r.push_back('{'{2}})", "r[0][0][0]",
     "r[0][0].push_front(9)"},
    {"int w [2][$];", "w[1].push_back(2)", "w[1][0]", "w[1].push_front(9)"},
    {"int w [2][$]; int i = 1;", "w[i].push_back(2)", "w[1][0]",
     "w[i].push_front(9)"},
    {"int w [2][2][$]; int i = 1;", "w[i][0].push_back(2)", "w[1][0][0]",
     "w[1][i - 1].push_front(9)"},
    {"int a [string][$];", "a[\"k\"].push_back(2)", "a[\"k\"][0]",
     "a[\"k\"].push_front(9)"},
    {"", "p::q.push_back('{2})", "p::q[0][0]", "p::q[0].push_front(9)"},
    {"leaf u ();", "u.q.push_back('{2})", "u.q[0][0]", "u.q[0].push_front(9)"},
    {"class C; static int q [$][$]; endclass", "C::q.push_back('{2})",
     "C::q[0][0]", "C::q[0].push_front(9)"},
    {"class C; static int w [2][$]; endclass", "C::w[1].push_back(2)",
     "C::w[1][0]", "C::w[1].push_front(9)"},
    {"class C; static int a [string][$]; endclass", "C::a[\"k\"].push_back(2)",
     "C::a[\"k\"][0]", "C::a[\"k\"].push_front(9)"},
};

TEST(AlwaysCombNestedArraySim, RunsAgainWhenAnArrayWithinAnArrayChanges) {
  for (const NestedChange& nested : kNestedChanges) {
    ExpectEachPrints(
        std::format("package p; int q [$][$]; endpackage\n"
                    "module leaf; int q [$][$]; endmodule\n"
                    "module t;\n"
                    "  {}\n"
                    "  int y;\n"
                    "  always_comb y = {};\n"
                    "  initial begin\n"
                    "    {};\n"
                    "    #1 $display(\"%0d\", y);\n"
                    "    {};\n"
                    "    #1 $display(\"%0d\", y);\n"
                    "  end\n"
                    "endmodule\n",
                    nested.declared, nested.read, nested.setup, nested.change),
        "2\n9\n");
  }
}

}  // namespace
