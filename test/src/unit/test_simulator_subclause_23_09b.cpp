#include <gtest/gtest.h>

#include <string>
#include <utility>
#include <vector>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ScopeRulesSim,
     AModuleSubroutineCalledFromAMethodReachesTheModulesVariable) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  logic [31:0] a;\n"
          "  function void g(); a = 32'h1234_5678; endfunction\n"
          "  function logic [31:0] rd(); return a; endfunction\n"
          "  task tk(); a = 32'hCAFE_F00D; endtask\n"
          "  class K;\n"
          "    logic [63:0] a;\n"
          "    function void u(); g(); endfunction\n"
          "    function logic [31:0] r(); return rd(); endfunction\n"
          "    task v(); tk(); endtask\n"
          "  endclass\n"
          "  class S;\n"
          "    static logic [63:0] a;\n"
          "    static function void su(); g(); endfunction\n"
          "  endclass\n"
          "  K k;\n"
          "  initial begin\n"
          "    k = new; k.a = 64'h1111_2222_3333_4444; a = 32'h5555_6666;\n"
          "    $display(\"r %h\", k.r());\n"
          "    k.u(); $display(\"u %h %h\", a, k.a);\n"
          "    k.v(); $display(\"v %h %h\", a, k.a);\n"
          "    a = 0; S::a = 64'h77; S::su(); $display(\"su %h %h\", a, "
          "S::a);\n"
          "    a = 0; g(); $display(\"g %h\", a);\n"
          "  end\n"
          "endmodule\n",
          f),
      "r 55556666\nu 12345678 1111222233334444\nv cafef00d 1111222233334444\n"
      "su 12345678 0000000000000077\ng 12345678\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ScopeRulesSim,
     AUnitOrPackageSubroutineCalledFromAMethodReachesItsOwnScopesVariable) {
  const std::string kSources[] = {
      "logic [31:0] a;\n"
      "function void g(); a = 32'h1234_5678; endfunction\n"
      "function logic [31:0] rd(); return a; endfunction\n"
      "task tk(); a = 32'hCAFE_F00D; endtask\n"
      "class K;\n"
      "  logic [63:0] a;\n"
      "  function void u(); g(); endfunction\n"
      "  function logic [31:0] r(); return rd(); endfunction\n"
      "  task v(); tk(); endtask\n"
      "endclass\n"
      "module m;\n"
      "  K k;\n"
      "  initial begin\n"
      "    k = new; k.a = 64'h1111_2222_3333_4444; a = 32'h5555_6666;\n"
      "    $display(\"r %h\", k.r());\n"
      "    k.u(); $display(\"u %h %h\", a, k.a);\n"
      "    k.v(); $display(\"v %h %h\", a, k.a);\n"
      "  end\n"
      "endmodule\n",
      "package pk;\n"
      "  logic [31:0] a;\n"
      "  function void g(); a = 32'h1234_5678; endfunction\n"
      "  function logic [31:0] rd(); return a; endfunction\n"
      "  task tk(); a = 32'hCAFE_F00D; endtask\n"
      "  class K;\n"
      "    logic [63:0] a;\n"
      "    function void u(); g(); endfunction\n"
      "    function logic [31:0] r(); return rd(); endfunction\n"
      "    task v(); tk(); endtask\n"
      "  endclass\n"
      "endpackage\n"
      "module m;\n"
      "  import pk::*;\n"
      "  K k;\n"
      "  initial begin\n"
      "    k = new; k.a = 64'h1111_2222_3333_4444; pk::a = 32'h5555_6666;\n"
      "    $display(\"r %h\", k.r());\n"
      "    k.u(); $display(\"u %h %h\", pk::a, k.a);\n"
      "    k.v(); $display(\"v %h %h\", pk::a, k.a);\n"
      "  end\n"
      "endmodule\n",
  };
  for (const std::string& source : kSources) {
    SCOPED_TRACE(source);
    SimFixture f;
    EXPECT_EQ(RunCapture(source, f),
              "r 55556666\nu 12345678 1111222233334444\n"
              "v cafef00d 1111222233334444\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(ScopeRulesSim, AMethodsBareArrayReadIsItsPropertyBesideAModuleArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  int arr [3];\n"
          "  int dyn [];\n"
          "  logic [7:0] two [2][2];\n"
          "  class A;\n"
          "    int arr [3];\n"
          "    int dyn [];\n"
          "    logic [7:0] two [2][2];\n"
          "    function void w();\n"
          "      arr[1] = 44; dyn = new[2]; dyn[1] = 55; two[1][0] = 8'h66;\n"
          "    endfunction\n"
          "    function string r();\n"
          "      return $sformatf(\"%0d %0d %0d %h\", arr[1], dyn.size(),\n"
          "                       dyn[1], two[1][0]);\n"
          "    endfunction\n"
          "  endclass\n"
          "  A a;\n"
          "  initial begin\n"
          "    a = new; arr[1] = 1; dyn = new[5]; dyn[1] = 2;\n"
          "    two[1][0] = 8'h03;\n"
          "    a.w();\n"
          "    $display(\"method %s\", a.r());\n"
          "    $display(\"handle %0d %0d %0d %h\", a.arr[1], a.dyn.size(),\n"
          "             a.dyn[1], a.two[1][0]);\n"
          "    $display(\"module %0d %0d %0d %h\", arr[1], dyn.size(), "
          "dyn[1],\n"
          "             two[1][0]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "method 44 2 55 66\nhandle 44 2 55 66\nmodule 1 5 2 03\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ScopeRulesSim,
     AMethodsBareArrayReadIsItsPropertyBesideAUnitOrPackageArray) {
  const std::vector<std::pair<std::string, std::string>> kCases = {
      {"int arr [3];\n"
       "class A;\n"
       "  int arr [3];\n"
       "  function int r0(); return arr[0]; endfunction\n"
       "  function void w0(); arr[0] = 44; endfunction\n"
       "endclass\n"
       "module m;\n"
       "  A a;\n"
       "  initial begin\n"
       "    a = new; arr[0] = 1;\n"
       "    a.w0();\n"
       "    $display(\"%0d %0d %0d\", a.r0(), arr[0], a.arr[0]);\n"
       "  end\n"
       "endmodule\n",
       "44 1 44\n"},
      {"package pk;\n"
       "  int arr [3];\n"
       "  class A;\n"
       "    int arr [3];\n"
       "    function int r0(); return arr[0]; endfunction\n"
       "    function void w0(); arr[0] = 44; endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module m;\n"
       "  pk::A a;\n"
       "  initial begin\n"
       "    a = new; pk::arr[0] = 1;\n"
       "    a.w0();\n"
       "    $display(\"%0d %0d %0d\", a.r0(), pk::arr[0], a.arr[0]);\n"
       "  end\n"
       "endmodule\n",
       "44 1 44\n"},
  };
  for (const auto& [kSource, kExpected] : kCases) {
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), kExpected);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

constexpr const char* kOuterArrays =
    "int arr [3] = '{100, 200, 300};\n"
    "int dyn [] = '{1, 2, 3, 4, 5};\n"
    "int q [$] = '{1, 2, 3, 4, 5, 6};\n"
    "int aa [int] = '{1:1, 7:7, 9:9};\n"
    "logic [7:0] two [2][2] = '{'{8'h01, 8'h02}, '{8'h03, 8'h04}};\n";

constexpr const char* kArrayPropertyClass =
    "class A;\n"
    "  int arr [3];\n"
    "  int dyn [];\n"
    "  int q [$];\n"
    "  int aa [int];\n"
    "  logic [7:0] two [2][2];\n"
    "  function void w();\n"
    "    arr = '{5, 1, 9}; dyn = new[2]; dyn[0] = 3; dyn[1] = 7;\n"
    "    q = '{4, 6}; q.push_back(2); aa[2] = 8; two[1][0] = 8'h66;\n"
    "  endfunction\n"
    "  function string red();\n"
    "    int f [$], fi [$], mn [$], mx [$];\n"
    "    f = arr.find(x) with (x > 4);\n"
    "    fi = arr.find_index(x) with (x == 9);\n"
    "    mn = arr.min();\n"
    "    mx = dyn.max();\n"
    "    return $sformatf(\"%0d %0d %0d %0d %0d %0d %0d %0d\", arr.sum(),\n"
    "                     dyn.sum(), arr.product(), f.size(), f.sum(), fi[0],\n"
    "                     mn[0], mx[0]);\n"
    "  endfunction\n"
    "  function string sz();\n"
    "    return $sformatf(\"%0d %0d %0d %0d %0d %0d %0d %h\", dyn.size(),\n"
    "                     q.size(), q[2], aa.num(), aa[2], $size(arr),\n"
    "                     $size(dyn), two[1][0]);\n"
    "  endfunction\n"
    "  function int fe();\n"
    "    int s = 0;\n"
    "    foreach (arr[i]) s += arr[i] * (i + 1);\n"
    "    return s;\n"
    "  endfunction\n"
    "  function string so();\n"
    "    arr.sort();\n"
    "    dyn.rsort();\n"
    "    return $sformatf(\"%0d %0d %0d %0d %0d\", arr[0], arr[1], arr[2],\n"
    "                     dyn[0], dyn[1]);\n"
    "  endfunction\n"
    "endclass\n";

std::string ArrayPropertyRun(const std::string& outer) {
  return "  " + outer +
         "A a;\n"
         "  initial begin\n"
         "    a = new;\n"
         "    a.w();\n"
         "    $display(\"red %s\", a.red());\n"
         "    $display(\"sz %s\", a.sz());\n"
         "    $display(\"fe %0d\", a.fe());\n"
         "    $display(\"so %s\", a.so());\n"
         "    $display(\"outer %0d %0d %0d %0d %0d %h\", " +
         outer + "arr[0], " + outer + "arr.sum(), " + outer + "dyn.size(), " +
         outer + "q.size(), " + outer + "aa.num(), " + outer +
         "two[1][0]);\n"
         "  end\n";
}

TEST(ScopeRulesSim, AMethodsBareArrayPropertyIsItsOwnBesideAnOuterArray) {
  const std::string kArrays = kOuterArrays;
  const std::string kClass = kArrayPropertyClass;
  const std::vector<std::string> kSources = {
      "module m;\n" + kArrays + kClass + ArrayPropertyRun("") + "endmodule\n",
      kArrays + kClass + "module m;\n" + ArrayPropertyRun("") + "endmodule\n",
      "package pk;\n" + kArrays + kClass + "endpackage\nmodule m;\n" +
          ArrayPropertyRun("pk::") + "endmodule\n",
  };
  for (const std::string& source : kSources) {
    SCOPED_TRACE(source);
    SimFixture f;
    EXPECT_EQ(RunCapture(source, f),
              "red 15 10 45 2 14 2 1 7\nsz 2 3 2 1 8 3 2 66\nfe 34\n"
              "so 1 5 9 7 3\n"
              "outer 100 600 5 6 3 03\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

constexpr const char* kLocalArrayClass =
    "  class A;\n"
    "    int arr [3];\n"
    "    int dyn [];\n"
    "    function void init(); arr = '{5, 1, 9}; dyn = new[2]; endfunction\n"
    "    function string fdyn(int dyn []);\n"
    "      return $sformatf(\"%0d %0d\", dyn.size(), dyn[1]);\n"
    "    endfunction\n"
    "    function string ldyn();\n"
    "      int dyn [] = new[7];\n"
    "      dyn[1] = 3;\n"
    "      return $sformatf(\"%0d %0d\", dyn.size(), dyn[1]);\n"
    "    endfunction\n"
    "    function int lret(); int dyn []; dyn = new[6]; return dyn.size();\n"
    "    endfunction\n"
    "    function int own(); return arr.sum() + dyn.size(); endfunction\n";

TEST(ScopeRulesSim, AMethodsFormalOrLocalArrayIsNotItsPropertyOfTheName) {
  const std::string kClass = kLocalArrayClass;
  const std::string kRun =
      "  A a;\n"
      "  initial begin\n"
      "    int d [];\n"
      "    d = new[4]; d[1] = 11;\n"
      "    a = new;\n"
      "    a.init();\n";
  const std::vector<std::pair<std::string, std::string>> kCases = {
      {"module m;\n" + kClass + "  endclass\n" + kRun +
           "    $display(\"%s | %s | %0d | %0d\", a.fdyn(d), a.ldyn(), "
           "a.lret(),\n"
           "             a.own());\n"
           "  end\n"
           "endmodule\n",
       "4 11 | 7 3 | 6 | 17\n"},
      {"module m;\n"
       "  int arr [3] = '{100, 200, 300};\n"
       "  int dyn [] = '{1, 2, 3, 4, 5};\n"
       "  function automatic int msum(); return arr.sum() + dyn.size();\n"
       "  endfunction\n" +
           kClass +
           "    function int csum(); return msum(); endfunction\n"
           "  endclass\n" +
           kRun +
           "    $display(\"%s | %s | %0d | %0d | %0d | %0d\", a.fdyn(d), "
           "a.ldyn(),\n"
           "             a.lret(), a.own(), a.csum(), msum());\n"
           "  end\n"
           "endmodule\n",
       "4 11 | 7 3 | 6 | 17 | 605 | 605\n"},
  };
  for (const auto& [kSource, kExpected] : kCases) {
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), kExpected);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(ScopeRulesSim,
     StaticAndResizedArrayPropertiesAreTheClasssBesideModuleItems) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  int sarr [3] = '{100, 200, 300};\n"
          "  int sdyn [] = '{1, 2, 3, 4, 5};\n"
          "  int dyn [] = '{1, 2, 3, 4, 5};\n"
          "  int q;\n"
          "  class A;\n"
          "    static int sarr [3];\n"
          "    static int sdyn [];\n"
          "    int dyn [];\n"
          "    int q [$];\n"
          "    function new(); dyn = new[2]; q.push_back(4); endfunction\n"
          "    static function string sw();\n"
          "      sarr = '{5, 1, 9}; sdyn = new[2]; sdyn[1] = 4;\n"
          "      return $sformatf(\"%0d %0d %0d %0d\", sarr[1], sarr.sum(),\n"
          "                       sdyn.size(), sdyn[1]);\n"
          "    endfunction\n"
          "    function string ir();\n"
          "      return $sformatf(\"%0d %0d %0d\", sarr.sum(), sdyn.size(),\n"
          "                       dyn.size());\n"
          "    endfunction\n"
          "    task t(); q.push_back(6); endtask\n"
          "  endclass\n"
          "  A a;\n"
          "  initial begin\n"
          "    $display(\"static %s\", A::sw());\n"
          "    a = new;\n"
          "    a.t();\n"
          "    $display(\"inst %s %0d %0d\", a.ir(), a.q.size(), a.q[1]);\n"
          "    $display(\"module %0d %0d %0d %0d\", sarr.sum(), sdyn.size(),\n"
          "             dyn.size(), q);\n"
          "  end\n"
          "endmodule\n",
          f),
      "static 1 15 2 4\ninst 15 2 2 2 6\nmodule 600 5 5 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ScopeRulesSim,
     AQueueOrAssociativePropertyIsTheClasssBesideAModuleItemOfTheName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  class Q;\n"
                       "    int n;\n"
                       "    function void push_back(int v); n = v; "
                       "endfunction\n"
                       "  endclass\n"
                       "  Q q;\n"
                       "  int aa [int] = '{1:1, 7:7, 9:9};\n"
                       "  class A;\n"
                       "    int q [$];\n"
                       "    int aa [int];\n"
                       "    function new(); q.push_back(4); aa[2] = 8; "
                       "endfunction\n"
                       "    task t(); q.push_back(6); endtask\n"
                       "    function string s();\n"
                       "      return $sformatf(\"%0d %0d %0d %0d\", "
                       "q.size(), q[1],\n"
                       "                       aa.size(), aa.num());\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  A a;\n"
                       "  initial begin\n"
                       "    q = new;\n"
                       "    a = new;\n"
                       "    a.t();\n"
                       "    $display(\"%s | %0d %0d\", a.s(), q.n, "
                       "aa.size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 6 1 1 | 0 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ScopeRulesSim, ABlocksCovergroupBuiltInANestedBlockReadsItsOwnBlock) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] v;\n"
                       "  if (1) begin : g\n"
                       "    bit [1:0] v;\n"
                       "    covergroup cg;\n"
                       "      coverpoint v { bins a = {1}; bins b = {2}; }\n"
                       "    endgroup\n"
                       "    if (1) begin : h\n"
                       "      bit [1:0] v;\n"
                       "      cg c = new;\n"
                       "    end\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 v = 1; g.h.v = 1; g.h.c.sample();\n"
                       "    $write(\"%0.2f \", g.h.c.get_inst_coverage());\n"
                       "    g.v = 1; g.h.c.sample();\n"
                       "    $write(\"%0.2f \", g.h.c.get_inst_coverage());\n"
                       "    v = 2; g.h.v = 2; g.h.c.sample();\n"
                       "    $display(\"%0.2f\", g.h.c.get_inst_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0.00 50.00 50.00\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

constexpr std::string_view kClassConstants[] = {
    "  typedef enum { A, B, C, L } e;\n",
    "  enum { A, B, C, L } p;\n",
};

struct ClassPlace {
  std::string_view open;
  std::string_view close;
  std::string_view name;
};

constexpr ClassPlace kPlacesWithAnOuterName[] = {
    {"int L = 7;\n", "module m;\n", "K"},
    {"parameter int L = 7;\n", "module m;\n", "K"},
    {"module m;\n  int L = 7;\n", "", "K"},
    {"module m;\n  localparam int L = 7;\n", "", "K"},
    {"package q;\n  int L = 7;\n", "endpackage\nmodule m;\n", "q::K"},
};

TEST(ScopeRulesSim, AMethodReadsItsClassesEnumerationConstant) {
  for (const ClassPlace& place : kPlacesWithAnOuterName) {
    for (std::string_view constants : kClassConstants) {
      std::string design(place.open);
      design.append("class K;\n")
          .append(constants)
          .append(
              "  int held = L;\n"
              "  int built;\n"
              "  function new(); built = L; endfunction\n"
              "  function int get(); return L; endfunction\n"
              "  static function int sget(); return L; endfunction\n"
              "  function int own(); int L = 5; return L; endfunction\n"
              "endclass\n")
          .append(place.close)
          .append("  ")
          .append(place.name)
          .append(
              " k = new;\n"
              "  initial $display(\"%0d %0d %0d %0d %0d\", k.held, k.built,\n"
              "                   k.get(), k.sget(), k.own());\n"
              "endmodule\n");
      SCOPED_TRACE(design);
      SimFixture f;
      EXPECT_EQ(RunCapture(design, f), "3 3 3 3 5\n");
    }
  }
}

TEST(ScopeRulesSim, AMethodReadsAConstantItsClassInheritsOrSpecializes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("int L = 7, M = 8, N = 9;\n"
                       "class B; typedef enum { L = 3 } e; endclass\n"
                       "class D extends B;\n"
                       "  function int get(); return L; endfunction\n"
                       "  function int outer(); return N; endfunction\n"
                       "endclass\n"
                       "class S #(int P = 1);\n"
                       "  typedef enum { M = P } e;\n"
                       "  function int get(); return M; endfunction\n"
                       "endclass\n"
                       "module m;\n"
                       "  D d = new;\n"
                       "  S s = new;\n"
                       "  S #(5) s5 = new;\n"
                       "  initial $display(\"%0d %0d %0d %0d\", d.get(),\n"
                       "                   d.outer(), s.get(), s5.get());\n"
                       "endmodule\n",
                       f),
            "3 9 1 5\n");
}

TEST(ScopeRulesSim, AMemberOfTheSameNameHidesAConstantDeclaredFurtherOut) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class B;\n"
                       "  typedef enum { L = 3, M, N } e;\n"
                       "endclass\n"
                       "class D extends B;\n"
                       "  int L = 15;\n"
                       "  static int M = 16;\n"
                       "  function int N(); return 17; endfunction\n"
                       "  function int l(); return L; endfunction\n"
                       "  function int m(); return M; endfunction\n"
                       "  function int n(); return N; endfunction\n"
                       "endclass\n"
                       "class O;\n"
                       "  static int L = 8;\n"
                       "  class I;\n"
                       "    typedef enum { L = 2 } e;\n"
                       "    function int get(); return L; endfunction\n"
                       "  endclass\n"
                       "endclass\n"
                       "module m;\n"
                       "  D d = new;\n"
                       "  O::I i = new;\n"
                       "  initial $display(\"%0d %0d %0d %0d\", d.l(), d.m(),\n"
                       "                   d.n(), i.get());\n"
                       "endmodule\n",
                       f),
            "15 16 17 2\n");
}

TEST(ScopeRulesSim, ANestedClassesMethodReadsTheContainingClassesConstant) {
  for (std::string_view outer : {"", "int L = 7;\n"}) {
    std::string design(outer);
    design.append(
        "class O;\n"
        "  typedef enum { A, B, C, L } e;\n"
        "  class I;\n"
        "    int A = 6;\n"
        "    function int get(); return L; endfunction\n"
        "    function int own(); return A; endfunction\n"
        "  endclass\n"
        "endclass\n"
        "module m;\n"
        "  O::I i = new;\n"
        "  initial $display(\"%0d %0d\", i.get(), i.own());\n"
        "endmodule\n");
    SCOPED_TRACE(design);
    SimFixture f;
    EXPECT_EQ(RunCapture(design, f), "3 6\n");
  }
}

TEST(ScopeRulesSim, AModulesOwnNameHidesTheUnitsEnumerationConstant) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef enum { P = 1, H, W, V, F } u_t;\n"
                 "module sub #(parameter int H = 20) (input wire [7:0] W);\n"
                 "  localparam int P = 10;\n"
                 "  int V = 40;\n"
                 "  function int F(); return 50; endfunction\n"
                 "  u_t u = u_t'(1);\n"
                 "  initial #(H) begin\n"
                 "    $display(\"%0d %0d %0d %0d %0d\", P, H, W, V, F());\n"
                 "    $display(\"%0d %s %0d\", u.next(), u.name(), $unit::W);\n"
                 "  end\n"
                 "endmodule\n"
                 "module top;\n"
                 "  wire [7:0] w = 30;\n"
                 "  sub s(w);\n"
                 "  sub #(21) s2(w);\n"
                 "endmodule\n",
                 f),
      "10 20 30 40 50\n2 P 3\n10 21 30 40 50\n2 P 3\n");
}

TEST(ScopeRulesSim, AnEnclosingModulesNameHidesTheUnitsConstant) {
  SimFixture f;
  EXPECT_EQ(RunCapture("enum { B = 4, C, D } e;\n"
                       "module top;\n"
                       "  localparam int B = 9;\n"
                       "  int C = 8;\n"
                       "  module inner;\n"
                       "    initial #1 $display(\"%0d %0d %0d\", B, C, D);\n"
                       "  endmodule\n"
                       "  inner i();\n"
                       "endmodule\n",
                       f),
            "9 8 6\n");
}

TEST(ScopeRulesSim, ABlocksEnumerationReadsTheModulesConstantNotTheUnits) {
  SimFixture f;
  EXPECT_EQ(RunCapture("enum { A = 3, B } e;\n"
                       "module top;\n"
                       "  localparam int B = 9;\n"
                       "  initial begin\n"
                       "    enum { X = B, Y } k;\n"
                       "    $display(\"%0d %0d\", X, Y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "9 10\n");
}

TEST(ScopeRulesSim, ASelectWritesThePropertyThatHidesAModuleVariable) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  class C;\n"
          "    int a[3];\n"
          "    bit [7:0] w;\n"
          "    static int s[3];\n"
          "    static bit [7:0] v;\n"
          "    function void own(); a[1] += 5; w[1] = 1; w[7:4] = 4'ha;\n"
          "    endfunction\n"
          "    static function void shared();\n"
          "      s[1] = 6; s[2] += 3; v[1] = 1; v[7:4] = 4'hc;\n"
          "    endfunction\n"
          "    function int local_();\n"
          "      int a[3];\n"
          "      a[1] = 40;\n"
          "      a[1] += 2;\n"
          "      return a[1];\n"
          "    endfunction\n"
          "  endclass\n"
          "  int a[3], s[3];\n"
          "  bit w[8];\n"
          "  bit [0:7] v;\n"
          "  C o = new;\n"
          "  initial begin\n"
          "    o.own();\n"
          "    C::shared();\n"
          "    $display(\"%0d %h %0d %0d %h\", o.a[1], o.w, C::s[1], C::s[2],\n"
          "             C::v);\n"
          "    $display(\"%0d %0d %0d %b %b %h\", a[1], s[1], s[2], w[1], "
          "w[4],\n"
          "             v);\n"
          "    $display(\"%0d %0d\", o.local_(), o.a[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "5 a2 6 3 c2\n0 0 0 0 0 00\n42 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ScopeRulesSim, AMethodsLocalArrayLeavesTheModulesArrayAlone) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  class C;\n"
                       "    function int own();\n"
                       "      int a[3];\n"
                       "      a[1] = 40;\n"
                       "      a[1] += 2;\n"
                       "      return a[1];\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  int a[3] = '{1, 2, 3};\n"
                       "  C o = new;\n"
                       "  initial begin\n"
                       "    $display(\"%0d\", o.own());\n"
                       "    $display(\"%0d %0d\", a[1], a.sum());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "42\n2 6\n");
}

TEST(ScopeRulesSim, ASelectReadsThePropertyThatHidesAModuleVariable) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  class C;\n"
          "    static logic [7:0] two[2][2];\n"
          "    bit [1:0][7:0] p;\n"
          "    bit [7:0] v;\n"
          "    static function logic [7:0] shared();\n"
          "      two[1][0] = 8'h66;\n"
          "      return two[1][0];\n"
          "    endfunction\n"
          "    function string own();\n"
          "      p = 16'h0180; v = 8'h82;\n"
          "      return $sformatf(\"%b %b %b %h\", p[1][0], p[0][0], v[1],\n"
          "                       v[7:4]);\n"
          "    endfunction\n"
          "  endclass\n"
          "  logic [7:0] two[2][2];\n"
          "  bit p[2][2];\n"
          "  bit [0:7] v;\n"
          "  C o = new;\n"
          "  initial begin\n"
          "    two[1][0] = 8'h03;\n"
          "    p[0][0] = 1;\n"
          "    v = 8'h0f;\n"
          "    $display(\"%h %s\", C::shared(), o.own());\n"
          "    $display(\"%h %b %b %h\", two[1][0], p[1][0], p[0][0], v);\n"
          "  end\n"
          "endmodule\n",
          f),
      "66 1 0 1 8\n03 0 1 0f\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ScopeRulesSim, ANonblockingNestedSelectWritesThePropertyItNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  class C;\n"
                 "    logic [7:0] two[2][2];\n"
                 "    bit [1:0][7:0] p;\n"
                 "    task run(); two[1][0] <= 8'h77; p[1][0] <= 1; endtask\n"
                 "  endclass\n"
                 "  logic [7:0] two[2][2];\n"
                 "  C o = new;\n"
                 "  initial begin\n"
                 "    two[1][0] = 8'h03;\n"
                 "    o.run();\n"
                 "    #1 $display(\"%h %h %h\", o.two[1][0], o.p, two[1][0]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "77 0100 03\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ScopeRulesSim, AStructureInAQueuePropertyIsNotTheModulesOfTheName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  typedef struct { int d[$]; } S;\n"
                 "  class C;\n"
                 "    S q[$];\n"
                 "    function void run();\n"
                 "      S e;\n"
                 "      q.push_back(e);\n"
                 "      q[0].d.push_back(7);\n"
                 "    endfunction\n"
                 "    function int count(); return q[0].d.size(); endfunction\n"
                 "  endclass\n"
                 "  S q[2];\n"
                 "  C o = new;\n"
                 "  initial begin\n"
                 "    o.run();\n"
                 "    $display(\"%0d %0d\", o.count(), q[0].d.size());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ScopeRulesSim, AClassParameterHidesARealParameterOfTheModule) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  localparam real R = 1.5;\n"
                 "  class C #(int R = 3);\n"
                 "    localparam real H = R / 4.0;\n"
                 "  endclass\n"
                 "  class D #(int R = 2);\n"
                 "    localparam real H = R / 4.0;\n"
                 "  endclass\n"
                 "  initial $display(\"%0.3f %0.3f\", C#()::H, D#()::H);\n"
                 "endmodule\n",
                 f),
      "0.750 0.500\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(ScopeRulesSim, AnEnumerationConstantHidesARealParameterOfTheModule) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  localparam real R = 1.5;\n"
                 "  if (1) begin : b\n"
                 "    enum int {R = 3} e;\n"
                 "    localparam real H = R / 4.0;\n"
                 "  end\n"
                 "  if (1) begin : c\n"
                 "    enum int {R = 2} e;\n"
                 "    localparam real H = R / 4.0;\n"
                 "  end\n"
                 "  if (1) begin : d\n"
                 "    typedef enum int {Q, R} e_t;\n"
                 "    localparam real H = R / 4.0;\n"
                 "  end\n"
                 "  initial $display(\"%0.3f %0.3f %0.3f\", b.H, c.H, d.H);\n"
                 "endmodule\n",
                 f),
      "0.750 0.500 0.250\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(ScopeRulesSim, AConstantFunctionsLocalHidesARealParameterOfTheModule) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  localparam real R = 1.5;\n"
                       "  function automatic real held();\n"
                       "    int R;\n"
                       "    R = 3;\n"
                       "    return R / 4.0;\n"
                       "  endfunction\n"
                       "  function automatic real looped();\n"
                       "    real sum;\n"
                       "    sum = 0.0;\n"
                       "    for (int R = 1; R < 4; R++) sum = sum + R / 4.0;\n"
                       "    return sum;\n"
                       "  endfunction\n"
                       "  function automatic real given(int R);\n"
                       "    return R / 4.0;\n"
                       "  endfunction\n"
                       "  localparam real A = held();\n"
                       "  localparam real B = looped();\n"
                       "  localparam real C = given(2);\n"
                       "  initial $display(\"%0.3f %0.3f %0.3f\", A, B, C);\n"
                       "endmodule\n",
                       f),
            "0.750 1.500 0.500\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(HiddenPropertyName, ACoverReadsTheVariableThatHidesAProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk;\n"
                 "  property pe; 0; endproperty\n"
                 "endpackage\n"
                 "property up; 0; endproperty\n"
                 "module top;\n"
                 "  import pk::*;\n"
                 "  bit clk;\n"
                 "  bit pe = 1;\n"
                 "  bit up = 1;\n"
                 "  int imported, unit, procedural, instance_count;\n"
                 "  cover property (@(posedge clk) pe) imported++;\n"
                 "  cover property (@(posedge clk) up) unit++;\n"
                 "  cover property (@(posedge clk) pk::pe) instance_count++;\n"
                 "  initial cover property (@(posedge clk) pe) procedural++;\n"
                 "  initial begin\n"
                 "    #5 clk = 1;\n"
                 "    #5 $display(\"%0d %0d %0d %0d\", imported, unit, "
                 "procedural, instance_count);\n"
                 "    $finish(0);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1 1 0\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(HiddenSequenceName, ACoverReadsTheVariableThatHidesASequence) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  sequence e; 0; endsequence\n"
                       "endpackage\n"
                       "module top;\n"
                       "  import pk::*;\n"
                       "  bit clk;\n"
                       "  bit e = 1;\n"
                       "  int in_module, in_body, in_block, instance_count;\n"
                       "  sequence w; 0; endsequence\n"
                       "  property reads_e; @(posedge clk) e; endproperty\n"
                       "  cover property (@(posedge clk) e) in_module++;\n"
                       "  cover property (reads_e) in_body++;\n"
                       "  cover property (@(posedge clk) w) instance_count++;\n"
                       "  if (1) begin : g\n"
                       "    bit w = 1;\n"
                       "    cover property (@(posedge clk) w) in_block++;\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #5 clk = 1;\n"
                       "    #5 $display(\"%0d %0d %0d %0d\", in_module, "
                       "in_body, in_block, instance_count);\n"
                       "    $finish(0);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1 1 0\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(UnnamedExpression, ACoverOfOneRunsNoDeclaredProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  bit clk, other;\n"
          "  bit a = 1, b = 1;\n"
          "  int operators, literal, system_call, clocked, in_block, "
          "clocked_in_block;\n"
          "  property never; @(posedge other) 0; endproperty\n"
          "  initial cover property (@(posedge clk) a && b) operators++;\n"
          "  initial cover property (@(posedge clk) 1) literal++;\n"
          "  initial cover property (@(posedge clk) $onehot(a)) "
          "system_call++;\n"
          "  always @(posedge clk) cover property (a && b) clocked++;\n"
          "  if (1) begin : g\n"
          "    sequence never_here; @(posedge other) 0; endsequence\n"
          "    initial cover property (@(posedge clk) a && b) in_block++;\n"
          "    always @(posedge clk) cover property (a && b) "
          "clocked_in_block++;\n"
          "  end\n"
          "  initial begin\n"
          "    #5 clk = 1;\n"
          "    #5 $display(\"%0d %0d %0d\", operators, literal, system_call);\n"
          "    $display(\"%0d %0d %0d\", clocked, in_block, "
          "clocked_in_block);\n"
          "    $finish(0);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 1\n1 1 1\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

}  // namespace
