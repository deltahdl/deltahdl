#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_named_reads.h"

using namespace delta;

namespace {

TEST(AlwaysCombScopedCallSim, DeeperInstanceFunctionReadWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module leaf;\n"
                       "  int g;\n"
                       "  function int f(int x); return x + g; endfunction\n"
                       "endmodule\n"
                       "module mid;\n"
                       "  leaf t();\n"
                       "endmodule\n"
                       "module top;\n"
                       "  mid s();\n"
                       "  int a, y;\n"
                       "  always_comb y = s.t.f(a);\n"
                       "  initial begin\n"
                       "    #1 s.t.g = 5;\n"
                       "    #1 $display(\"y=%0d\", y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "y=5\n");
}

TEST(AlwaysCombScopedCallSim, TopRootedPathFunctionReadWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  int g;\n"
                       "  function int f(int x); return x + g; endfunction\n"
                       "endmodule\n"
                       "module top;\n"
                       "  sub s();\n"
                       "  int a, y;\n"
                       "  always_comb y = top.s.f(a);\n"
                       "  initial begin\n"
                       "    #1 s.g = 5;\n"
                       "    #1 $display(\"y=%0d\", y);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "y=5\n");
}

TEST(AlwaysCombScopedCallSim, ClassStaticMethodModuleReadWakes) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  int ext;\n"
          "  class C;\n"
          "    static function int f(int x); return x + ext; endfunction\n"
          "  endclass\n"
          "  int a, y;\n"
          "  always_comb y = C::f(a);\n"
          "  initial begin\n"
          "    #1 ext = 5;\n"
          "    #1 $display(\"y=%0d\", y);\n"
          "  end\n"
          "endmodule\n",
          f),
      "y=5\n");
}

TEST(AlwaysCombScopedCallSim, PackageClassStaticMethodReadWakes) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  class C;\n"
                 "    static int g;\n"
                 "    static function int f(int x); return x + g; endfunction\n"
                 "  endclass\n"
                 "endpackage\n"
                 "module t;\n"
                 "  int a, y;\n"
                 "  always_comb y = p::C::f(a);\n"
                 "  initial begin\n"
                 "    #1 p::C::g = 5;\n"
                 "    #1 $display(\"y=%0d\", y);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "y=5\n");
}

TEST(AlwaysCombMethodObjectSim, AChangeOfAnObjectRunsItsMethodsAgain) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  string ps = \"a\";\n"
                 "endpackage\n"
                 "module t;\n"
                 "  typedef enum {A, B, C} e;\n"
                 "  e v = A, x, l;\n"
                 "  string s = \"ab\";\n"
                 "  int q[$];\n"
                 "  int n, f, w, g;\n"
                 "  function int len(); return s.len(); endfunction\n"
                 "  always_comb x = v.next();\n"
                 "  always_latch if (n > 0) l = v.prev();\n"
                 "  always_comb n = q.size() + 1;\n"
                 "  always_comb f = len();\n"
                 "  always_comb w = p::ps.len();\n"
                 "  initial begin\n"
                 "    #1 $display(\"%s %s %0d %0d %0d\", x.name(), l.name(), "
                 "n, f, w);\n"
                 "    v = B; s = \"abc\"; q.push_back(4); p::ps = \"abcd\";\n"
                 "    #1 $display(\"%s %s %0d %0d %0d\", x.name(), l.name(), "
                 "n, f, w);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "B C 1 2 1\nC A 2 3 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombMethodObjectSim, AChangeOfASlicesRightBoundRunsItAgain) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int q[$] = '{1, 2, 3};\n"
                       "  int r[$];\n"
                       "  int hi = 0;\n"
                       "  always_comb r = q[0:hi];\n"
                       "  initial begin\n"
                       "    #1 $display(\"%0d\", r.size());\n"
                       "    hi = 2;\n"
                       "    #1 $display(\"%0d\", r.size());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombMethodObjectSim,
     AClassObjectIsLeftOutAndItsMethodsArgumentIsNot) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class K;\n"
          "    int held;\n"
          "    function new(int v); held = v; endfunction\n"
          "    function int next(int step); return held + step; endfunction\n"
          "  endclass\n"
          "  K h = new(10);\n"
          "  int a = 0, y;\n"
          "  always_comb y = h.next(a);\n"
          "  initial begin\n"
          "    #1 h = new(20);\n"
          "    #1 $display(\"%0d\", y);\n"
          "    a = 1;\n"
          "    #1 $display(\"%0d\", y);\n"
          "  end\n"
          "endmodule\n",
          f),
      "10\n21\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombNamedReadSim, OnlyTheNamedObjectWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const NamedRead& named : kNamedReads) {
      ExpectRunsAt(procedure, named, "0\n2\n");
    }
  }
}

TEST(AlwaysCombNamedReadSim, ASelectedInstancesSignalReadByAFunctionWakes) {
  for (const char* index : {"1", "P", "P - 0"}) {
    const std::string kDeclarations =
        "localparam int P = 1; leaf u[2](); logic v = 0;"
        " function logic inner(); return u[" +
        std::string(index) +
        "].v; endfunction function logic f(); return inner(); endfunction";
    ExpectRunsAt("always_comb",
                 {.declarations = kDeclarations.c_str(),
                  .read = "f()",
                  .unrelated = "v = 1; u[0].v = 1",
                  .related = "u[1].v = 1"},
                 "0\n2\n");
  }
}

TEST(AlwaysCombNamedReadSim, AVariableNamedLikeAPropertyDoesNotWake) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class K;\n"
                       "    int held = 3;\n"
                       "  endclass\n"
                       "  K h = new;\n"
                       "  int held = 0;\n"
                       "  int y;\n"
                       "  always_comb begin\n"
                       "    y = h.held;\n"
                       "    $display(\"%0d at %0t\", y, $time);\n"
                       "  end\n"
                       "  initial #1 held = 1;\n"
                       "endmodule\n",
                       f),
            "3 at 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombNamedReadSim, AClockvarWakesOnlyWhenItsSampleChanges) {
  for (const char* procedure : {"always_comb", "always @*"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture("module t;\n"
                         "  bit clk = 0;\n"
                         "  logic a = 0, y;\n"
                         "  clocking cb @(posedge clk);\n"
                         "    input a;\n"
                         "  endclocking\n"
                         "  " +
                             std::string(procedure) +
                             " begin\n"
                             "    y = cb.a;\n"
                             "    if ($time > 10) $display(\"%0t\", $time);\n"
                             "  end\n"
                             "  always #5 clk = ~clk;\n"
                             "  initial begin\n"
                             "    #12 a = 1;\n"
                             "    #30 $finish;\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "15\n$finish at time 42\n")
        << procedure;
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(AlwaysCombNamedReadSim, AStaticArraysElementWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture("module t;\n"
                         "  class C;\n"
                         "    static int a[2];\n"
                         "  endclass\n"
                         "  int y;\n"
                         "  " +
                             std::string(procedure) +
                             " y = C::a[1] + 1;\n"
                             "  initial begin\n"
                             "    #1 C::a[1] = 4;\n"
                             "    #1 $display(\"%0d\", y);\n"
                             "  end\n"
                             "endmodule\n",
                         f),
              "5\n")
        << procedure;
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

constexpr NamedRead kPartReads[] = {
    {"struct packed { logic a; logic b; } s = 0;", "s.a", "s.b = 1", "s.a = 1"},
    {"struct { logic a; logic b; } s;", "s.a", "s.b = 1", "s.a = 1"},
    {"logic [7:0] v = 0;", "v[1]", "v[0] = 1", "v[1] = 1"},
    {"logic [0:7] v = 0;", "v[2:3]", "v[1] = 1; v[4] = 1", "v[2] = 1"},
    {"logic [7:0] v = 0;", "v[3:2]", "v[7:4] = 9; v[1:0] = 3", "v[2] = 1"},
    {"logic [7:0] v = 0;", "v[2+:2]", "v[1] = 1; v[4] = 1", "v[3] = 1"},
    {"logic [7:0] v = 0;", "v[3-:2]", "v[1] = 1; v[4] = 1", "v[2] = 1"},
    {"localparam int P = 1; logic [7:0] v = 0;", "v[P]", "v[0] = 1",
     "v[1] = 1"},
    {"logic [1:0][3:0] n = 0;", "n[1][2]", "n[0][2] = 1; n[1][0] = 1",
     "n[1][2] = 1"},
    {"int a[3];", "a[1]", "a[0] = 1; a[2] = 1", "a[1] = 1"},
    {"int a[-1:1];", "a[-1]", "a[0] = 1; a[1] = 1", "a[-1] = 1"},
    {"int m[2][2];", "m[1][0]", "m[0][0] = 1; m[1][1] = 1", "m[1][0] = 1"},
    {"struct packed { logic [3:0] f; logic g; } e[2];", "e[1].f[2]",
     "e[0].f[2] = 1; e[1].g = 1; e[1].f[0] = 1", "e[1].f[2] = 1"},
    {"int q[$] = '{0, 0};", "q[1]", "q[0] = 1; q.push_back(2)", "q[1] = 1"},
    {"int d[] = '{0, 0};", "d[1]", "d[0] = 1", "d[1] = 1"},
    {"int aa[int];", "aa[3]", "aa[2] = 1; aa[3] = 0; aa.delete(2)",
     "aa[3] = 1"},
    {"int aa[int] = '{3: 5};", "aa[3]", "aa[2] = 1", "aa.delete(3)"},
    {"int aa[int];", "aa[-1]", "aa[1] = 1", "aa[-1] = 1"},
    {"int aa[*];", "aa[1]", "aa[2] = 1", "aa[1] = 1"},
    {"int aa[string];", "aa[\"k\"]", "aa[\"j\"] = 1", "aa[\"k\"] = 1"},
    {"localparam string K = \"a long key\"; int aa[string];", "aa[K]",
     "aa[\"a wide key\"] = 1", "aa[\"a long key\"] = 1"},
    {"struct packed { logic [3:0] f; logic g; } aa[int];", "aa[1].f[2]",
     "aa[2].f[2] = 1; aa[1].g = 1", "aa[1].f[2] = 1"},
    {"if (1) begin : g logic [1:0] v = 0; end", "g.v[1]", "g.v[0] = 1",
     "g.v[1] = 1"},
    {"logic [7:0] v = 0; function logic f(); return v[1]; endfunction", "f()",
     "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0;"
     " function logic f(); localparam int P = 1; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0;"
     " function logic f(); localparam integer P = 1; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0;"
     " function logic f(); localparam P = 1; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"int aa[string];", "aa[\"a\\\\n\"]", "aa[\"a\\n\"] = 1",
     "aa[\"a\\\\n\"] = 1"},
    {"int aa[string];", "aa[\"a\\\"b\"]", "aa[\"ab\"] = 1",
     "aa[\"a\\\"b\"] = 1"},
    {"struct { int k; int d[]; } e[2];", "e[1].d[0]", "e[0].k = 1",
     "e[1].d = '{1}"},
    {"logic [7:0] v = 0; int q[$] = '{1, 2};",
     "v[1] + q.sum with (q.sum with (item))", "v[0] = 1", "v[1] = 1"}};

TEST(AlwaysCombPartReadSim, OnlyThePartItReadsWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const NamedRead& named : kPartReads) {
      ExpectRunsAt(procedure, named, "0\n2\n");
    }
  }
}

constexpr NamedRead kEntryAndEventReads[] = {
    {"int aa[bit [99:0]]; logic z = 0;", "aa[100'h1_0000_0000_0000_0005]",
     "z = 1", "aa[100'h1_0000_0000_0000_0005] = 1"},
    {"int q[$][$]; logic z = 0;", "q[0][0]", "z = 1", "q.push_back('{1})"},
    {"int aa[int][int]; logic z = 0;", "aa[1][2]", "z = 1", "aa[1][2] = 1"},
    {"event e; event q[$]; logic z = 0;", "q[0] == null", "z = 1",
     "q.push_back(e)"},
    {"event e; class C; static event q[$]; endclass logic z = 0;",
     "C::q[0] == null", "z = 1", "C::q.push_back(e)"},
    {"struct { int k; int d[]; } s; logic z = 0;", "s.d[0]", "z = 1",
     "s.d = '{1}"}};

TEST(AlwaysCombPartReadSim, AnEntryOrElementOfAWholeWatchedArrayWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const NamedRead& named : kEntryAndEventReads) {
      ExpectRunsAt(procedure, named, "0\n2\n");
    }
  }
}

constexpr NamedRead kFunctionConstantReads[] = {
    {"logic [7:0] v = 0; logic z = 0;"
     " function logic f(); localparam byte P = 1; return v[P]; endfunction",
     "f()", "z = 1", "v[1] = 1"},
    {"logic [7:0] v = 0; logic z = 0;"
     " function logic f(); localparam [3:0] P = 1; return v[P]; endfunction",
     "f()", "z = 1", "v[1] = 1"},
    {"logic [7:0] v = 0; logic z = 0; function logic f();"
     " localparam int P = -64'sd4294967295; return v[P]; endfunction",
     "f()", "z = 1", "v[1] = 1"},
    {"logic [7:0] v = 0; logic z = 0; function logic f();"
     " localparam int P = 1; begin int P; end return v[P]; endfunction",
     "f()", "z = 1", "v[1] = 1"},
    {"localparam int P = 1; logic [7:0] v = 0; logic z = 0;"
     " function logic f(); localparam int P = 1; return v[P]; endfunction",
     "f()", "z = 1", "v[1] = 1"},
    {"logic [7:0] v = 0; logic z = 0;"
     " function logic f(); localparam real R = 1.5; return v[1]; endfunction",
     "f()", "z = 1", "v[1] = 1"}};

TEST(AlwaysCombPartReadSim, APartAFunctionSelectsByItsOwnConstantWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const NamedRead& named : kFunctionConstantReads) {
      ExpectRunsAt(procedure, named, "0\n2\n");
    }
  }
}

constexpr NamedRead kFunctionConstantsOfTheirTypes[] = {
    {"logic [7:0] v = 0;"
     " function logic f(); localparam byte P = 1; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0; function logic f();"
     " localparam shortint P = 65537; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0;"
     " function logic f(); localparam longint P = 1; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0;"
     " function logic f(); localparam [3:0] P = 17; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0; function logic f();"
     " localparam bit [3:0] P = 17; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0; function logic f();"
     " localparam int P = 64'sd4294967297; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0; function logic f();"
     " localparam int P = -64'sd4294967295; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0;"
     " function logic f(); localparam P = 1; return v[P]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0; function logic f();"
     " localparam byte P = 129; return v[P + 128]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0;"
     " function logic f(); localparam real R = 1; return v[1]; endfunction",
     "f()", "v[0] = 1", "v[1] = 1"}};

TEST(AlwaysCombPartReadSim, AFunctionConstantTakesItsDeclaredTypesValue) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const NamedRead& named : kFunctionConstantsOfTheirTypes) {
      ExpectRunsAt(procedure, named, "0\n2\n");
    }
  }
}

TEST(AlwaysCombPartReadSim, ALaterFunctionConstantFoldsPastOneSetFromAReal) {
  constexpr NamedRead kRead = {
      "logic [7:0] v = 0; function logic f(); localparam real R = 2.5;"
      " localparam int P = R; localparam int Q = 1; return v[Q]; endfunction",
      "f()", "v[0] = 1", "v[1] = 1"};
  for (const char* procedure : {"always_comb", "always_latch"}) {
    ExpectRunsAt(procedure, kRead, "0\n2\n");
  }
}

constexpr NamedRead kQueueHoldingReads[] = {
    {"int aa[int][$]; logic z = 0;", "aa[1][0]", "z = 1", "z = 0"},
    {"class C; static int aa[int][$]; endclass logic z = 0;", "C::aa[1][0]",
     "z = 1", "z = 0"},
    {"class C; static int fq[2][$]; endclass logic z = 0;", "C::fq[1][0]",
     "z = 1", "z = 0"},
    {"int fq[2][$]; logic z = 0;", "fq[1][0]", "z = 1", "z = 0"}};

TEST(AlwaysCombPartReadSim, AnUnreadChangeLeavesAReaderOfQueueEntriesAsleep) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const NamedRead& named : kQueueHoldingReads) {
      ExpectRunsAt(procedure, named, "0\n");
    }
  }
}

constexpr NamedRead kStaticStructReads[] = {
    {"class C; typedef struct { int k; int m; } S; static S s; endclass"
     " logic z = 0;",
     "C::s.k", "z = 1", "C::s.k = 1"},
    {"class C; typedef struct { int k; int d[]; } S; static S s; endclass"
     " logic z = 0;",
     "C::s.k", "z = 1", "C::s.k = 1"},
    {"class C; typedef struct { int k; int a[int]; } S; static S s; endclass"
     " logic z = 0;",
     "C::s.k", "z = 1", "C::s.k = 1"},
    {"class C; typedef struct { int k; string t; } S; static S s; endclass"
     " logic z = 0;",
     "C::s.k", "z = 1", "C::s.k = 1"},
    {"class C; typedef struct { int k; struct { int m; string t; } n; } S;"
     " static S s; endclass logic z = 0;",
     "C::s.k", "z = 1", "C::s.k = 1"}};

TEST(AlwaysCombPartReadSim, AMemberOfAStaticStructureWakesWhenItChanges) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const NamedRead& named : kStaticStructReads) {
      ExpectRunsAt(procedure, named, "0\n2\n");
    }
  }
}

constexpr NamedRead kStaticPartReads[] = {
    {"class C; static int a[3]; endclass", "C::a[1]",
     "C::a[0] = 1; C::a[2] = 1", "C::a[1] = 1"},
    {"class C; static int m[2][2]; endclass", "C::m[1][0]",
     "C::m[0][0] = 1; C::m[1][1] = 1", "C::m[1][0] = 1"},
    {"class C; static int m[2][2]; static int z; endclass int i = 1;",
     "C::m[1][i]", "C::z = 1", "C::m[1][1] = 1"},
    {"class C; static logic [3:0] a[2]; endclass", "C::a[1][3:2]",
     "C::a[0][2] = 1; C::a[1][1] = 1", "C::a[1][2] = 1"},
    {"class C; static int q[$] = '{0, 0}; endclass", "C::q[1]",
     "C::q[0] = 1; C::q.push_back(2)", "C::q[1] = 1"},
    {"class C; static int d[] = '{0, 0}; endclass", "C::d[1]", "C::d[0] = 1",
     "C::d[1] = 1"},
    {"class C; static int aa[int]; endclass class D extends C; endclass",
     "D::aa[3]", "C::aa[2] = 1; D::aa[3] = 0", "C::aa[3] = 1"},
    {"class C; static int aa[string]; endclass", "C::aa[\"k\"]",
     "C::aa[\"j\"] = 1", "C::aa[\"k\"] = 1"},
    {"class C; static string s[2]; endclass", "C::s[1] == \"bc\"",
     "C::s[0] = \"x\"", "C::s[1] = \"bc\""},
    {"class C; static string s[2] = '{\"a\", \"b\"}; endclass",
     "C::s[1] == \"bc\"", "C::s[0] = \"xy\"", "C::s[1] = \"bc\""},
    {"class C; static int a[2]; static function int f(); return a[1];"
     " endfunction endclass",
     "C::f()", "C::a[0] = 1", "C::a[1] = 1"},
    {"class C; static int a[2]; static int z; endclass int i = 1;", "C::a[i]",
     "C::z = 1", "C::a[1] = 1"}};

TEST(AlwaysCombPartReadSim, OnlyThePartOfAStaticPropertyItReadsWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const NamedRead& named : kStaticPartReads) {
      ExpectRunsAt(procedure, named, "0\n2\n");
    }
  }
}

constexpr NamedRead kWholeReads[] = {
    {"logic [7:0] v = 0; int i = 1;", "v[i]", "v[0] = 1", "v[1] = 1"},
    {"logic [7:0] v = 0;", "v + v[1]", "v[0] = 1", "v[1] = 1"},
    {"localparam int i = 0; logic [7:0] v = 0;"
     " function logic f(int i); return v[i]; endfunction",
     "f(1)", "v[3] = 1", "v[1] = 1"},
    {"int q[$];", "q.size()", "q.push_back(1)", "q.push_back(2)"},
    {"int aa[int]; int k = 3;", "aa[k]", "aa[2] = 1", "aa[3] = 1"},
    {"struct packed { logic [3:0] f; logic g; } e[2]; int i = 1;", "e[i].f",
     "e[0].g = 1", "e[1].f = 1"},
    {"int a[2];", "a.sum", "a[0] = 1", "a[1] = 1"},
    {"string s = \"ab\";", "s.len()", "s = \"cd\"", "s = \"efg\""}};

TEST(AlwaysCombPartReadSim, AnyChangeOfAWholeReadWakes) {
  for (const NamedRead& named : kWholeReads) {
    ExpectRunsAt("always_comb", named, "0\n1\n2\n");
  }
}

TEST(AlwaysCombPartReadSim, APackagesFunctionsPartWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  localparam int P = 1;\n"
                       "  logic [3:0] v = 0;\n"
                       "  function logic at();\n"
                       "    return v[P];\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module t;\n"
                       "  localparam int P = 0;\n"
                       "  logic y;\n"
                       "  always_comb begin\n"
                       "    y = pk::at();\n"
                       "    $display(\"%b at %0t\", y, $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 pk::v[0] = 1;\n"
                       "    #1 pk::v[1] = 1;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 at 0\n1 at 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AlwaysCombPartReadSim, OnlyTheRowItReadsWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int m[2][2];\n"
                       "  int r[2];\n"
                       "  always_comb begin\n"
                       "    r = m[1];\n"
                       "    $display(\"%0d %0d at %0t\", r[0], r[1], $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 m[0][1] = 3;\n"
                       "    #1 m[1][1] = 4;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0 0 at 0\n0 4 at 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct SliceRead {
  const char* declaration;
  const char* slice;
  const char* times;
};

constexpr SliceRead kSliceReads[] = {{.declaration = "int a[4];",
                                      .slice = "a[1:2]",
                                      .times = "0 0 at 0\n0 5 at 2\n"},
                                     {.declaration = "int a[4];",
                                      .slice = "a[1+:2]",
                                      .times = "0 0 at 0\n0 5 at 2\n"},
                                     {.declaration = "int a[4];",
                                      .slice = "a[2-:2]",
                                      .times = "0 0 at 0\n0 5 at 2\n"},
                                     {.declaration = "int a[3:0];",
                                      .slice = "a[2:1]",
                                      .times = "0 0 at 0\n5 0 at 2\n"}};

TEST(AlwaysCombPartReadSim, OnlyTheElementsOfASliceItReadsWake) {
  for (const SliceRead& read : kSliceReads) {
    const std::string kSource =
        std::string("module t;\n  ") + read.declaration +
        "\n  int r[2];\n  always_comb begin\n    r = " + read.slice +
        ";\n    $display(\"%0d %0d at %0t\", r[0], r[1], $time);\n  end\n"
        "  initial begin\n    #1 a[0] = 1; a[3] = 1;\n    #1 a[2] = 5;\n"
        "  end\nendmodule\n";
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), read.times) << kSource;
    EXPECT_FALSE(f.diag.HasErrors()) << kSource;
  }
}

TEST(AlwaysCombStaticReadSim, OnlyAChangeOfThePropertyItReadsWakes) {
  for (const char* procedure : {"always_comb", "always_latch"}) {
    for (const char* read : {"C::s", "D::s", "C::held()"}) {
      SimFixture f;
      EXPECT_EQ(RunCapture("module t;\n"
                           "  class C;\n"
                           "    static int s = 1;\n"
                           "    static int other = 1;\n"
                           "    static int q[$];\n"
                           "    static function int held();\n"
                           "      return s;\n"
                           "    endfunction\n"
                           "    function void put(int k);\n"
                           "      s = k;\n"
                           "    endfunction\n"
                           "  endclass\n"
                           "  class D extends C;\n"
                           "  endclass\n"
                           "  C h = new;\n"
                           "  int y;\n"
                           "  " +
                               std::string(procedure) +
                               " begin\n"
                               "    y = " +
                               read +
                               ";\n"
                               "    $display(\"%0d at %0t\", y, $time);\n"
                               "  end\n"
                               "  initial begin\n"
                               "    #1 C::other = 2;\n"
                               "    #1 C::s = 1;\n"
                               "    #1 C::q.push_back(3);\n"
                               "    #1 C::s = 5;\n"
                               "    #1 h.s = 6;\n"
                               "    #1 h.put(7);\n"
                               "  end\n"
                               "endmodule\n",
                           f),
                "1 at 0\n5 at 4\n6 at 5\n7 at 6\n")
          << procedure << " " << read;
      EXPECT_FALSE(f.diag.HasErrors());
    }
  }
}

TEST(AlwaysCombStaticReadSim, OnlyThePartOrElementItReadsWakes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  class C;\n"
                       "    static logic [3:0] v = 0;\n"
                       "    static int q[$];\n"
                       "    static int a[int];\n"
                       "  endclass\n"
                       "endpackage\n"
                       "module t;\n"
                       "  always_comb $display(\"v %b at %0t\", "
                       "pk::C::v[1], $time);\n"
                       "  always_comb $display(\"q %0d at %0t\", "
                       "pk::C::q.size(), $time);\n"
                       "  always_comb $display(\"a %0d at %0t\", "
                       "pk::C::a.num(), $time);\n"
                       "  initial begin\n"
                       "    #1 pk::C::v[0] = 1;\n"
                       "    #1 pk::C::v[1] = 1;\n"
                       "    #1 pk::C::q.push_back(3);\n"
                       "    #1 pk::C::a[9] = 0;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "v 0 at 0\nq 0 at 0\na 0 at 0\nv 1 at 2\nq 1 at 3\na 1 at 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
