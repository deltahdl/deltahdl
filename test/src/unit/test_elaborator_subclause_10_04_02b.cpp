#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(NonblockingAutomaticTarget, AutomaticFunctionLocalIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  function automatic void fn();\n"
      "    int x;\n"
      "    x <= 1;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "automatic variable in nonblocking assignment", 4,
                            "10.4.2"));
}

TEST(NonblockingAutomaticTarget, ClassMethodLocalIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  class C;\n"
      "    function void g();\n"
      "      int y;\n"
      "      y <= 1;\n"
      "    endfunction\n"
      "  endclass\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "automatic variable in nonblocking assignment", 5,
                            "10.4.2"));
}

TEST(NonblockingAutomaticTarget, StaticFunctionLocalElaborates) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  function void fn();\n"
      "    int x;\n"
      "    x <= 1;\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonblockingAutomaticTarget, SelectMemberAndConcatenationAreErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct packed { logic [3:0] f; } nib_t;\n"
      "  initial begin automatic int a[4]; a[0] <= 1; end\n"
      "  task automatic t();\n"
      "    struct packed { logic [3:0] f; } s;\n"
      "    nib_t n;\n"
      "    int x, y;\n"
      "    s.f <= 1;\n"
      "    n.f <= 1;\n"
      "    {x, y} <= 0;\n"
      "    '{x, y} <= '{1, 2};\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "automatic variable in nonblocking assignment", 3,
                            "6.21"));
  for (uint32_t line : {8u, 9u, 10u, 11u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "automatic task variable in nonblocking "
                              "assignment",
                              line, "13.3.2"));
  }
}

TEST(NonblockingAutomaticTarget, WritesThroughHandlesElaborate) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic sig; endinterface\n"
      "class C; int v; endclass\n"
      "module m;\n"
      "  int m1, m2;\n"
      "  task automatic t();\n"
      "    C c;\n"
      "    virtual ifc vi;\n"
      "    int z;\n"
      "    c.v <= 1;\n"
      "    vi.sig <= 1;\n"
      "    {m1, m2} <= 0;\n"
      "    {>>{z}} <= 32'h1;\n"
      "  endtask\n"
      "endmodule\n",
      f, "m");
  EXPECT_FALSE(f.has_errors);
}

TEST(NonblockingAutomaticTarget, ForLoopVariableIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  initial for (int i = 0; i < 2; i++) i <= 5;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "automatic variable in nonblocking assignment", 2,
                            "6.21"));
}

TEST(NonblockingAutomaticTarget, OuterVariableOfNestedBlockNameElaborates) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int x, i;\n"
      "  initial begin\n"
      "    begin automatic int x; x = 1; end\n"
      "    fork automatic int x; join\n"
      "    for (int i = 0; i < 2; i++) x = i;\n"
      "    for (i = 0; i < 2; i++) x = i;\n"
      "    x <= 2;\n"
      "    i <= 2;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonblockingAutomaticTarget, UnitVariableNamedPastALocalElaborates) {
  ElabFixture f;
  ElaborateSrc(
      "int x;\n"
      "module m;\n"
      "  function automatic void f(); int x; $unit::x <= 1; endfunction\n"
      "  class C;\n"
      "    function void g(); int x; $unit::x <= 1; endfunction\n"
      "    task t(); int x; $unit::x <= 1; endtask\n"
      "  endclass\n"
      "  initial begin automatic int x; $unit::x <= 1; end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingDynamicElement, LocalFixedArrayShadowingQueueElaborates) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int q[$];\n"
      "  task t(); int q[4]; q[0] <= 1; endtask\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NonblockingDynamicElement, QueuePropertyInClassMethodIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  class C;\n"
      "    int q[$];\n"
      "    function void fn(); q[0] <= 1; this.q[1] <= 1; endfunction\n"
      "  endclass\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "nonblocking assignment to element of dynamically sized array", 4,
      "6.21"));
}

TEST(NonblockingDynamicElement, ElementReachedThroughMemberIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  class C; int q[$]; endclass\n"
      "  typedef struct { int d[$]; logic [3:0] f; } dq_t;\n"
      "  C h;\n"
      "  struct { int d[]; } s;\n"
      "  dq_t t;\n"
      "  initial begin\n"
      "    h.q[0] <= 1;\n"
      "    s.d[0] <= 1;\n"
      "    t.d[0] <= 1;\n"
      "    t.f[0] <= 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {8u, 9u, 10u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "nonblocking assignment to element of dynamically sized array", line,
        "6.21"));
  }
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(),
      "nonblocking assignment to element of dynamically sized array", 11,
      "6.21"));
}

TEST(NonblockingDynamicElement, DynamicInnerDimensionIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int qt_t[$];\n"
      "  int a[4][$];\n"
      "  int g[2][3];\n"
      "  qt_t qq;\n"
      "  logic [7:0] w, x;\n"
      "  initial begin\n"
      "    a[1][0] <= 1;\n"
      "    qq[0] <= 1;\n"
      "    {x, qq[1]} <= 2;\n"
      "    g[1][0] <= 1;\n"
      "    w[1] <= 1;\n"
      "    {x, w} <= 2;\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {8u, 9u, 10u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "nonblocking assignment to element of dynamically sized array", line,
        "6.21"));
  }
  for (uint32_t line : {11u, 12u, 13u}) {
    EXPECT_FALSE(ReportedError(
        f.diag.Diagnostics(),
        "nonblocking assignment to element of dynamically sized array", line,
        "6.21"));
  }
}

TEST(NonblockingDynamicElement, LocalTypedefIndexedAssocIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef int key_t;\n"
      "  initial begin int aa[key_t]; aa[1] <= 1; end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "nonblocking assignment to element of dynamically sized array", 3,
      "6.21"));
}

TEST(NonblockingDynamicElement, PropertyReachedThroughAnElementElaborates) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct { int hi; int lo; } pair_t;\n"
      "  class C;\n"
      "    int v;\n"
      "    static int sv;\n"
      "    int row [2];\n"
      "    pair_t p;\n"
      "    C n;\n"
      "    int mq [$];\n"
      "    C kids [$];\n"
      "    task t(); kids[0].v <= 1; this.kids[0].p.hi <= 1; endtask\n"
      "  endclass\n"
      "  C q [$];\n"
      "  C d [];\n"
      "  C aa [string];\n"
      "  C h;\n"
      "  int x;\n"
      "  initial begin\n"
      "    q[0].v <= 1; d[0].v <= 1; aa[\"k\"].v <= 1;\n"
      "    q[0].row[1] <= 1; q[0].p.lo <= 1; q[0].sv <= 1;\n"
      "    q[0].n.v <= 1; h.kids[0].kids[1].v <= 1;\n"
      "    {x, q[0].v} <= 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(NonblockingDynamicElement, ElementPastAnElementsPropertyIsError) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct { int hi; int lo; } pair_t;\n"
      "  class C;\n"
      "    int v;\n"
      "    int mq [$];\n"
      "    pair_t ps [$];\n"
      "    C kids [$];\n"
      "  endclass\n"
      "  C q [$];\n"
      "  C a;\n"
      "  pair_t s [$];\n"
      "  initial begin\n"
      "    q[0] <= a;\n"
      "    q[0].mq[0] <= 1;\n"
      "    q[0].kids[0] <= a;\n"
      "    q[0].ps[0].hi <= 1;\n"
      "    s[0].hi <= 1;\n"
      "    {q[0].v, q[0].mq[0]} <= 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {13u, 14u, 15u, 16u, 17u, 18u}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "nonblocking assignment to element of dynamically sized array", line,
        "6.21"));
  }
}

}  // namespace
