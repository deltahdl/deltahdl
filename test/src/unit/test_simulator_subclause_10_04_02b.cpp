#include <gtest/gtest.h>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(NonblockingThroughAHandle, TheObjectTakesTheValueAfterTheStatement) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "interface ifc; int sig; endinterface\n"
          "class E; int v; endclass\n"
          "class C;\n"
          "  typedef E H;\n"
          "  class N; int v; endclass\n"
          "  typedef struct { H h; virtual ifc vi; } S;\n"
          "  task t(virtual ifc w);\n"
          "    H a;\n"
          "    N b;\n"
          "    S s;\n"
          "    a = new;\n"
          "    b = new;\n"
          "    s.h = new;\n"
          "    s.vi = w;\n"
          "    a.v <= 1;\n"
          "    b.v <= 2;\n"
          "    s.h.v <= 3;\n"
          "    s.vi.sig <= 4;\n"
          "    $display(\"%0d %0d %0d %0d\", a.v, b.v, s.h.v, s.vi.sig);\n"
          "    #1 $display(\"%0d %0d %0d %0d\", a.v, b.v, s.h.v, s.vi.sig);\n"
          "  endtask\n"
          "endclass\n"
          "module m;\n"
          "  ifc i();\n"
          "  initial begin\n"
          "    automatic C c = new;\n"
          "    c.t(i);\n"
          "  end\n"
          "endmodule\n",
          f),
      "0 0 0 0\n1 2 3 4\n");
}

}  // namespace
