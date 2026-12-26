#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(VirtualInterfaceSim, ThisQualifiedPropertyReadsInstanceComponent) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "class drv;\n"
                      "  virtual bus_if vif;\n"
                      "  function bit [7:0] rd();\n"
                      "    return this.vif.a;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  drv d;\n"
                      "  logic [7:0] x;\n"
                      "  initial begin\n"
                      "    dif.a = 8'h35;\n"
                      "    d = new;\n"
                      "    d.vif = dif;\n"
                      "    x = d.rd();\n"
                      "  end\n"
                      "endmodule\n",
                      "top.x"),
            0x35u);
}

TEST(VirtualInterfaceSim, ThisQualifiedPropertyWriteReachesInstance) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "class drv;\n"
                      "  virtual bus_if vif;\n"
                      "  task run();\n"
                      "    this.vif.a <= 8'h2C;\n"
                      "  endtask\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  drv d;\n"
                      "  initial begin\n"
                      "    dif.a = 0;\n"
                      "    d = new;\n"
                      "    d.vif = dif;\n"
                      "    d.run();\n"
                      "  end\n"
                      "endmodule\n",
                      "top.dif.a"),
            0x2Cu);
}

TEST(VirtualInterfaceSim, PropertyReadThroughHandleFromModule) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "class drv;\n"
                      "  virtual bus_if vif;\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  drv d;\n"
                      "  logic [7:0] x;\n"
                      "  initial begin\n"
                      "    dif.a = 8'h4A;\n"
                      "    d = new;\n"
                      "    d.vif = dif;\n"
                      "    x = d.vif.a;\n"
                      "  end\n"
                      "endmodule\n",
                      "top.x"),
            0x4Au);
}

TEST(VirtualInterfaceSim, NonblockingWriteThroughHandleFromModule) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "class drv;\n"
                      "  virtual bus_if vif;\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  drv d;\n"
                      "  initial begin\n"
                      "    dif.a = 0;\n"
                      "    d = new;\n"
                      "    d.vif = dif;\n"
                      "    d.vif.a <= 8'h5C;\n"
                      "  end\n"
                      "endmodule\n",
                      "top.dif.a"),
            0x5Cu);
}

TEST(VirtualInterfaceSim, BlockingWriteThroughHandleFromModule) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "class drv;\n"
                      "  virtual bus_if vif;\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  drv d;\n"
                      "  logic [7:0] x;\n"
                      "  initial begin\n"
                      "    dif.a = 0;\n"
                      "    d = new;\n"
                      "    d.vif = dif;\n"
                      "    d.vif.a = 8'h6D;\n"
                      "    x = dif.a;\n"
                      "  end\n"
                      "endmodule\n",
                      "top.x"),
            0x6Du);
}

TEST(VirtualInterfaceSim, EventControlThroughHandleFromModule) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic clk; endinterface\n"
                      "class drv;\n"
                      "  virtual bus_if vif;\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  drv d;\n"
                      "  integer x;\n"
                      "  initial begin\n"
                      "    x = 0;\n"
                      "    dif.clk = 0;\n"
                      "    d = new;\n"
                      "    d.vif = dif;\n"
                      "    @(posedge d.vif.clk);\n"
                      "    x = $time;\n"
                      "  end\n"
                      "  initial #30 dif.clk = 1;\n"
                      "  initial #200 $finish;\n"
                      "endmodule\n",
                      "top.x"),
            30u);
}

TEST(VirtualInterfaceSim, TwoLevelHandleChainReachesInstanceComponent) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "class inner_t;\n"
                      "  virtual bus_if vif;\n"
                      "endclass\n"
                      "class outer_t;\n"
                      "  inner_t inner;\n"
                      "  function new();\n"
                      "    inner = new;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  outer_t outer;\n"
                      "  logic [7:0] x;\n"
                      "  initial begin\n"
                      "    dif.a = 8'h7B;\n"
                      "    outer = new;\n"
                      "    outer.inner.vif = dif;\n"
                      "    x = outer.inner.vif.a;\n"
                      "  end\n"
                      "endmodule\n",
                      "top.x"),
            0x7Bu);
}

TEST(VirtualInterfaceSim, TwoLevelHandleChainWriteReachesInstance) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "class inner_t;\n"
                      "  virtual bus_if vif;\n"
                      "endclass\n"
                      "class outer_t;\n"
                      "  inner_t inner;\n"
                      "  function new();\n"
                      "    inner = new;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  outer_t outer;\n"
                      "  initial begin\n"
                      "    dif.a = 0;\n"
                      "    outer = new;\n"
                      "    outer.inner.vif = dif;\n"
                      "    outer.inner.vif.a <= 8'h3E;\n"
                      "  end\n"
                      "endmodule\n",
                      "top.dif.a"),
            0x3Eu);
}

TEST(VirtualInterfaceSim, ModuleTaskLocalReadsInstanceComponent) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "module top;\n"
                      "  typedef virtual bus_if vif_t;\n"
                      "  bus_if dif();\n"
                      "  logic [7:0] x;\n"
                      "  task t();\n"
                      "    vif_t v;\n"
                      "    v = dif;\n"
                      "    x = v.a;\n"
                      "  endtask\n"
                      "  initial begin\n"
                      "    dif.a = 8'h47;\n"
                      "    t();\n"
                      "  end\n"
                      "endmodule\n",
                      "top.x"),
            0x47u);
}

TEST(VirtualInterfaceSim, ModuleTaskLocalWriteReachesInstance) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "module top;\n"
                      "  typedef virtual bus_if vif_t;\n"
                      "  bus_if dif();\n"
                      "  task t();\n"
                      "    vif_t v;\n"
                      "    v = dif;\n"
                      "    v.a <= 8'h58;\n"
                      "  endtask\n"
                      "  initial begin\n"
                      "    dif.a = 0;\n"
                      "    t();\n"
                      "  end\n"
                      "endmodule\n",
                      "top.dif.a"),
            0x58u);
}

TEST(VirtualInterfaceSim, ModuleTaskLocalWaitsOnInstanceEdge) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic clk; endinterface\n"
                      "module top;\n"
                      "  typedef virtual bus_if vif_t;\n"
                      "  bus_if dif();\n"
                      "  integer x;\n"
                      "  task t();\n"
                      "    vif_t v;\n"
                      "    v = dif;\n"
                      "    @(posedge v.clk);\n"
                      "  endtask\n"
                      "  initial begin\n"
                      "    x = 0;\n"
                      "    dif.clk = 0;\n"
                      "    t();\n"
                      "    x = $time;\n"
                      "  end\n"
                      "  initial #30 dif.clk = 1;\n"
                      "  initial #200 $finish;\n"
                      "endmodule\n",
                      "top.x"),
            30u);
}

TEST(VirtualInterfaceSim, ClassFunctionLocalReadsInstanceComponent) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "typedef virtual bus_if vif_t;\n"
                      "class drv;\n"
                      "  function bit [7:0] rd(virtual bus_if src);\n"
                      "    vif_t v;\n"
                      "    v = src;\n"
                      "    return v.a;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  drv d;\n"
                      "  logic [7:0] x;\n"
                      "  initial begin\n"
                      "    dif.a = 8'h63;\n"
                      "    d = new;\n"
                      "    x = d.rd(dif);\n"
                      "  end\n"
                      "endmodule\n",
                      "top.x"),
            0x63u);
}

TEST(VirtualInterfaceSim, ClassTaskLocalWriteReachesInstance) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "typedef virtual bus_if vif_t;\n"
                      "class drv;\n"
                      "  task run(virtual bus_if src);\n"
                      "    vif_t v;\n"
                      "    v = src;\n"
                      "    v.a <= 8'h6E;\n"
                      "  endtask\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  drv d;\n"
                      "  initial begin\n"
                      "    dif.a = 0;\n"
                      "    d = new;\n"
                      "    d.run(dif);\n"
                      "  end\n"
                      "endmodule\n",
                      "top.dif.a"),
            0x6Eu);
}

TEST(VirtualInterfaceSim, ClassTaskLocalWaitsOnInstanceEdge) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic clk; endinterface\n"
                      "typedef virtual bus_if vif_t;\n"
                      "class drv;\n"
                      "  task run(virtual bus_if src);\n"
                      "    vif_t v;\n"
                      "    v = src;\n"
                      "    @(posedge v.clk);\n"
                      "  endtask\n"
                      "endclass\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  drv d;\n"
                      "  integer x;\n"
                      "  initial begin\n"
                      "    x = 0;\n"
                      "    dif.clk = 0;\n"
                      "    d = new;\n"
                      "    d.run(dif);\n"
                      "    x = $time;\n"
                      "  end\n"
                      "  initial #30 dif.clk = 1;\n"
                      "  initial #200 $finish;\n"
                      "endmodule\n",
                      "top.x"),
            30u);
}

TEST(VirtualInterfaceSim, ModuleTaskDirectLocalReadsInstanceComponent) {
  EXPECT_EQ(RunAndGet("interface bus_if; logic [7:0] a; endinterface\n"
                      "module top;\n"
                      "  bus_if dif();\n"
                      "  logic [7:0] x;\n"
                      "  task t();\n"
                      "    virtual bus_if v;\n"
                      "    v = dif;\n"
                      "    x = v.a;\n"
                      "  endtask\n"
                      "  initial begin\n"
                      "    dif.a = 8'h69;\n"
                      "    t();\n"
                      "  end\n"
                      "endmodule\n",
                      "top.x"),
            0x69u);
}

TEST(VirtualInterfaceSim, AMemberReadThroughTheHandleKeepsItsSignedness) {
  SimFixture f;
  std::string out = RunCapture(
      "interface SBus; logic a; endinterface\n"
      "module top;\n"
      "  SBus s();\n"
      "  virtual SBus v;\n"
      "  initial begin\n"
      "    v = s; s.a = 1;\n"
      "    #1 $display(\"%0d %0d %0d\", s.a, v.a, v.a + 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 1 1\n");
}

TEST(VirtualInterfaceSim, NestedInterfaceInstanceIsReached) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface inner_if; int v; endinterface\n"
                       "interface outer_if;\n"
                       "  inner_if in();\n"
                       "endinterface\n"
                       "module top;\n"
                       "  outer_if o();\n"
                       "  virtual outer_if vo;\n"
                       "  initial begin\n"
                       "    vo = o;\n"
                       "    vo.in.v = 5;\n"
                       "    $display(\"inner=%0d\", o.in.v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "inner=5\n");
}

TEST(VirtualInterfaceSim, AClockingBlockNamedAsANestedInstanceDoesNotHideIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface leaf; int v; endinterface\n"
                       "interface outer_if; leaf sub(); endinterface\n"
                       "module t;\n"
                       "  logic clk = 0;\n"
                       "  int v = 1;\n"
                       "  class K; int x; endclass\n"
                       "  class C; static K h = new; endclass\n"
                       "  outer_if o();\n"
                       "  virtual outer_if vo;\n"
                       "  clocking sub @(posedge clk); inout v; endclocking\n"
                       "  initial begin\n"
                       "    vo = o; o.sub.v = 5; C::h.x = 7;\n"
                       "    $display(\"%0d %0d\", vo.sub.v, C::h.x);\n"
                       "    vo.sub.v <= 3;\n"
                       "    #1 $display(\"%0d %0d\", o.sub.v, v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 7\n3 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VirtualInterfaceSim, AStaticHandleOfTheBaseClassIsReachedInTheDerived) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface SBus; int a; endinterface\n"
                       "class B; static virtual SBus vif; endclass\n"
                       "class D extends B;\n"
                       "  function int get(); return vif.a; endfunction\n"
                       "endclass\n"
                       "module top;\n"
                       "  SBus s();\n"
                       "  initial begin\n"
                       "    static D d = new;\n"
                       "    B::vif = s; s.a = 6;\n"
                       "    $display(\"%0d %0d\", d.get(), D::vif.a);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "6 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VirtualInterfaceSim, AHandleHeldByTheObjectAMemberOfThisNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface SBus; int a; endinterface\n"
                       "class C;\n"
                       "  C me; virtual SBus vif;\n"
                       "  function int get(); return this.me.vif.a;\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module top;\n"
                       "  SBus s(); C c;\n"
                       "  initial begin\n"
                       "    c = new; c.me = c; c.vif = s; s.a = 7;\n"
                       "    $display(\"%0d\", c.get());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

std::string RunBesideClockingBlocks(const std::string& statements) {
  SimFixture f;
  std::string out = RunCapture(
      "interface leaf; int v; endinterface\n"
      "interface outer_if(input logic clk);\n"
      "  typedef struct { int v; } st_t;\n"
      "  typedef struct packed { int v; } pk_t;\n"
      "  int v;\n"
      "  leaf sub();\n"
      "  st_t s;\n"
      "  pk_t p;\n"
      "  modport mp(input v);\n"
      "  clocking own @(posedge clk); inout v; endclocking\n"
      "endinterface\n"
      "module t;\n"
      "  logic clk = 0;\n"
      "  int v = 1;\n"
      "  outer_if o(clk);\n"
      "  virtual outer_if vo;\n"
      "  virtual outer_if.mp vm;\n"
      "  clocking sub @(posedge clk); inout v; endclocking\n"
      "  clocking s @(posedge clk); inout v; endclocking\n"
      "  clocking p @(posedge clk); inout v; endclocking\n"
      "  clocking mp @(posedge clk); inout v; endclocking\n"
      "  initial begin\n"
      "    vo = o; o.v = 2; o.sub.v = 5; o.s.v = 6; o.p.v = 7;\n" +
          statements +
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  return out;
}

TEST(VirtualInterfaceSim, AComponentNamedAsAClockingBlockIsRead) {
  EXPECT_EQ(RunBesideClockingBlocks(
                "    $display(\"%0d %0d %0d\", vo.sub.v, vo.s.v, vo.p.v);\n"),
            "5 6 7\n");
}

TEST(VirtualInterfaceSim, AComponentNamedAsAClockingBlockIsAssigned) {
  EXPECT_EQ(RunBesideClockingBlocks(
                "    vo.sub.v = 11; vo.s.v = 12; vo.p.v = 13;\n"
                "    $display(\"%0d %0d %0d\", o.sub.v, o.s.v, o.p.v);\n"
                "    vo.sub.v <= 21; vo.s.v <= 22; vo.p.v <= 23;\n"
                "    #1 $display(\"%0d %0d %0d %0d\", o.sub.v, o.s.v, o.p.v, "
                "v);\n"),
            "11 12 13\n21 22 23 1\n");
}

TEST(VirtualInterfaceSim, AComponentNamedAsAClockingBlockWakesItsEventControl) {
  EXPECT_EQ(RunBesideClockingBlocks(
                "    fork\n"
                "      begin @(vo.sub.v) $display(\"sub %0t\", $time); end\n"
                "      begin @(vo.s.v) $display(\"s %0t\", $time); end\n"
                "      begin @(vo.p.v) $display(\"p %0t\", $time); end\n"
                "      begin\n"
                "        #1 o.sub.v = 15; #1 o.s.v = 16; #1 o.p.v = 17;\n"
                "      end\n"
                "    join\n"),
            "sub 1\ns 2\np 3\n");
}

TEST(VirtualInterfaceSim, AModportNamedAsAClockingBlockSelectsTheInstance) {
  EXPECT_EQ(
      RunBesideClockingBlocks("    vm = o.mp;\n"
                              "    $display(\"%0d %0d\", vm == null, vm.v);\n"),
      "0 2\n");
}

TEST(VirtualInterfaceSim, AClockingBlockOfTheInstanceIsReachedBesideOthers) {
  EXPECT_EQ(RunBesideClockingBlocks(
                "    #1 clk = 1; #1 o.v = 8; clk = 0;\n"
                "    $display(\"%0d %0d\", vo.own.v, vo.v);\n"
                "    vo.own.v <= 30;\n"
                "    #1 clk = 1;\n"
                "    @(vo.own) #1 $display(\"%0d %0d\", o.v, v);\n"),
            "2 8\n30 1\n");
}

TEST(VirtualInterfaceSim, AnInstanceWithAModportSelectedIsHeld) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"sv(
interface bus;
  int x;
  modport in(input x);
  modport out(output x);
endinterface
module holder; bus b(); endmodule
module t;
  bus b(), row[2]();
  holder u();
  if (1) begin : g bus b(); end
  virtual bus.in v, set = b.in, pair[2];
  virtual bus.out w;
  function automatic int read(virtual bus.in h); return h.x; endfunction
  class C;
    virtual bus.in h;
    function new(virtual bus.in given); h = given; endfunction
  endclass
  C c;
  initial begin
    b.x = 3; row[1].x = 4; u.b.x = 5; g.b.x = 6;
    v = b.in; $display("%0d %0d %0d", v.x, v == b.in, v == u.b.in);
    v = row[1].in; $display("%0d %0d", v.x, v == row[0].in);
    v = u.b.in; $display("%0d", v.x);
    v = g.b.in; $display("%0d", v.x);
    v = t.b.in; $display("%0d %0d", v.x, v != set);
    pair = '{b.in, row[1].in}; $display("%0d %0d", pair[0].x, pair[1].x);
    w = b.out; w.x = 9; $display("%0d", set.x);
    c = new(b.in); $display("%0d %0d", c.h.x, read(u.b.in));
  end
endmodule
)sv",
                       f),
            "3 1 0\n4 0\n5\n6\n3 0\n3 4\n9\n9 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(VirtualInterfaceSim, APortWithAModportSelectedIsItsInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"sv(
interface leaf; int x; modport in(input x); endinterface
interface outer; leaf l(); endinterface
module user(leaf p, outer o, leaf row[-1:0]);
  leaf own();
  virtual leaf.in v;
  virtual leaf w;
  task automatic hidden();
    struct packed { int in; } p, row[2];
    p.in = 7; row[1].in = 9; $display("%0d %0d", p.in, row[1].in);
  endtask
  initial begin
    #1 own.x = 8;
    v = p.in; $display("%0d", v.x);
    w = o.l; $display("%0d", w.x);
    v = o.l.in; $display("%0d", v.x);
    v = row[0].in; $display("%0d", v.x);
    v = own.in; $display("%0d %0d", v.x, v == p.in);
    v = t.a.in; $display("%0d %0d", v.x, v == p.in);
    hidden();
  end
endmodule
module t;
  leaf a(), r[2]();
  outer o();
  user u(a, o, r);
  for (genvar i = 0; i < 2; i++) begin : g leaf l(); end
  virtual leaf.in v;
  virtual outer vo;
  initial begin
    a.x = 3; o.l.x = 4; r[1].x = 5; g[1].l.x = 6;
    vo = o; v = vo.l.in; $display("%0d", v.x);
    v = g[1].l.in; $display("%0d", v.x);
    v = t.g[1].l.in; $display("%0d", v.x);
    #2 v = u.p.in; $display("%0d", v.x);
    v = u.own.in; $display("%0d", v.x);
    v = t.u.o.l.in; $display("%0d", v.x);
  end
endmodule
)sv",
                       f),
            "4\n6\n6\n3\n4\n4\n5\n8 0\n3 1\n7 9\n3\n8\n4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
