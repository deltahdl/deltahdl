#include <gtest/gtest.h>

#include <cstddef>
#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr char kInterfaces[] = R"sv(
package p;
  typedef struct packed { logic [3:0] a, b; } ps_t;
  typedef struct { int a; string n; ps_t p; int arr[2]; } us_t;
  typedef union packed { logic [7:0] w; ps_t p; } pu_t;
  typedef enum int { RED, GREEN, BLUE } col_t;
  class node;
    int x;
    int a[3];
    us_t us;
    node next;
    function int twice(); return 2 * x; endfunction
    function void set(int v); x = v; endfunction
  endclass
  function automatic int total(int a[3]);
    return a[0] + a[1] + a[2];
  endfunction
  function automatic void fill(output int a[3]); a = '{7, 8, 9}; endfunction
  function automatic void bump(ref int r); r++; endfunction
  task automatic later(output int o); #1 o = 77; endtask
endpackage
interface leaf;
  import p::*;
  int v;
  us_t us;
  int arr[2];
  function int past_v(int k); return v + k; endfunction
  task load(int k); v = k; endtask
endinterface
interface bus;
  import p::*;
  parameter int W = 21;
  ps_t ps, pa[2];
  us_t us, ua[2];
  pu_t pu;
  int arr[3], m[2][3], i;
  logic [7:0] mem[4], vec;
  logic clk = 0;
  int q[$], d[], aa[string];
  string str;
  col_t col;
  node h = new, ha[2];
  semaphore sem = new(1);
  mailbox #(int) mb = new;
  event ev;
  leaf sub();
  leaf subs[2]();
  modport all(ref ps, pa, us, ua, pu, arr, m, i, mem, vec, clk, q, d, aa, str,
              col, h, ha, input sem, mb, ev);
endinterface
)sv";

constexpr char kTop[] = R"sv({}module top;
  import p::*;
  bus b();
  virtual bus v = b;
  virtual bus.all m = b;
  class holder; virtual bus vif; endclass
  holder c = new;
  {}
  initial begin
    c.vif = b;
    {}
  end
endmodule
)sv";

std::string Through(std::string_view handle, std::string text) {
  for (size_t at = text.find("V."); at != std::string::npos;
       at = text.find("V.", at + handle.size())) {
    text.replace(at, 1, handle);
  }
  return text;
}

void ExpectThrough(std::string_view handle, std::string_view declarations,
                   const std::string& statements, std::string_view expected) {
  SCOPED_TRACE(handle);
  SimFixture f;
  EXPECT_EQ(RunCapture(std::format(kTop, kInterfaces, declarations,
                                   Through(handle, statements)),
                       f),
            expected);
}

void ExpectThroughEachHandle(std::string_view declarations,
                             const std::string& statements,
                             std::string_view expected) {
  for (std::string_view handle : {"v", "c.vif", "m"})
    ExpectThrough(handle, declarations, statements, expected);
}

TEST(VirtualInterfaceSim, AMemberOfAnUnpackedStructureIsReadAndWritten) {
  ExpectThroughEachHandle("", R"sv(
    V.us.a = 3; b.us.p = 8'h5a; V.us.p.b <= 4'h7; V.us.n = "ab";
    V.us.arr[1] <= 6;
    #1 $display("%0d %h %h %s %0d", b.us.a, b.us.p, V.us.p.a, b.us.n,
                b.us.arr[1]);
    V.us.a <= 9; b.us.arr[0] = 8;
    #1 $display("%0d %0d %0d %s", b.us.a, V.us.a, V.us.arr[0], V.us.n);)sv",
                          "3 57 5 ab 6\n9 9 8 ab\n");
}

TEST(VirtualInterfaceSim, AMemberOfAPackedStructureOrUnionIsReadAndWritten) {
  ExpectThroughEachHandle("", R"sv(
    V.ps = 8'h00; V.ps.a = 4'h7; V.ps.b[2] = 1; V.ps.b[1:0] <= 2'b01;
    #1 $display("%h %h %h %b", b.ps, V.ps, V.ps.a, V.ps.b[2:1]);
    V.pu.w = 8'h9e; V.pu.p.b <= 4'h3;
    #1 $display("%h %h %h", b.pu.w, V.pu.p.a, V.pu.p);
    V.pu.p.a = 4'h1; $display("%h", b.pu.w);)sv",
                          "75 75 7 10\n93 9 93\n13\n");
}

TEST(VirtualInterfaceSim, AnElementOfAFixedSizeArrayIsReadAndWritten) {
  ExpectThroughEachHandle("int k = 2;", R"sv(
    V.arr[1] = 12; V.arr[k] <= 13; b.arr[0] = 4;
    #1 $display("%0d %0d %0d %0d", b.arr[1], b.arr[2], V.arr[0], V.arr[k - 1]);
    V.m[1][k] = 6; V.m[k - 1][0] <= 5; b.m[0][1] = 8;
    #1 $display("%0d %0d %0d %0d", b.m[1][2], b.m[1][0], V.m[1][k], V.m[0][1]);
    V.mem[k] = 8'h5a; V.mem[k][3] <= 0; V.mem[k][7:6] <= 2'b11;
    #1 $display("%h %h %b", b.mem[2], V.mem[k], V.mem[k][4:3]);)sv",
                          "12 13 4 12\n6 5 6 8\nd2 d2 10\n");
}

TEST(VirtualInterfaceSim, AMemberOfAnArraysElementIsReadAndWritten) {
  ExpectThroughEachHandle("int k = 1;", R"sv(
    V.ua[1].a = 7; V.ua[1].p.b <= 2; V.ua[k].arr[0] = 4; b.ua[0].a = 5;
    #1 $display("%0d %h %0d %0d %0d", b.ua[1].a, V.ua[1].p.b, V.ua[1].arr[k - 1],
                V.ua[k - 1].a, V.ua[k].a);
    V.pa[k] = 8'h7b; V.pa[1].a <= 4'h1; b.pa[0] = 8'h34;
    #1 $display("%h %h %h", b.pa[1], V.pa[k].b, V.pa[0].a);)sv",
                          "7 2 4 5 7\n1b b 3\n");
}

TEST(VirtualInterfaceSim, AQueueIsReachedWithItsMethodsAndElements) {
  ExpectThroughEachHandle("int x;", R"sv(
    V.q.push_back(4); V.q.push_back(6); V.q.push_front(3);
    $display("%0d %0d %0d %0d", b.q.size(), V.q.size(), V.q[0], V.q[$]);
    V.q[1] = 9; x = V.q.pop_front(); V.q.insert(1, 8);
    $display("%0d %0d %0d %0d", x, b.q[0], b.q[1], b.q[2]);
    foreach (V.q[j]) $display("%0d:%0d", j, V.q[j]);
    V.q = {V.q, 32'd5}; V.q.delete(0); V.q[2] += 2;
    $display("%0d %0d %0d", V.q.size, V.q[0], b.q[2]);
    V.q.delete(); $display("%0d", b.q.size());)sv",
                          "3 3 3 6\n3 9 8 6\n0:9\n1:8\n2:6\n3 8 7\n0\n");
}

TEST(VirtualInterfaceSim, ADynamicArrayIsReachedWithItsMethodsAndElements) {
  ExpectThroughEachHandle("int y[];", R"sv(
    V.d = new[3]; V.d[1] = 5; $display("%0d %0d", b.d.size(), V.d.size());
    V.d = new[4](V.d); $display("%0d %0d %0d", b.d.size(), V.d[1], V.d[3]);
    y = V.d; $display("%0d %0d", y.size(), y[1]);
    V.d = '{7, 8}; foreach (V.d[j]) $display("%0d:%0d", j, b.d[j]);
    V.d.delete(); $display("%0d", b.d.size());)sv",
                          "3 3\n4 5 0\n4 5\n0:7\n1:8\n0\n");
}

TEST(VirtualInterfaceSim, AnAssociativeArrayIsReachedWithItsMethodsAndEntries) {
  ExpectThroughEachHandle("string s;", R"sv(
    V.aa["k"] = 13; V.aa["l"] = 14; V.aa["k"]++;
    $display("%0d %0d %0d %0d %0d", b.aa["k"], V.aa["l"], V.aa.num(),
             V.aa.exists("l"), V.aa.exists("z"));
    if (V.aa.first(s)) $display("%s", s);
    if (V.aa.next(s)) $display("%s", s);
    foreach (V.aa[j]) $display("%s:%0d", j, V.aa[j]);
    V.aa.delete("k"); $display("%0d %0d", b.aa.num(), b.aa.exists("k"));)sv",
                          "14 14 2 1 0\nk\nl\nk:14\nl:14\n1 0\n");
}

TEST(VirtualInterfaceSim, AStringAndAnEnumerationAnswerTheirMethods) {
  ExpectThroughEachHandle("", R"sv(
    V.str = "abc"; V.str[0] = "z"; V.str.putc(1, "y");
    $display("%s %0d %s %s", b.str, V.str.len(), V.str.toupper(),
             V.str.substr(1, 2));
    V.str.itoa(17); $display("%s %0d", b.str, V.str.atoi() + 1);
    V.col = GREEN;
    $display("%s %0d %s %0d", V.col.name(), V.col.next(), V.col.name,
             V.col.num());
    V.us.n = "xy"; $display("%0d %s", V.us.n.len(), {V.us.n, V.str});)sv",
                          "zyc 3 ZYC yc\n17 18\nGREEN 2 GREEN 3\n2 xy17\n");
}

TEST(VirtualInterfaceSim, AnObjectTheInterfaceHoldsIsReached) {
  ExpectThroughEachHandle("node n; int k;", R"sv(
    V.h.x = 16; V.h.a[1] = 4; V.h.us.a = 5; V.h.us.p.b = 7; V.h.us.arr[1]++;
    n = b.h;
    $display("%0d %0d %0d %h %0d", n.x, V.h.a[1], n.us.a, V.h.us.p.b,
             V.h.us.arr[1]);
    V.h.x <= 21; V.h.a[2] <= 6; #1 $display("%0d %0d", V.h.x, n.a[2]);
    V.h.set(8); $display("%0d %0d", V.h.twice(), V.h.x);
    V.h.next = new; V.h.next.x = 9;
    $display("%0d %0d", n.next.x, V.h.next.twice());
    V.ha[1] = n; $display("%0d %0d %0d", V.ha[1].x, V.ha[1].twice(),
                          V.ha[0] == null);
    k = $cast(n, V.h.next); $display("%0d %0d", k, n.x);
    V.h = new; $display("%0d %0d", V.h.x, V.h == b.h);)sv",
                          "16 4 5 7 1\n21 6\n16 8\n9 18\n8 16 1\n1 9\n0 1\n");
}

TEST(VirtualInterfaceSim, AnInterfaceInstanceOfTheInterfaceIsReached) {
  ExpectThroughEachHandle("int k = 1; localparam int I = 1;", R"sv(
    V.sub.v = 14; V.sub.us.a = 3; V.sub.us.p.b <= 4'h9; V.sub.arr[k] = 5;
    #1 $display("%0d %0d %h %0d %0d", V.sub.v, V.sub.us.a, V.sub.us.p.b,
                V.sub.arr[1], V.sub.arr[0]);
    V.subs[1].v = 15; V.subs[I].us.a <= 6; V.subs[0].arr[1] = 7;
    #1 $display("%0d %0d %0d %0d", V.subs[1].v, V.subs[1].us.a,
                V.subs[I - 1].arr[k], V.subs[0].v);
    $display("%0d %0d", V.sub.past_v(2), V.subs[I].past_v(3));
    V.sub.load(30); V.subs[0].load(40);
    $display("%0d %0d %0d", V.sub.v, V.subs[0].v, V.subs[1].v);)sv",
                          "14 3 9 5 0\n15 6 7 0\n16 18\n30 40 15\n");
}

TEST(VirtualInterfaceSim, AWholeArrayOrStructureIsAnOperandAndATarget) {
  ExpectThroughEachHandle("int x[3], y[3], s[2]; us_t u; int n;", R"sv(
    x = '{1, 2, 3}; V.arr = x; y = V.arr;
    $display("%0d %0d %0d", b.arr[2], y[0], V.arr == x);
    x[2] = 4; V.arr <= x; #1 $display("%0d %0d", b.arr[2], y != V.arr);
    V.arr = '{4, 5, 6}; s = V.arr[1:2]; V.arr[0:1] = s;
    $display("%0d %0d %0d", b.arr[0], b.arr[1], b.arr[2]);
    V.m = '{'{1, 2, 3}, '{4, 5, 6}}; y = V.m[1]; V.m[0] = y;
    $display("%0d %0d", y[2], b.m[0][1]);
    n = 0; foreach (V.m[r, j]) n += V.m[r][j] * (r + 1); $display("%0d", n);
    V.us = '{1, "a", 8'h12, '{3, 4}}; u = V.us; u.a = 6;
    $display("%0d %s %0d %0d", u.arr[1], u.n, b.us.a, V.us == u);
    V.us = u; V.ua[1] = V.us; $display("%0d %0d", b.us.a, V.ua[1].arr[0]);
    V.ps = '{a: 1, b: 2}; $display("%h", b.ps);)sv",
                          "3 1 1\n4 1\n5 6 6\n6 5\n45\n4 a 1 0\n6 3\n12\n");
}

TEST(VirtualInterfaceSim, AnArraysReductionAndOrderingMethodsAreCalled) {
  ExpectThroughEachHandle("int r[$];", R"sv(
    V.arr = '{4, 9, 6};
    $display("%0d %0d", V.arr.sum(), V.arr.sum() with (item * 2));
    r = V.arr.find(e) with (e > 5); $display("%0d %0d", r.size(), r[1]);
    r = V.arr.max(); $display("%0d", r[0]);
    V.arr.sort(); $display("%0d %0d %0d", b.arr[0], b.arr[1], b.arr[2]);
    V.arr.reverse(); $display("%0d", b.arr[0]);
    V.m = '{'{1, 2, 3}, '{4, 5, 6}}; $display("%0d", V.m[1].sum());
    V.q = '{4, 9, 5}; $display("%0d %0d", V.q.sum(), 9 inside {V.q});
    r = V.q.find_index with (item == 5); $display("%0d", r[0]);)sv",
                          "19 38\n2 6\n9\n4 6 9\n9\n15\n18 1\n2\n");
}

TEST(VirtualInterfaceSim, AComponentIsASubroutinesActual) {
  ExpectThroughEachHandle("int k;", R"sv(
    V.arr = '{1, 5, 9}; $display("%0d", total(V.arr));
    fill(V.arr); bump(V.arr[1]); $display("%0d %0d", b.arr[0], b.arr[1]);
    V.us.a = 4; bump(V.us.a); $display("%0d", b.us.a);
    later(V.us.a); $display("%0d", b.us.a);
    V.q = '{2}; bump(V.q[0]); $display("%0d", b.q[0]);
    k = $sscanf("12 34", "%d %d", V.arr[2], V.us.a);
    $display("%0d %0d %0d", k, b.arr[2], b.us.a);
    k = $cast(V.col, 2); $display("%0d %s", k, b.col.name());
    $display("%0d %0d %0d", $size(V.m), $bits(V.us.p), $high(V.m, 2));)sv",
                          "15\n7 9\n5\n77\n3\n2 12 34\n1 BLUE\n2 8 2\n");
}

TEST(VirtualInterfaceSim, AComponentTakesEveryAssignmentOperator) {
  ExpectThroughEachHandle("int k;", R"sv(
    V.arr[1] = 5; V.arr[1]++; V.arr[1] += 3; --V.arr[1]; V.arr[1] <<= 1;
    $display("%0d", b.arr[1]);
    V.us.a = 1; V.us.a += 4; k = V.us.a++; $display("%0d %0d", k, b.us.a);
    V.ps = 8'h11; V.ps.a++; V.ps.b -= 1; $display("%h", b.ps);
    {V.us.a, V.ps.b} = {32'd9, 4'h3}; $display("%0d %h", b.us.a, b.ps.b);
    {V.arr[0], V.vec[3:0]} <= {32'd8, 4'h2};
    #1 $display("%0d %h", b.arr[0], b.vec[3:0]);
    k = (V.i = 3); $display("%0d %0d", k, b.i);)sv",
                          "16\n5 6\n20\n9 3\n8 2\n3 3\n");
}

TEST(VirtualInterfaceSim, AnOperatorTakesTheComponentsWidthAndSign) {
  ExpectThroughEachHandle("logic [7:0] x; logic [4:0] y;", R"sv(
    V.ps = 8'hf1; V.arr[0] = -6; V.mem[1] = 8'hff;
    x = {V.ps.a, V.ps.b}; $display("%h", x);
    y = V.ps.a + V.ps.b; $display("%h", y);
    $display("%0d %0d", {V.ps.a + V.ps.b}, V.mem[1] + 1'b1);
    $display("%0d %0d", V.arr[0] / 2, V.arr[0] < 0);
    $display("%0d", $bits({V.ps.a, V.mem[1], V.us.p}));)sv",
                          "f1\n10\n0 0\n-3 1\n20\n");
}

TEST(VirtualInterfaceSim, AStatementTakesAComponentAsItsCondition) {
  ExpectThroughEachHandle("", R"sv(
    for (V.arr[0] = 0; V.arr[0] < 2; V.arr[0]++) $display("%0d", V.arr[0]);
    while (V.arr[0] > 1) V.arr[0]--;
    repeat (V.arr[0] + 1) $write("."); $display();
    do V.arr[0]++; while (V.arr[0] < 4);
    case (V.arr[0]) 3: $display("three"); V.arr[0]: $display("same"); endcase
    V.us.a = 2;
    if (V.us.a == 1) $display("one"); else if (V.us.a) $display("two");
    assert (V.us.a == 2) $display("held"); else $display("failed");)sv",
                          "0\n1\n..\nsame\ntwo\nheld\n");
}

TEST(VirtualInterfaceSim, AnEventControlWakesOnAComponentsPart) {
  ExpectThroughEachHandle("", R"sv(
    V.ps = 0; V.vec = 0;
    fork
      begin
        #1 V.us.p = 3; #1 V.us.a = 1; #1 V.ps.b = 3; #1 V.ps.a = 1;
        #1 V.sub.us.a = 2; #1 V.vec[1] = 1; #1 V.vec[0] = 1; #1 V.h.x = 4;
      end
      begin
        @(V.us.a) $display("a %0t", $time); @(V.ps.a) $display("p %0t", $time);
        @(V.sub.us.a) $display("s %0t", $time);
        @(posedge V.vec[0]) $display("v %0t", $time);
        @(V.h.x) $display("h %0t", $time);
      end
    join)sv",
                          "a 2\np 4\ns 5\nv 7\nh 8\n");
}

TEST(VirtualInterfaceSim, AWaitEndsWhenAComponentsPartMakesItTrue) {
  ExpectThroughEachHandle("", R"sv(
    V.ps = 0;
    fork
      begin
        #1 V.arr[1] = 3; #1 V.ps.a = 1; #1 V.q.push_back(2); #1 V.aa["k"] = 1;
        #1 V.h.x = 4; #1 V.us.a = 7; #1 V.subs[1].us.a = 8;
      end
      begin
        wait (V.arr[1] == 3) $display("arr %0t", $time);
        wait (V.ps.a == 1) $display("ps %0t", $time);
        wait (V.q.size() > 0) $display("q %0t", $time);
        wait (V.aa.num() > 0) $display("aa %0t", $time);
        wait (V.h.x == 4) $display("h %0t", $time);
        wait (V.us.a == 7) $display("us %0t", $time);
        wait (V.subs[1].us.a == 8) $display("subs %0t", $time);
      end
    join)sv",
                          "arr 1\nps 2\nq 3\naa 4\nh 5\nus 6\nsubs 7\n");
}

TEST(VirtualInterfaceSim, AnEventASemaphoreAndAMailboxAreReached) {
  ExpectThroughEachHandle("int x;", R"sv(
    fork
      #1 -> V.ev;
      @(V.ev) $display("woke %0t %0d", $time, V.ev.triggered);
    join
    #1 fork
      #1 ->> V.ev;
      begin wait (V.ev.triggered); $display("wait %0t", $time); end
    join
    V.sem.get(1); $display("%0d", V.sem.try_get(1)); V.sem.put(2);
    $display("%0d", V.sem.try_get(2));
    V.mb.put(4); V.mb.put(5); V.mb.get(x); $display("%0d %0d", x, V.mb.num());
    V.mb.peek(V.arr[1]); $display("%0d", b.arr[1]);)sv",
                          "woke 1 1\nwait 3\n0\n1\n4 1\n5\n");
}

TEST(VirtualInterfaceSim, AComponentIsAnElementOrABoundOfASet) {
  ExpectThroughEachHandle("", R"sv(
    V.arr = '{1, 5, 9};
    $display("%0d %0d %0d %0d", 5 inside {V.arr}, 4 inside {V.arr},
             4 inside {[V.arr[0]:V.arr[1]]}, 6 inside {[V.arr[0]:V.arr[1]]});
    case (V.arr[1]) inside [V.arr[0]:4]: $display("low");
      [V.arr[1]:V.arr[2]]: $display("high"); endcase)sv",
                          "1 0 1 0\nhigh\n");
}

TEST(VirtualInterfaceSim, AForceHoldsAComponentUntilItsRelease) {
  for (std::string_view handle : {"v", "m"}) {
    ExpectThrough(handle, "", R"sv(
    V.vec = 1; force V.vec = 8'h55; V.vec = 2; $display("%h", b.vec);
    release V.vec; V.vec = 3; $display("%h", b.vec);
    assign V.vec = 8'h66; V.vec = 2; $display("%h", b.vec);
    deassign V.vec; V.vec = 4; $display("%h", b.vec);)sv",
                  "55\n03\n66\n04\n");
  }
}

TEST(VirtualInterfaceSim, PostponedOutputReadsAComponentsPart) {
  ExpectThroughEachHandle("", R"sv(
    V.ps = 0; V.us.a = 1; $strobe("s %0d", V.us.a); V.us.a = 2;
    #1 $monitor("m %0d %h", V.us.a, V.ps);
    #1 V.us.a = 3; #1 V.ps.b = 4; #1;)sv",
                          "s 2\nm 2 00\nm 3 00\nm 3 04\n");
}

TEST(VirtualInterfaceSim, AParameterOfTheInstanceIsRead) {
  ExpectThroughEachHandle("", R"sv(
    V.arr[1] = V.W; $display("%0d %0d", V.W + 1, b.arr[1]);)sv",
                          "22 21\n");
}

TEST(SignalBehindAVirtualInterface, AnAlwaysCombWritesItBesideTheHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(interface ifc;
  logic x;
endinterface
module top;
  ifc i();
  virtual ifc v;
  logic a = 0;
  initial v = i;
  always_comb if (a) v.x = a;
  initial begin
    #1 a = 1;
    #1 $display("%b", i.x);
  end
endmodule
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SignalBehindAVirtualInterface, DISABLED_ItIsWrittenBehindAnInputHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(interface ifc;
  logic x;
endinterface
class C;
  virtual ifc v;
endclass
module low(input var C h);
  initial #1 h.v.x = 1;
endmodule
module top;
  ifc i();
  C h = new;
  low u(h);
  initial h.v = i;
  initial #2 $display("%b", i.x);
endmodule
)",
                       f),
            "1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
