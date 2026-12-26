#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(EventControlSim, AnUnpackedArrayElementWakesItsEventControl) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m;\n"
                       "  logic c[2];\n"
                       "  int k = 0, w = 0, j = 1;\n"
                       "  always @(posedge c[0]) k++;\n"
                       "  always @(c[j]) w++;\n"
                       "  initial begin\n"
                       "    c[0] = 0; c[1] = 0;\n"
                       "    forever #5 begin c[0] = ~c[0]; c[1] = ~c[1]; end\n"
                       "  end\n"
                       "  initial #41 $display(\"%0d %0d\", k, w);\n"
                       "  initial #45 $finish;\n"
                       "endmodule\n",
                       f),
            "4 9\n$finish at time 45\n");
}

TEST(EventControlSim, AnArrayPortElementWakesTheInstancesEventControl) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module p(input logic c[2]);\n"
                       "  int k = 0;\n"
                       "  always @(posedge c[0]) k++;\n"
                       "  initial #41 $display(\"k=%0d\", k);\n"
                       "endmodule\n"
                       "module t;\n"
                       "  logic cs[2] = '{0, 0};\n"
                       "  always #5 cs[0] = ~cs[0];\n"
                       "  p u(cs);\n"
                       "  initial #45 $finish;\n"
                       "endmodule\n",
                       f),
            "k=4\n$finish at time 45\n");
}

TEST(EventControlSim, AUserMethodResumesOnTheMemberItReads) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class P;\n"
                 "  int status;\n"
                 "  int other;\n"
                 "  function int get_status(); return status; endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  P p = new;\n"
                 "  initial begin\n"
                 "    @(p.get_status());\n"
                 "    $display(\"woke %0t %0d\", $time, p.status);\n"
                 "  end\n"
                 "  initial begin\n"
                 "    #2 p.other = 5;\n"
                 "    #3 p.status = 7;\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "woke 5 7\n");
}

TEST(EventControlSim,
     DISABLED_AFunctionOfADynamicArrayResumesOnResizeAndElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int d[];\n"
                       "  function int count(int x[]); return x.size(); "
                       "endfunction\n"
                       "  function int first(int x[]);\n"
                       "    return x.size() > 0 ? x[0] : -1;\n"
                       "  endfunction\n"
                       "  initial begin\n"
                       "    @(count(d));\n"
                       "    $display(\"size %0t %0d\", $time, d.size());\n"
                       "    @(first(d));\n"
                       "    $display(\"elem %0t %0d\", $time, d[0]);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #2 d = new[3];\n"
                       "    #3 d[0] = 9;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "size 2 3\nelem 5 9\n");
}

TEST(EventControlSim, AWaitOnAMethodSummingMembersIsReleasedAtTheSum) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class H;\n"
                       "  int a, b;\n"
                       "  function int sum(); return a + b; endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  H h = new;\n"
                       "  initial begin\n"
                       "    wait (h.sum() == 20);\n"
                       "    $display(\"%0t\", $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 h.a = 10;\n"
                       "    #1 h.b = 10;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2\n");
}

TEST(EventControlSim, AWaitOnASystemFunctionOfAQueueIsReleasedByPushes) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  byte stream[$];\n"
                       "  initial begin\n"
                       "    wait ($bits(stream) > 60);\n"
                       "    $display(\"w %0t %0d\", $time, stream.size());\n"
                       "  end\n"
                       "  initial repeat (8) #1 stream.push_back(8'h1);\n"
                       "endmodule\n",
                       f),
            "w 8 8\n");
}

TEST(EventControlSim, DISABLED_AnEventOnASystemFunctionOfAQueueResumesOnAPush) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  byte stream[$];\n"
                       "  initial begin\n"
                       "    @($bits(stream));\n"
                       "    $display(\"e %0t\", $time);\n"
                       "  end\n"
                       "  initial repeat (8) #1 stream.push_back(8'h1);\n"
                       "endmodule\n",
                       f),
            "e 1\n");
}

TEST(EventControlSim, DISABLED_AMemberOfAReassignedHandleFollowsTheNewObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class Packet;\n"
                 "  int status;\n"
                 "endclass\n"
                 "module t;\n"
                 "  Packet p = new;\n"
                 "  Packet q = new;\n"
                 "  Packet old;\n"
                 "  initial begin\n"
                 "    old = p;\n"
                 "    fork\n"
                 "      begin @(p.status); $display(\"s %0t\", $time); end\n"
                 "      begin @p; $display(\"h %0t\", $time); end\n"
                 "      #10 p = q;\n"
                 "    join\n"
                 "  end\n"
                 "  initial begin\n"
                 "    #15 old.status = 3;\n"
                 "    #5 q.status = 4;\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "h 10\ns 20\n");
}

TEST(EventControlSim,
     DISABLED_AMemberAlreadyDifferentInTheNewObjectResumesAtOnce) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class Packet;\n"
                 "  int status;\n"
                 "endclass\n"
                 "module t;\n"
                 "  Packet p = new;\n"
                 "  Packet q = new;\n"
                 "  initial begin\n"
                 "    q.status = 5;\n"
                 "    fork\n"
                 "      begin @(p.status); $display(\"s %0t\", $time); end\n"
                 "      #10 p = q;\n"
                 "    join\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "s 10\n");
}

TEST(EventControlSim, AClockingInputEventFollowsTheSampledValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic clk = 0;\n"
                       "  logic d = 0;\n"
                       "  clocking cb @(posedge clk);\n"
                       "    input d;\n"
                       "  endclocking\n"
                       "  initial repeat (4) #5 clk = ~clk;\n"
                       "  initial #2 d = 1;\n"
                       "  initial begin\n"
                       "    @(cb.d);\n"
                       "    $display(\"%0t\", $time);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5\n");
}

TEST(EventControlSim, AnUnpackIntoTheArrayWakesItsReaders) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  byte q[$], d[], a[2];\n"
          "  logic [7:0] v;\n"
          "  initial begin\n"
          "    wait (q.size() == 2); $display(\"q %h %0d\", q[1], $time);\n"
          "  end\n"
          "  initial begin\n"
          "    wait (d.size() == 1); $display(\"d %h %0d\", d[0], $time);\n"
          "  end\n"
          "  initial begin #2 @(q[0]) $display(\"q0 %h\", q[0]); end\n"
          "  initial begin @(a[1]) $display(\"a1 %h\", a[1]); end\n"
          "  initial begin @(v) $display(\"v %h\", v); end\n"
          "  initial begin\n"
          "    #1 {>>{q}} = 16'h1122; {>>{d with [0:0]}} = 8'h33;\n"
          "    #2 {>>{q with [0:0]}} = 8'h44;\n"
          "    #1 {>>{a}} = 16'h0055;\n"
          "    #1 {>>{v}} = 8'h66;\n"
          "  end\n"
          "endmodule\n",
          f),
      "q 22 1\nd 33 1\nq0 44\na1 55\nv 66\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, APartSelectWakesOnlyWhenItsOwnBitsChange) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] v = 8'h00;\n"
                       "  int w1 = 0, w2 = 0;\n"
                       "  initial begin @(v[3:0]) w1 = $time; end\n"
                       "  initial begin @(v[4 +: 4]) w2 = $time; end\n"
                       "  initial begin\n"
                       "    #1 v[7:4] = 4'h3;\n"
                       "    #1 v[1] = 1'b1;\n"
                       "  end\n"
                       "  initial #5 $display(\"%0d %0d\", w1, w2);\n"
                       "endmodule\n",
                       f),
            "2 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AMethodWaitsOnMembersOfHandlesStructuresAndArrays) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class K; int x; endclass\n"
                 "  struct { int g; struct { int f; } in; } ms;\n"
                 "  K objs[2];\n"
                 "  int v = 0;\n"
                 "  class C;\n"
                 "    static K sh = new;\n"
                 "    K h = new;\n"
                 "    task own(); @(h.x) $write(\"h%0t \", $time); endtask\n"
                 "    task rest();\n"
                 "      @(ms.g or ms.in.f or objs[0].x or C::sh.x or v)\n"
                 "        $write(\"v%0t \", $time);\n"
                 "    endtask\n"
                 "  endclass\n"
                 "  C c = new;\n"
                 "  initial begin\n"
                 "    objs[0] = new;\n"
                 "    fork c.own(); c.rest(); join\n"
                 "  end\n"
                 "  initial begin #2 c.h.x = 1; #3 v = 1; end\n"
                 "endmodule\n",
                 f),
      "h2 v5 ");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AMemberNamedTriggeredOfNoEventIsAnOrdinaryOperand) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C; struct { logic triggered; } p; endclass\n"
                       "  struct { logic triggered; } s;\n"
                       "  C h = new;\n"
                       "  int v = 0;\n"
                       "  initial begin\n"
                       "    @(s.triggered or h.p.triggered or v)\n"
                       "      $display(\"%0t\", $time);\n"
                       "  end\n"
                       "  initial #3 v = 1;\n"
                       "endmodule\n",
                       f),
            "3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AStringThatGrowsPastAWordWakesItsWaiter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string s = \"a\";\n"
                       "  initial begin @(s) $display(\"%0t\", $time); end\n"
                       "  initial #3 s = \"abcdefghijklmnopq\";\n"
                       "endmodule\n",
                       f),
            "3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AStringMethodWakesWhatReadsItsStringWhenItChanges) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  string s = \"ab\", twice;\n"
                       "  int n = 0, len;\n"
                       "  byte c;\n"
                       "  always @(s) n++;\n"
                       "  always @* len = s.len();\n"
                       "  always_comb twice = {s, s};\n"
                       "  assign c = s[0];\n"
                       "  initial begin\n"
                       "    wait (s == \"101\");\n"
                       "    $display(\"waited %0t\", $time);\n"
                       "  end\n"
                       "  initial begin\n"
                       "    #1 s.putc(0, \"x\");\n"
                       "    #1 $display(\"%s %0d %0d %c\", s, n, len, c);\n"
                       "    s.putc(0, \"x\"); s.putc(9, \"y\"); s.putc(1, 0);\n"
                       "    #1 $display(\"%s %0d\", twice, n);\n"
                       "    s.itoa(-25);\n"
                       "    #1 $display(\"%s %0d %0d %c\", s, n, len, c);\n"
                       "    s.hextoa(255);\n"
                       "    #1 $display(\"%s %0d %0d %c\", s, n, len, c);\n"
                       "    s.octtoa(8);\n"
                       "    #1 $display(\"%s %0d %0d %c\", s, n, len, c);\n"
                       "    s.bintoa(5);\n"
                       "    #1 $display(\"%s %0d %0d %c\", s, n, len, c);\n"
                       "    s.realtoa(2.25);\n"
                       "    #1 $display(\"%s %0d %0d %c\", s, n, len, c);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "xb 1 2 x\n"
            "xbxb 1\n"
            "-25 2 3 -\n"
            "ff 3 2 f\n"
            "10 4 2 1\n"
            "waited 6\n"
            "101 5 3 1\n"
            "2.25 6 4 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AStaticPropertyOfAPackagesClassWakesItsWaiter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  class C; static int x; endclass\n"
                       "endpackage\n"
                       "module t;\n"
                       "  initial begin @(p::C::x) $display(\"%0t\", $time);\n"
                       "  end\n"
                       "  initial #3 p::C::x = 1;\n"
                       "endmodule\n",
                       f),
            "3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

struct ObjectArrayChange {
  std::string_view member;
  std::string_view setup;
  std::string_view read;
  std::string_view change;
};

constexpr ObjectArrayChange kObjectArrayChanges[] = {
    {"int q [$][$];", "h.q.push_back('{2})", "h.q[0][0]",
     "h.q[0].push_front(9)"},
    {"int w [2][$];", "h.w[1].push_back(2)", "h.w[1][0]",
     "h.w[1].push_front(9)"},
    {"int a [string][$];", "h.a[\"k\"].push_back(2)", "h.a[\"k\"][0]",
     "h.a[\"k\"].push_front(9)"},
    {"int q [$][$]; function void put(int v); q[0].push_front(v); "
     "endfunction",
     "h.q.push_back('{2})", "h.q[0][0]", "h.put(9)"},
};

TEST(EventControlSim, AnArrayWithinAnObjectsArrayWakesItsEventControl) {
  for (const ObjectArrayChange& nested : kObjectArrayChanges) {
    const std::string kSource = std::format(
        "module t;\n"
        "  class C; {} endclass\n"
        "  C h = new;\n"
        "  initial begin\n"
        "    {};\n"
        "    #2 {};\n"
        "  end\n"
        "  initial #1 @({}) $display(\"%0d at %0t\", {}, $time);\n"
        "endmodule\n",
        nested.member, nested.setup, nested.change, nested.read, nested.read);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "9 at 2\n") << kSource;
    EXPECT_FALSE(f.diag.HasErrors()) << kSource;
  }
}

TEST(EventControlSim, AMethodOfAQueuesSliceWakesOnAnElementOfTheSlice) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int q[$] = '{1, 2, 3, 4};\n"
                       "  initial begin\n"
                       "    #5 q[3] = 9;\n"
                       "    #5 q[1] = 60;\n"
                       "  end\n"
                       "  initial @(q[0:1].sum())\n"
                       "    $display(\"%0d at %0t\", q[0:1].sum(), $time);\n"
                       "endmodule\n",
                       f),
            "61 at 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AnElementOfAnObjectsFixedArrayWakesItsEventControl) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class C; int n [3]; logic b [2]; endclass\n"
          "  C h = new;\n"
          "  initial begin\n"
          "    #1 h.n[0] = 5;\n"
          "    #1 h.n[1] = 9;\n"
          "    #1 h.b[0] = 1;\n"
          "    #1 h.b[1] = 1;\n"
          "  end\n"
          "  initial @(h.n[1]) $display(\"%0d at %0t\", h.n[1], $time);\n"
          "  initial @(posedge h.b[1]) $display(\"edge at %0t\", $time);\n"
          "endmodule\n",
          f),
      "9 at 2\nedge at 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AMemberOfAPackedStructureWakesItsEventControl) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
module t;
  struct packed {logic [1:0] f; logic g;} s = 3'b000;
  logic q = 0;
  string a, l, i;
  always @(s.g) a = {a, $sformatf(" %0t", $time)};
  always @(q or s.f) l = {l, $sformatf(" %0t", $time)};
  initial begin @(s.f); i = {i, $sformatf(" %0t", $time)}; end
  initial begin
    #1 s.f = 2;
    #1 s.g = 1;
    #1 s.g = 1;
    #1 q = 1;
    #1 s = 3'b001;
    #1 s = 3'b010;
    #1 $display("always%s, list%s, initial%s", a, l, i);
  end
endmodule
)",
                       f),
            "always 2 6, list 1 4 5 6, initial 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, MembersOfAnUnpackedStructureWakeTheirEventControls) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
module t;
  typedef struct packed {logic [3:0] a, b;} ps_t;
  typedef struct {int n; string s; real r; ps_t p; int v[2];} us_t;
  us_t u = '{0, "", 0.0, 8'h00, '{0, 0}};
  string n, s, r, b, v;
  always @(u.n) n = {n, $sformatf(" %0t", $time)};
  always @(u.s) s = {s, $sformatf(" %0t", $time)};
  always @(u.r) r = {r, $sformatf(" %0t", $time)};
  always @(u.p.b) b = {b, $sformatf(" %0t", $time)};
  always @(u.v[1]) v = {v, $sformatf(" %0t", $time)};
  initial begin
    #1 u.n = 3;
    #1 u.s = "x";
    #1 u.r = 0.5;
    #1 u.p.a = 1;
    #1 u.p.b = 1;
    #1 u.v[0] = 1;
    #1 u.v[1] = 1;
    #1 u.n = 3;
    #1 $display("n%s, s%s, r%s, b%s, v%s", n, s, r, b, v);
  end
endmodule
)",
                       f),
            "n 1, s 2, r 3, b 5, v 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AnEdgeOfAStructuresMemberWakesItsEventControl) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
module t;
  struct packed {logic [1:0] f; logic g;} s = 3'b000;
  string p, n, e, k, l;
  always @(posedge s.g) p = {p, $sformatf(" %0t", $time)};
  always @(negedge s.g) n = {n, $sformatf(" %0t", $time)};
  always @(edge s.g) e = {e, $sformatf(" %0t", $time)};
  always_ff @(posedge s.g) k <= {k, $sformatf(" %0t", $time)};
  always @(posedge s.f) l = {l, $sformatf(" %0t", $time)};
  initial begin
    #1 s.f = 2'b10;
    #1 s.g = 1;
    #1 s.f = 2'b11;
    #1 s.g = 0;
    #1 s.g = 'x;
    #1 s.g = 1;
    #1 $display("p%s, n%s, e%s, k%s, l%s", p, n, e, k, l);
  end
endmodule
)",
                       f),
            "p 2 5 6, n 4, e 2 4 5 6, k 2 5 6, l 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AMemberOfAnElementAndANestedMemberWakeTheirControls) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
module t;
  struct packed {logic [3:0] f; logic g;} a[2] = '{5'b0, 5'b0};
  typedef struct {int g; int h;} in_t;
  typedef struct {int x; in_t s;} out_t;
  out_t u, m[2][2];
  int j = 0;
  string e, i, n, w;
  always @(a[1].g) e = {e, $sformatf(" %0t", $time)};
  always @(a[j].f) i = {i, $sformatf(" %0t", $time)};
  always @(u.s.g) n = {n, $sformatf(" %0t", $time)};
  always @(m[1][0].s.h) w = {w, $sformatf(" %0t", $time)};
  initial begin
    #1 a[0].g = 1;
    #1 a[1].g = 1;
    #1 a[0].f = 3;
    #1 j = 1;
    #1 a[0].f = 4;
    #1 a[1].f = 5;
    #1 u.x = 1;
    #1 u.s.h = 1;
    #1 u.s.g = 1;
    #1 m[1][1].s.h = 1;
    #1 m[1][0].s.h = 1;
    #1 $display("e%s, i%s, n%s, w%s", e, i, n, w);
  end
endmodule
)",
                       f),
            "e 2, i 3 4 6, n 9, w 11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AMemberOfANetAndOneNamedThroughAScopeWakeTheirControls) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
package pk;
  typedef struct packed {logic f, g;} s_t;
  s_t v = 2'b00;
endpackage
interface ifc; pk::s_t v = 2'b00; endinterface
module sub; pk::s_t v = 2'b00; endmodule
module t;
  pk::s_t v = 2'b00, d = 2'b00;
  wire pk::s_t n;
  assign n = d;
  sub u();
  ifc i();
  if (1) begin : g pk::s_t v = 2'b00; end
  string s[7];
  always @(n.g) if ($time > 0) s[0] = {s[0], $sformatf(" %0t", $time)};
  always @(t.v.g) s[1] = {s[1], $sformatf(" %0t", $time)};
  always @(u.v.g) s[2] = {s[2], $sformatf(" %0t", $time)};
  always @(i.v.g) s[3] = {s[3], $sformatf(" %0t", $time)};
  always @(g.v.g) s[4] = {s[4], $sformatf(" %0t", $time)};
  always @(pk::v.g) s[5] = {s[5], $sformatf(" %0t", $time)};
  always @($root.t.u.v.g) s[6] = {s[6], $sformatf(" %0t", $time)};
  initial begin
    #1 d.f = 1; v.f = 1; u.v.f = 1; i.v.f = 1; g.v.f = 1; pk::v.f = 1;
    #1 d.g = 1;
    #1 v.g = 1;
    #1 u.v.g = 1;
    #1 i.v.g = 1;
    #1 g.v.g = 1;
    #1 pk::v.g = 1;
    #1 foreach (s[k]) $write("%s,", s[k]);
  end
endmodule
)",
                       f),
            " 2, 3, 4, 5, 6, 7, 4,");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AMemberOfAUnionWakesItsEventControlWhileIffHolds) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
module t;
  typedef struct packed {logic [3:0] a, b;} ps_t;
  union packed {logic [7:0] w; ps_t p;} u = 8'h00;
  union {int i; int j;} x;
  string a, b, j;
  always @(u.p.a) a = {a, $sformatf(" %0t", $time)};
  always @(u.p.b iff u.p.a == 1) b = {b, $sformatf(" %0t", $time)};
  always @(x.j) if ($time > 0) j = {j, $sformatf(" %0t", $time)};
  initial begin
    #1 u.w = 8'h01;
    #1 u.w = 8'h11;
    #1 u.p.b = 4'h2;
    #1 x.i = 4;
    #1 $display("a%s, b%s, j%s", a, b, j);
  end
endmodule
)",
                       f),
            "a 2, b 3, j 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, MembersOfPortsAndArgumentsWakeTheirEventControls) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
package pk; typedef struct packed {logic f, g;} s_t; endpackage
module sub(input pk::s_t in, output pk::s_t out, inout wire pk::s_t io);
  string i, o, n;
  assign out = in;
  always @(in.g) if ($time > 0) i = {i, $sformatf(" %0t", $time)};
  always @(out.g) if ($time > 0) o = {o, $sformatf(" %0t", $time)};
  always @(io.g) if ($time > 0) n = {n, $sformatf(" %0t", $time)};
endmodule
module t;
  pk::s_t s = 2'b00;
  wire pk::s_t w, io;
  assign io = s;
  sub u(s, w, io);
  string r;
  task automatic follow(ref pk::s_t x);
    @(x.g) r = {r, $sformatf(" %0t", $time)};
  endtask
  initial follow(s);
  initial begin
    #1 s.f = 1;
    #1 s.g = 1;
    #1 $display("in%s, out%s, inout%s, ref%s", u.i, u.o, u.n, r);
  end
endmodule
)",
                       f),
            "in 2, out 2, inout 2, ref 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AMemberOfALocalStructureThatHidesAPropertyWakesItsWait) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
module t;
  typedef struct packed {logic f, g;} s_t;
  class K;
    int st;
    task run;
      s_t st = 2'b00;
      fork begin #1 st.f = 1; #1 st.g = 1; end join_none
      @(st.g) $display("local at %0t", $time);
    endtask
  endclass
  K k = new;
  initial k.run;
endmodule
)",
                       f),
            "local at 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AnElementNamedThroughAScopeWakesItsEventControl) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
package pk;
  typedef struct packed {logic f, g;} s_t;
  s_t arr[2] = '{2'b00, 2'b00};
  int q[$] = '{1, 2};
  int x = 0;
endpackage
module sub; pk::s_t arr[2] = '{2'b00, 2'b00}; endmodule
module t;
  sub u();
  string s[5];
  always @(u.arr[1].g) s[0] = {s[0], $sformatf(" %0t", $time)};
  always @(u.arr[1]) s[1] = {s[1], $sformatf(" %0t", $time)};
  always @(pk::arr[1].g) s[2] = {s[2], $sformatf(" %0t", $time)};
  always @(pk::q[1]) s[3] = {s[3], $sformatf(" %0t", $time)};
  always @(pk::x + 1) s[4] = {s[4], $sformatf(" %0t", $time)};
  initial begin
    #1 u.arr[0].g = 1;
    #1 u.arr[1].f = 1;
    #1 u.arr[1].g = 1;
    #1 pk::arr[0].g = 1;
    #1 pk::arr[1].f = 1;
    #1 pk::arr[1].g = 1;
    #1 pk::q[0] = 5;
    #1 pk::q[1] = 5;
    #1 pk::x = 2;
    #1 foreach (s[k]) $write("%s,", s[k]);
  end
endmodule
)",
                       f),
            " 3, 2 3, 6, 8, 9,");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AMemberClocksAnAssertionAndACovergroup) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
module t;
  struct packed {logic d, clk;} s = 2'b00;
  int n = 0;
  assert property (@(posedge s.clk) s.d) n++;
  covergroup cg @(posedge s.clk);
    coverpoint n { bins hit[] = {0, 1, 2}; }
  endgroup
  cg g = new;
  initial begin
    repeat (2) begin
      #1 s.d = 1;
      #1 s.clk = 1;
      #1 s.clk = 0;
      s.d = 0;
    end
    #1 $display("%0d passes, %0.2f covered", n, g.get_coverage());
  end
endmodule
)",
                       f),
            "2 passes, 66.67 covered\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EventControlSim, AMemberInsideAnotherExpressionIsFollowedByItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(
module t;
  struct packed {logic [1:0] f; logic g;} s = 3'b000;
  logic q = 0, c, d;
  string b, e, w;
  always @(s.f[0]) b = {b, $sformatf(" %0t", $time)};
  always @(s.g | q) e = {e, $sformatf(" %0t", $time)};
  always_comb c = s.g;
  always @* d = ~s.g;
  initial begin wait (s.g); w = {w, $sformatf(" %0t", $time)}; end
  initial begin
    #1 s.f = 2;
    #1 s.f = 3;
    #1 s.g = 1;
    #1 q = 1;
    #1 $display("bit%s, or%s, wait%s, %b %b", b, e, w, c, d);
  end
endmodule
)",
                       f),
            "bit 2, or 3, wait 3, 1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
