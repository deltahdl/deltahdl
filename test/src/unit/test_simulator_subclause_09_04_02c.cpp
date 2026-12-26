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

}  // namespace
