#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(SetRandstateRun, TheStateInstalledOnAnObjectSetsWhatItDrawsNext) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class Packet;\n"
      "    rand bit [15:0] payload;\n"
      "  endclass\n"
      "  Packet a, b, c;\n"
      "  string s, t;\n"
      "  int i, k, replayed = 0, continued = 0, reads_back, kept;\n"
      "  bit [15:0] sa[4], sr[4], sb[4];\n"
      "  initial begin\n"
      "    a = new; b = new; c = new;\n"
      "    a.srandom(3); b.srandom(8); c.srandom(8);\n"
      "    for (i = 0; i < 2; i++) k = a.randomize();\n"
      "    s = a.get_randstate();\n"
      "    for (i = 0; i < 4; i++) begin k = a.randomize(); sa[i] = a.payload; "
      "end\n"
      "    a.set_randstate(s);\n"
      "    for (i = 0; i < 4; i++) begin k = a.randomize(); sr[i] = a.payload; "
      "end\n"
      "    for (i = 0; i < 4; i++) if (sa[i] == sr[i]) replayed++;\n"
      "    for (i = 0; i < 2; i++) k = b.randomize();\n"
      "    for (i = 0; i < 2; i++) k = c.randomize();\n"
      "    t = c.get_randstate();\n"
      "    b.set_randstate(s);\n"
      "    for (i = 0; i < 4; i++) begin k = b.randomize(); sb[i] = b.payload; "
      "end\n"
      "    for (i = 0; i < 4; i++) if (sa[i] == sb[i]) continued++;\n"
      "    b.set_randstate(s);\n"
      "    reads_back = b.get_randstate() == s;\n"
      "    kept = c.get_randstate() == t;\n"
      "    $display(\"%0d %0d %0d %0d\", replayed, continued, reads_back, "
      "kept);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4 4 1 1\n");
}

TEST(SetRandstateRun, TheStateInstalledOnTheProcessOrAThreadSetsWhatItDraws) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  process p;\n"
      "  string s, t, t2;\n"
      "  int i, k, replayed = 0, continued = 0, kept;\n"
      "  int unsigned ua[4], ur[4], uc[4];\n"
      "  initial begin\n"
      "    p = process::self();\n"
      "    for (i = 0; i < 2; i++) k = $urandom;\n"
      "    s = p.get_randstate();\n"
      "    for (i = 0; i < 4; i++) ua[i] = $urandom;\n"
      "    p.set_randstate(s);\n"
      "    for (i = 0; i < 4; i++) ur[i] = $urandom;\n"
      "    for (i = 0; i < 4; i++) if (ua[i] == ur[i]) replayed++;\n"
      "    t = p.get_randstate();\n"
      "    fork\n"
      "      begin\n"
      "        automatic process q = process::self();\n"
      "        q.set_randstate(s);\n"
      "        for (int j = 0; j < 4; j++) uc[j] = $urandom;\n"
      "      end\n"
      "    join\n"
      "    for (i = 0; i < 4; i++) if (ua[i] == uc[i]) continued++;\n"
      "    t2 = p.get_randstate();\n"
      "    p.set_randstate(t);\n"
      "    fork\n"
      "      begin\n"
      "        for (int j = 0; j < 4; j++) k = $urandom;\n"
      "      end\n"
      "    join\n"
      "    kept = p.get_randstate() == t2;\n"
      "    $display(\"%0d %0d %0d\", replayed, continued, kept);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4 4 1\n");
}

TEST(SetRandstateRun, AThisQualifiedCallRestoresTheObjectsState) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class P;\n"
      "    rand bit [15:0] v;\n"
      "    function string got_this(); return this.get_randstate(); "
      "endfunction\n"
      "    function string got_bare(); return get_randstate(); endfunction\n"
      "    function void put_this(string s); this.set_randstate(s); "
      "endfunction\n"
      "    function void put_bare(string s); set_randstate(s); endfunction\n"
      "  endclass\n"
      "  initial begin\n"
      "    static P o = new;\n"
      "    string s;\n"
      "    bit [15:0] first;\n"
      "    static int same = 0;\n"
      "    o.srandom(5);\n"
      "    repeat (8) begin\n"
      "      s = o.get_randstate();\n"
      "      void'(o.randomize());\n"
      "      first = o.v;\n"
      "      void'(o.randomize());\n"
      "      o.put_this(s);\n"
      "      void'(o.randomize());\n"
      "      if (o.v == first) same++;\n"
      "    end\n"
      "    $display(\"%0d\", same);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "8\n");
}

TEST(SetRandstateRun, DISABLED_AnUnqualifiedCallRestoresTheObjectsState) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  class P;\n"
      "    rand bit [15:0] v;\n"
      "    function string got_this(); return this.get_randstate(); "
      "endfunction\n"
      "    function string got_bare(); return get_randstate(); endfunction\n"
      "    function void put_this(string s); this.set_randstate(s); "
      "endfunction\n"
      "    function void put_bare(string s); set_randstate(s); endfunction\n"
      "  endclass\n"
      "  initial begin\n"
      "    static P o = new;\n"
      "    string s;\n"
      "    bit [15:0] first;\n"
      "    static int same = 0;\n"
      "    o.srandom(5);\n"
      "    repeat (8) begin\n"
      "      s = o.get_randstate();\n"
      "      void'(o.randomize());\n"
      "      first = o.v;\n"
      "      void'(o.randomize());\n"
      "      o.put_bare(s);\n"
      "      void'(o.randomize());\n"
      "      if (o.v == first) same++;\n"
      "    end\n"
      "    $display(\"%0d\", same);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "8\n");
}

TEST(SetRandstateRun, AMethodSeedsAndRestoresTheObjectItsPropertyHolds) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class C;\n"
          "  rand bit [31:0] v;\n"
          "endclass\n"
          "class D;\n"
          "  C c = new;\n"
          "  function bit seeded(C other);\n"
          "    c.srandom(7);\n"
          "    other.srandom(7);\n"
          "    void'(c.randomize());\n"
          "    void'(other.randomize());\n"
          "    return c.v == other.v;\n"
          "  endfunction\n"
          "  function bit replayed();\n"
          "    string s;\n"
          "    bit [31:0] first;\n"
          "    s = c.get_randstate();\n"
          "    void'(c.randomize());\n"
          "    first = c.v;\n"
          "    void'(c.randomize());\n"
          "    c.set_randstate(s);\n"
          "    void'(c.randomize());\n"
          "    return c.v == first;\n"
          "  endfunction\n"
          "endclass\n"
          "module t;\n"
          "  C c = new, other = new;\n"
          "  D d = new;\n"
          "  string held;\n"
          "  bit a, b;\n"
          "  initial begin\n"
          "    held = c.get_randstate();\n"
          "    a = d.seeded(other);\n"
          "    b = d.replayed();\n"
          "    $display(\"%0d %0d %0d\", a, b, c.get_randstate() == held);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SetRandstateRun, SuperAndABaseScopeReachTheRunningObjectsGenerator) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class B;\n"
          "  rand bit [31:0] v;\n"
          "endclass\n"
          "class D extends B;\n"
          "  function void seed(int s); super.srandom(s); endfunction\n"
          "  function string state(); return super.get_randstate(); "
          "endfunction\n"
          "  function void restore(string s); super.set_randstate(s); "
          "endfunction\n"
          "endclass\n"
          "class E extends B;\n"
          "  function void seed(int s); B::srandom(s); endfunction\n"
          "  function string state(); return B::get_randstate(); endfunction\n"
          "  function void restore(string s); B::set_randstate(s); "
          "endfunction\n"
          "endclass\n"
          "module t;\n"
          "  D d = new;\n"
          "  E e = new;\n"
          "  string held_d, held_e;\n"
          "  bit [31:0] first;\n"
          "  initial begin\n"
          "    d.seed(7);\n"
          "    e.seed(7);\n"
          "    held_d = d.state();\n"
          "    held_e = e.state();\n"
          "    $display(\"%0d %0d\", held_d == d.get_randstate(), held_e == "
          "e.get_randstate());\n"
          "    void'(d.randomize());\n"
          "    void'(e.randomize());\n"
          "    first = d.v;\n"
          "    $display(\"%0d\", e.v == first);\n"
          "    void'(d.randomize());\n"
          "    void'(e.randomize());\n"
          "    $display(\"%0d %0d\", d.v == first, e.v == first);\n"
          "    d.restore(held_d);\n"
          "    e.restore(held_e);\n"
          "    void'(d.randomize());\n"
          "    void'(e.randomize());\n"
          "    $display(\"%0d %0d\", d.v == first, e.v == first);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 1\n1\n0 0\n1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
