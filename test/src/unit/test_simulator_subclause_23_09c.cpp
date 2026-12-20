#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct Place {
  std::string_view opening;
  std::string_view closing;
};

constexpr Place kModule = {.opening = "module m;\n", .closing = ""};

constexpr Place kPlaces[] = {
    kModule,
    {.opening = "", .closing = "module m;\n"},
    {.opening = "package pk;\n",
     .closing = "endpackage\nmodule m;\n  import pk::*;\n"},
};

void ExpectIn(const Place& place, std::string_view declarations,
              std::string_view run, std::string_view expected) {
  std::string design(place.opening);
  design.append(declarations)
      .append(place.closing)
      .append("  D d = new;\n  initial begin\n")
      .append(run)
      .append("  end\nendmodule\n");
  SCOPED_TRACE(design);
  SimFixture f;
  EXPECT_EQ(RunCapture(design, f), expected);
  EXPECT_FALSE(f.diag.HasErrors());
}

void ExpectInEachPlace(std::string_view declarations, std::string_view run,
                       std::string_view expected) {
  for (const Place& place : kPlaces)
    ExpectIn(place, declarations, run, expected);
}

constexpr std::string_view kHidingProperties[] = {
    "int a [2] = '{5, 6};",        "int a [$] = {5, 6};",
    "int a [] = '{5, 6};",         "int a [int] = '{1: 6};",
    "string a = \"xyz\";",         "int a = 99;",
    "static int a [2] = '{5, 6};", "bit [1:0][3:0] a = 8'h65;",
};

TEST(BaseClassMethodNames, ReadASelectOfTheOuterVector) {
  for (std::string_view property : kHidingProperties) {
    ExpectInEachPlace(std::string("logic [7:0] a = 8'h82;\n"
                                  "class B;\n"
                                  "  function int one(); return a[1]; "
                                  "endfunction\n"
                                  "  function int high(); return a[7:4]; "
                                  "endfunction\n"
                                  "  function int up(); return a[1+:3]; "
                                  "endfunction\n"
                                  "endclass\n"
                                  "class D extends B;\n  ")
                          .append(property)
                          .append("\nendclass\n"),
                      "    $display(\"%0d %0d %0d\", d.one(), d.high(), "
                      "d.up());\n",
                      "1 8 1\n");
  }
}

TEST(BaseClassMethodNames, WriteASelectOfTheOuterVector) {
  for (std::string_view property : kHidingProperties) {
    ExpectInEachPlace(std::string("logic [7:0] a = 0;\n"
                                  "class B;\n"
                                  "  function void set(); a[0] = 1; "
                                  "endfunction\n"
                                  "  task later(); a[3:2] <= 2'b11; endtask\n"
                                  "  function void add(); a[7:4] += 4'd1; "
                                  "a[6]++; endfunction\n"
                                  "endclass\n"
                                  "class D extends B;\n  ")
                          .append(property)
                          .append("\nendclass\n"),
                      "    d.set(); $display(\"%h\", a);\n"
                      "    d.later(); #1 $display(\"%h\", a);\n"
                      "    d.add(); $display(\"%h\", a);\n",
                      "01\n0d\n5d\n");
  }
}

TEST(BaseClassMethodNames, WriteABitOfAnElementOfTheOuterPackedArray) {
  for (std::string_view property : kHidingProperties) {
    ExpectInEachPlace(std::string("logic [1:0][3:0] a = 0;\n"
                                  "class B;\n"
                                  "  function void set(); a[1][2] = 1; "
                                  "endfunction\n"
                                  "  function int get(); return a[1]; "
                                  "endfunction\n"
                                  "endclass\n"
                                  "class D extends B;\n  ")
                          .append(property)
                          .append("\nendclass\n"),
                      "    d.set(); $display(\"%h %0d\", a, d.get());\n",
                      "40 4\n");
  }
}

TEST(BaseClassMethodNames, LeaveTheDerivedClassesPropertyAsItWas) {
  ExpectInEachPlace(
      "logic [7:0] a = 0;\n"
      "class B;\n"
      "  function void set(); a[1] = 1; endfunction\n"
      "endclass\n"
      "class D extends B;\n"
      "  int a [2] = '{5, 6};\n"
      "  function int own(); return a[1]; endfunction\n"
      "endclass\n",
      "    d.set(); $display(\"%h %0d %0d\", a, d.own(), d.a[0]);\n",
      "02 6 5\n");
}

TEST(BaseClassMethodNames, FormatTheOuterVariable) {
  for (std::string_view property : kHidingProperties) {
    ExpectInEachPlace(std::string("int a = 37;\n"
                                  "class B;\n"
                                  "  function string show(); return "
                                  "$sformatf(\"%p\", a); endfunction\n"
                                  "endclass\n"
                                  "class D extends B;\n  ")
                          .append(property)
                          .append("\nendclass\n"),
                      "    $display(\"%s\", d.show());\n", "37\n");
  }
}

TEST(BaseClassMethodNames, StreamTheOuterVector) {
  for (std::string_view property :
       {"string a = \"xyz\";", "struct { string s; int n; } a;",
        "int a [2] = '{5, 6};", "int a [$] = {5, 6};"}) {
    ExpectInEachPlace(std::string("logic [15:0] a = 16'h1234;\n"
                                  "class B;\n"
                                  "  function logic [15:0] swap(); return "
                                  "{<<8{a}}; endfunction\n"
                                  "  function void put(); {>>{a}} = 16'hBEEF; "
                                  "endfunction\n"
                                  "endclass\n"
                                  "class D extends B;\n  ")
                          .append(property)
                          .append("\nendclass\n"),
                      "    $display(\"%h\", d.swap());\n"
                      "    d.put(); $display(\"%h\", a);\n",
                      "3412\nbeef\n");
  }
}

TEST(BaseClassMethodNames, TriggerAndAwaitTheOuterEvent) {
  ExpectInEachPlace(
      "event e;\n"
      "class B;\n"
      "  task fire(); -> e; endtask\n"
      "  task hear(); @e; $display(\"heard\"); endtask\n"
      "  function bit seen(); return e.triggered; endfunction\n"
      "endclass\n"
      "class D extends B;\n"
      "  event e;\n"
      "endclass\n",
      "    fork\n"
      "      d.hear();\n"
      "      begin #1 -> e; $display(\"%0d %0d\", d.seen(), d.e.triggered); "
      "end\n"
      "    join\n"
      "    fork\n"
      "      begin @e; $display(\"outer\"); end\n"
      "      #1 d.fire();\n"
      "    join\n",
      "1 0\nheard\nouter\n");
}

TEST(BaseClassMethodNames, CallAMethodOfTheOuterHandle) {
  ExpectInEachPlace(
      "class S; function int status(); return 5; endfunction endclass\n"
      "S h = new;\n"
      "class B;\n"
      "  function int get(); return h.status(); endfunction\n"
      "endclass\n"
      "class D extends B;\n"
      "  process h;\n"
      "endclass\n",
      "    $display(\"%0d\", d.get());\n", "5\n");
}

TEST(BaseClassMethodNames, NameTheTypeOfTheirOwnProperty) {
  ExpectInEachPlace(
      "class B;\n"
      "  int q;\n"
      "  int r [2];\n"
      "  function string whole(); return $typename(q); endfunction\n"
      "  function string element(); return $typename(r[0]); endfunction\n"
      "endclass\n"
      "class D extends B;\n"
      "  byte q;\n"
      "  byte r [2];\n"
      "  function string own(); return $typename(q); endfunction\n"
      "endclass\n",
      "    $display(\"%s %s %s\", d.whole(), d.element(), d.own());\n",
      "int int byte\n");
}

TEST(BaseClassMethodNames, ConstructAndSampleTheOuterCovergroup) {
  ExpectIn(kModule,
           "bit x = 1;\n"
           "covergroup outer_t; coverpoint x { bins one = {1}; } endgroup\n"
           "outer_t cg;\n"
           "class B;\n"
           "  function void build(); cg = new; endfunction\n"
           "  function void take(); cg.sample(); endfunction\n"
           "endclass\n"
           "class D extends B;\n"
           "  bit y = 1;\n"
           "  covergroup cg; coverpoint y { bins one = {1}; } endgroup\n"
           "  function new(); cg = new; endfunction\n"
           "endclass\n",
           "    d.build(); d.take();\n"
           "    $display(\"%0d %0d\", cg.get_coverage() > 99.0,\n"
           "             d.cg.get_coverage() > 99.0);\n"
           "    d.cg.sample();\n"
           "    $display(\"%0d\", d.cg.get_coverage() > 99.0);\n",
           "1 0\n1\n");
}

TEST(CovergroupItemNames, ReadThePropertiesOfTheClassThatDeclaresThem) {
  for (std::string_view kind : {"", "static "}) {
    std::string declarations = "class B;\n  ";
    declarations.append(kind)
        .append(
            "bit [3:0] a = 1;\n"
            "  bit on = 1;\n"
            "  const int lo = 1;\n"
            "  covergroup cg;\n"
            "    cp: coverpoint a iff (on) { bins one = {lo}; }\n"
            "  endgroup\n"
            "  function new(); cg = new; endfunction\n"
            "endclass\n"
            "class D extends B;\n  ")
        .append(kind)
        .append(
            "bit [3:0] a = 2;\n"
            "  bit on = 0;\n"
            "  const int lo = 2;\n"
            "endclass\n");
    ExpectInEachPlace(declarations,
                      "    d.cg.sample();\n"
                      "    $display(\"%0.0f\", d.cg.get_inst_coverage());\n",
                      "100\n");
  }
}

TEST(CovergroupItemNames, ReadTheOuterVariablesTheirClassDoesNotDeclare) {
  ExpectInEachPlace(
      "bit [3:0] x = 5;\n"
      "bit en = 1;\n"
      "class B;\n"
      "  covergroup cg;\n"
      "    cp: coverpoint x iff (en) { bins five = {5}; }\n"
      "    cq: coverpoint x;\n"
      "  endgroup\n"
      "  function new(); cg = new; endfunction\n"
      "endclass\n"
      "class D extends B;\n"
      "  bit [1:0] x = 2;\n"
      "  bit en = 0;\n"
      "endclass\n",
      "    int n, t;\n"
      "    d.cg.sample();\n"
      "    void'(d.cg.cq.get_inst_coverage(n, t));\n"
      "    $display(\"%0.0f %0d %0d\", d.cg.cp.get_inst_coverage(), n, t);\n",
      "100 1 16\n");
}

TEST(CovergroupItemNames, WaitForTheEventOfTheClassThatDeclaresThem) {
  ExpectInEachPlace(
      "bit clk;\n"
      "class B;\n"
      "  bit tick;\n"
      "  bit v = 1;\n"
      "  covergroup p @(posedge tick); coverpoint v { bins one = {1}; } "
      "endgroup\n"
      "  covergroup q @(posedge clk); coverpoint v { bins one = {1}; } "
      "endgroup\n"
      "  function new(); p = new; q = new; endfunction\n"
      "  function void raise(); tick = 1; endfunction\n"
      "endclass\n"
      "class D extends B;\n"
      "  bit tick;\n"
      "  bit clk;\n"
      "endclass\n",
      "    #1 d.tick = 1; d.clk = 1;\n"
      "    #1 $display(\"%0.0f %0.0f\", d.p.get_inst_coverage(),\n"
      "                d.q.get_inst_coverage());\n"
      "    d.raise(); clk = 1;\n"
      "    #1 $display(\"%0.0f %0.0f\", d.p.get_inst_coverage(),\n"
      "                d.q.get_inst_coverage());\n",
      "0 0\n100 100\n");
}

TEST(CovergroupItemNames, TakeArgumentsAndOptionsFromTheirOwnClass) {
  ExpectInEachPlace(
      "class B;\n"
      "  int n = 2;\n"
      "  int lim = 2;\n"
      "  covergroup cg (int arg) with function sample(int s);\n"
      "    option.at_least = lim;\n"
      "    coverpoint s { bins two = {arg}; }\n"
      "  endgroup\n"
      "  function new(); cg = new(n); endfunction\n"
      "  function void take(); cg.sample(n); endfunction\n"
      "endclass\n"
      "class D extends B;\n"
      "  int n = 3;\n"
      "  int lim = 1;\n"
      "endclass\n",
      "    d.take(); $display(\"%0.0f\", d.cg.get_inst_coverage());\n"
      "    d.take(); $display(\"%0.0f\", d.cg.get_inst_coverage());\n",
      "0\n100\n");
}

TEST(CovergroupItemNames, KeepTheirClassInADerivedCovergroup) {
  ExpectInEachPlace(
      "class B;\n"
      "  bit [3:0] a = 1;\n"
      "  bit on = 1;\n"
      "  int lim = 2;\n"
      "  bit tick;\n"
      "  covergroup cg @(posedge tick);\n"
      "    option.at_least = lim;\n"
      "    ca: coverpoint a iff (on) { bins one = {1}; }\n"
      "    cb: coverpoint on { bins set = {1}; }\n"
      "    cx: cross ca, cb iff (on);\n"
      "  endgroup\n"
      "  function new(); cg = new; endfunction\n"
      "  task pulse(); #1 tick = 1; #1 tick = 0; endtask\n"
      "endclass\n"
      "class C extends B;\n"
      "endclass\n"
      "class D extends C;\n"
      "  bit [3:0] a = 2;\n"
      "  bit on = 0;\n"
      "  int lim = 1;\n"
      "  bit tick;\n"
      "  covergroup extends cg;\n"
      "    da: coverpoint a { bins two = {2}; }\n"
      "    db: coverpoint on { bins clear = {0}; }\n"
      "    dx: cross da, db iff (!on);\n"
      "  endgroup\n"
      "  function new(); super.new(); endfunction\n"
      "endclass\n",
      "    #1 d.tick = 1; #1 d.tick = 0; #1 d.tick = 1;\n"
      "    for (int i = 0; i < 3; i++) begin\n"
      "      #1 $display(\"%0.0f %0.0f %0.0f %0.0f\",\n"
      "                  d.cg.ca.get_inst_coverage(),\n"
      "                  d.cg.cx.get_inst_coverage(),\n"
      "                  d.cg.da.get_inst_coverage(),\n"
      "                  d.cg.dx.get_inst_coverage());\n"
      "      d.pulse();\n"
      "    end\n",
      "0 0 0 0\n0 0 0 0\n100 100 100 100\n");
}

TEST(CovergroupItemNames, AreNotTheSamplingObjectsOutsideAClass) {
  ExpectInEachPlace(
      "bit [3:0] x = 5;\n"
      "bit en = 1;\n"
      "covergroup g;\n"
      "  cp: coverpoint x iff (en) { bins five = {5}; }\n"
      "  cq: coverpoint x;\n"
      "endgroup\n"
      "g h;\n"
      "class D;\n"
      "  bit [1:0] x = 2;\n"
      "  static bit en = 0;\n"
      "  function void build(); h = new; endfunction\n"
      "  function void take(); h.sample(); endfunction\n"
      "  static function void share(); h = new; h.sample(); endfunction\n"
      "endclass\n",
      "    int n, t;\n"
      "    d.build(); d.take();\n"
      "    void'(h.cq.get_inst_coverage(n, t));\n"
      "    $display(\"%0.0f %0d %0d\", h.cp.get_inst_coverage(), n, t);\n"
      "    D::share();\n"
      "    $display(\"%0.0f\", h.cp.get_inst_coverage());\n",
      "100 1 16\n100\n");
}

}  // namespace
