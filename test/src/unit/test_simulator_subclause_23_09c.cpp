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

constexpr std::string_view kOwnStructure =
    "typedef struct packed {bit [7:0] hi; bit [7:0] lo;} sub_t;\n"
    "typedef struct {int p; int q; sub_t t;} outer_t;\n"
    "typedef struct {int q; sub_t t; int p;} own_t;\n";

TEST(OwnPropertyPaths, ReadTheMembersOfTheClassesStructure) {
  for (std::string_view outer : {"outer_t s;\n", "own_t s;\n"}) {
    ExpectInEachPlace(
        std::string(kOwnStructure)
            .append(outer)
            .append("class D;\n"
                    "  own_t s = '{q: 7, t: 16'h1234, p: 8};\n"
                    "  function int p(); return s.p; endfunction\n"
                    "  function int lo(); return s.t.lo; endfunction\n"
                    "  function int copied();\n"
                    "    own_t c;\n"
                    "    c = s;\n"
                    "    return c.p + c.q;\n"
                    "  endfunction\n"
                    "  function int hidden();\n"
                    "    own_t s = '{q: 1, t: 16'h0004, p: 3};\n"
                    "    return s.p + s.t.lo;\n"
                    "  endfunction\n"
                    "endclass\n"),
        "    s.p = 5; s.q = 6; s.t = 16'hABCD;\n"
        "    $display(\"%0d %0d %0d %0d %0d\", d.p(), d.lo(), d.copied(),\n"
        "             d.hidden(), s.p);\n",
        "8 52 15 7 5\n");
  }
}

struct LocalNamedS {
  std::string_view declarations;
  std::string_view call;
  std::string_view printed;
};

constexpr LocalNamedS kLocalsNamedS[] = {
    {.declarations = "function automatic int f();\n"
                     "  own_t s = '{q: 1, t: 16'h0004, p: 3};\n"
                     "  return s.p + s.t.lo;\n"
                     "endfunction\n"
                     "class D;\nendclass\n",
     .call = "    $display(\"%0d %0d\", f(), f());\n",
     .printed = "7 7\n"},
    {.declarations = "function static int f();\n"
                     "  static own_t s = '{q: 1, t: 16'h0004, p: 3};\n"
                     "  s.p = s.p + 2;\n"
                     "  return s.p;\n"
                     "endfunction\n"
                     "class D;\nendclass\n",
     .call = "    $display(\"%0d\", f());\n"
             "    $display(\"%0d %0d\", s.p, f());\n",
     .printed = "5\n5 7\n"},
    {.declarations = "task automatic show();\n"
                     "  own_t s = '{q: 1, t: 16'h0004, p: 3};\n"
                     "  $display(\"%0d\", s.p + s.t.lo);\n"
                     "endtask\n"
                     "class D;\nendclass\n",
     .call = "    show();\n",
     .printed = "7\n"},
    {.declarations = "class D;\nendclass\n",
     .call = "    begin\n"
             "      automatic own_t s = '{q: 1, t: 16'h0004, p: 3};\n"
             "      $display(\"%0d\", s.p + s.t.lo);\n"
             "    end\n",
     .printed = "7\n"},
    {.declarations = "function automatic int f();\n"
                     "  struct {int q; int p;} s;\n"
                     "  s.q = 1; s.p = 7;\n"
                     "  return s.p;\n"
                     "endfunction\n"
                     "class D;\nendclass\n",
     .call = "    $display(\"%0d\", f());\n"
             "    begin\n"
             "      struct {int q; int p;} s;\n"
             "      s.q = 1; s.p = 8;\n"
             "      $display(\"%0d\", s.p);\n"
             "    end\n",
     .printed = "7\n8\n"},
    {.declarations = "class D;\n"
                     "  function own_t s();\n"
                     "    s.q = 1; s.p = 7;\n"
                     "  endfunction\n"
                     "endclass\n",
     .call = "    begin\n"
             "      automatic own_t o = d.s();\n"
             "      $display(\"%0d\", o.p);\n"
             "    end\n",
     .printed = "7\n"},
    {.declarations = "function automatic int f();\n"
                     "  own_t s = '{q: 1, t: 16'h0004, p: 3};\n"
                     "  return s.p + s.t.lo;\n"
                     "endfunction\n"
                     "function automatic int g();\n"
                     "  struct {int p; bit [15:0] t;} s;\n"
                     "  int inner;\n"
                     "  s.p = 9;\n"
                     "  inner = f();\n"
                     "  return inner * 10 + s.p;\n"
                     "endfunction\n"
                     "class D;\nendclass\n",
     .call = "    $display(\"%0d\", g());\n",
     .printed = "79\n"},
};

constexpr LocalNamedS kFormalsNamedS[] = {
    {.declarations = "function automatic int f(own_t s);\n"
                     "  return s.p + s.t.lo;\n"
                     "endfunction\n"
                     "class D;\nendclass\n",
     .call = "      $display(\"%0d\", f(o));\n",
     .printed = "7\n"},
    {.declarations = "function automatic int f(\n"
                     "    struct packed {bit [7:0] q; bit [7:0] p;} s);\n"
                     "  return s.p;\n"
                     "endfunction\n"
                     "class D;\nendclass\n",
     .call = "      $display(\"%0d\", f(16'h0107));\n",
     .printed = "7\n"},
    {.declarations = "function automatic int f(own_t s [$]);\n"
                     "  return s[0].p + s[0].t.lo;\n"
                     "endfunction\n"
                     "class D;\nendclass\n",
     .call = "      a.push_back(o);\n"
             "      $display(\"%0d\", f(a));\n",
     .printed = "7\n"},
    {.declarations = "function automatic int f(own_t s [2]);\n"
                     "  return s[1].p + s[1].t.lo;\n"
                     "endfunction\n"
                     "class D;\nendclass\n",
     .call = "      b[1] = o;\n"
             "      $display(\"%0d\", f(b));\n",
     .printed = "7\n"},
};

void ExpectTheOuterTypeKept(const Place& place, const LocalNamedS& local) {
  ExpectIn(place,
           std::string(kOwnStructure)
               .append("outer_t s;\n")
               .append(local.declarations),
           std::string("    s.p = 5; s.q = 6; s.t = 16'hABCD;\n")
               .append(local.call)
               .append("    $display(\"%0d %0d %0h\", s.p, s.q, s.t);\n"),
           std::string(local.printed).append("5 6 abcd\n"));
}

TEST(LocalStructureTypes, LeaveTheOuterVariableItsOwnType) {
  for (const LocalNamedS& local : kLocalsNamedS) {
    for (const Place& place : kPlaces) ExpectTheOuterTypeKept(place, local);
  }
}

TEST(LocalStructureTypes, OfAFormalLeaveTheOuterVariableItsOwnType) {
  for (const LocalNamedS& formal : kFormalsNamedS) {
    std::string call =
        "    begin\n"
        "      automatic own_t o = '{q: 1, t: 16'h0004, p: 3};\n"
        "      automatic own_t a [$];\n"
        "      automatic own_t b [2];\n";
    call.append(formal.call).append("    end\n");
    for (const Place& place : kPlaces) {
      ExpectTheOuterTypeKept(place, {.declarations = formal.declarations,
                                     .call = call,
                                     .printed = formal.printed});
    }
  }
}

TEST(LocalStructureTypes, OfAFormalGivenAPatternLeaveTheOuterVariablesType) {
  ExpectTheOuterTypeKept(
      kModule,
      {.declarations = "function automatic int f(own_t s);\n"
                       "  return s.p + s.t.lo;\n"
                       "endfunction\n"
                       "class D;\nendclass\n",
       .call = "    $display(\"%0d\", f('{q: 1, t: 16'h0004, p: 3}));\n",
       .printed = "7\n"});
}

TEST(OwnPropertyPaths, ReachTheQueueInTheClassesStructure) {
  for (std::string_view outer :
       {"struct {int n; int d[$];} s;\n", "own_t s;\n"}) {
    ExpectInEachPlace(
        std::string("typedef struct {int d[$];} own_t;\n")
            .append(outer)
            .append("class D;\n"
                    "  own_t s;\n"
                    "  function void put(int v); s.d.push_back(v); "
                    "endfunction\n"
                    "  function int count(); return s.d.size(); endfunction\n"
                    "  function int at(int i); return s.d[i]; endfunction\n"
                    "endclass\n"),
        "    d.put(7); d.put(8); s.d.push_back(3);\n"
        "    $display(\"%0d %0d %0d %0d\", d.count(), d.at(1), s.d.size(),\n"
        "             s.d[0]);\n",
        "2 8 1 3\n");
  }
}

constexpr std::string_view kOwnHandle =
    "class J;\n"
    "  int x = 1;\n"
    "  int q [$];\n"
    "  J next;\n"
    "  function int f(); return 10; endfunction\n"
    "endclass\n"
    "class K;\n"
    "  int y = 3;\n"
    "  int x = 4;\n"
    "  int q [$];\n"
    "  K next;\n"
    "  function int f(); return 20; endfunction\n"
    "endclass\n"
    "J h = new;\n"
    "class D;\n"
    "  K h;\n"
    "  function new(); h = new; h.next = new; endfunction\n"
    "  function void set(int v);\n"
    "    h.x = v; h.next.x = v + 2; h.q.push_back(v);\n"
    "  endfunction\n"
    "  task renew(); h = new; h.x = h.x + 1; endtask\n"
    "  function int x(); return h.x; endfunction\n"
    "  function int far(); return h.next.x; endfunction\n"
    "  function int count(); return h.q.size(); endfunction\n"
    "  function int f(); return h.f(); endfunction\n"
    "  function int hidden(J h); return h.f() + h.x; endfunction\n"
    "endclass\n";

TEST(OwnPropertyPaths, ReachTheObjectTheClassesHandleHolds) {
  ExpectInEachPlace(
      kOwnHandle,
      "    d.set(9);\n"
      "    $display(\"%0d %0d %0d %0d\", d.x(), d.far(), d.count(), d.f());\n"
      "    $display(\"%0d %0d %0d\", h.x, h.q.size(), d.hidden(h));\n",
      "9 11 1 20\n1 0 11\n");
}

TEST(OwnPropertyPaths, GiveTheClassesHandleAnObjectOfItsOwnClass) {
  ExpectInEachPlace(
      kOwnHandle,
      "    d.renew();\n"
      "    $display(\"%0d %0d %0d %0d\", d.x(), d.f(), h.x, h.f());\n",
      "5 20 1 10\n");
}

TEST(OwnPropertyPaths, PassOverAnInstanceOfThePropertysName) {
  ExpectIn({.opening = "module sub;\n  int p = 5;\nendmodule\n"
                       "module m;\n  sub s();\n",
            .closing = ""},
           "typedef struct {int q; int p;} own_t;\n"
           "class D;\n"
           "  own_t s = '{q: 7, p: 8};\n"
           "  function int get(); return s.p; endfunction\n"
           "  function int low(); return s.p[1:0]; endfunction\n"
           "  function void set(); s.p = 9; endfunction\n"
           "endclass\n",
           "    $display(\"%0d %0d\", d.get(), s.p);\n"
           "    d.set();\n"
           "    $display(\"%0d %0d %0d\", d.get(), d.low(), s.p);\n",
           "8 5\n9 1 5\n");
}

constexpr std::string_view kTwoClassesOfV =
    "class B;\n  int v = 1;\nendclass\n"
    "class E extends B;\n  int v = 2;\nendclass\n"
    "class D;\nendclass\n"
    "E e;\n";

struct LocalNamedH {
  std::string_view declarations;
  std::string_view run;
};

constexpr LocalNamedH kLocalsNamedH[] = {
    {.declarations = "function automatic void f(E h);\n"
                     "  $display(\"%0d\", h.v);\n"
                     "endfunction\n",
     .run = "    repeat (2) f(e);\n"},
    {.declarations = "function static void f(E h);\n"
                     "  $display(\"%0d\", h.v);\n"
                     "endfunction\n",
     .run = "    repeat (2) f(e);\n"},
    {.declarations = "function static void f();\n"
                     "  static E h;\n"
                     "  h = e;\n"
                     "  $display(\"%0d\", h.v);\n"
                     "endfunction\n",
     .run = "    repeat (2) f();\n"},
    {.declarations = "task automatic f();\n"
                     "  E h;\n"
                     "  h = e;\n"
                     "  $display(\"%0d\", h.v);\n"
                     "endtask\n",
     .run = "    repeat (2) f();\n"},
    {.declarations = "task static f();\n"
                     "  E h;\n"
                     "  h = e;\n"
                     "  $display(\"%0d\", h.v);\n"
                     "endtask\n",
     .run = "    repeat (2) f();\n"},
    {.declarations = "",
     .run = "    repeat (2) begin\n"
            "      automatic E h = e;\n"
            "      $display(\"%0d\", h.v);\n"
            "    end\n"},
    {.declarations = "",
     .run = "    repeat (2) begin\n"
            "      E h;\n"
            "      h = e;\n"
            "      $display(\"%0d\", h.v);\n"
            "    end\n"},
    {.declarations = "",
     .run = "    repeat (2) begin : b\n"
            "      E h;\n"
            "      h = e;\n"
            "      $display(\"%0d\", h.v);\n"
            "    end\n"},
};

constexpr LocalNamedH kLoopIndexNamedH = {
    .declarations = "int m [E];\n",
    .run =
        "    m[e] = 3;\n"
        "    repeat (2) foreach (m[h]) $display(\"%0d\", h.v);\n"};

void ExpectTheOuterHandleKept(const Place& place, const LocalNamedH& local) {
  ExpectIn(
      place,
      std::string(kTwoClassesOfV).append("B h;\n").append(local.declarations),
      std::string("    e = new;\n    h = e;\n")
          .append(local.run)
          .append("    $display(\"%0d\", h.v);\n"),
      "2\n2\n1\n");
}

TEST(LocalClassTypes, LeaveTheOuterHandleItsOwnClass) {
  for (const LocalNamedH& local : kLocalsNamedH) {
    for (const Place& place : kPlaces) ExpectTheOuterHandleKept(place, local);
  }
  ExpectTheOuterHandleKept(kModule, kLoopIndexNamedH);
}

TEST(LocalClassTypes, LeaveTheOuterVectorAVector) {
  for (const LocalNamedH& local : kLocalsNamedH) {
    ExpectIn(kModule,
             std::string(kTwoClassesOfV)
                 .append("logic [3:0] h = 4'b0101;\n"
                         "logic [3:0] g = 4'b0111;\n"
                         "logic c;\n")
                 .append(local.declarations),
             std::string("    e = new;\n")
                 .append(local.run)
                 .append("    $display(\"%b\", c ? h : g);\n"),
             "2\n2\n01x1\n");
  }
}

TEST(LocalClassTypes, OfAWeakReferenceIsKnownWhenItsBlockIsEntered) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\nendclass\n"
                       "module m;\n"
                       "  C c = new;\n"
                       "  initial repeat (2) begin : b\n"
                       "    weak_reference #(C) w;\n"
                       "    w = new(c);\n"
                       "    $display(\"%0d\", w.get() == null);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0\n0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(LocalClassTypes,
     OfABlocksHandleEndAWaitWhenAForkedProcessWritesTheObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n  int v;\nendclass\n"
                       "module m;\n"
                       "  int h;\n"
                       "  initial begin\n"
                       "    automatic C h = new;\n"
                       "    fork\n"
                       "      #1 h.v = 3;\n"
                       "    join_none\n"
                       "    wait (h.v == 3);\n"
                       "    $display(\"%0d %0d\", $time, h.v);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 3\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(LocalClassTypes,
     OfAStaticFormalEndAWaitWhenAnotherProcessWritesTheObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n  int v;\nendclass\n"
                       "module m;\n"
                       "  int h;\n"
                       "  C p = new;\n"
                       "  task static t(C h, int n);\n"
                       "    wait (h.v == n);\n"
                       "    $display(\"%0d\", $time);\n"
                       "  endtask\n"
                       "  initial t(p, 3);\n"
                       "  initial #2 p.v = 3;\n"
                       "endmodule\n",
                       f),
            "2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(LocalClassTypes, OfACovergroupsFormalAreKnownAtEachSample) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class B;\n  bit [1:0] v;\nendclass\n"
                       "class E extends B;\n  bit [1:0] v;\nendclass\n"
                       "module m;\n"
                       "  E h = new;\n"
                       "  B b;\n"
                       "  covergroup cg (B h);\n"
                       "    coverpoint h.v;\n"
                       "  endgroup\n"
                       "  cg c;\n"
                       "  initial begin\n"
                       "    b = h;\n"
                       "    c = new(b);\n"
                       "    b.v = 1; c.sample();\n"
                       "    b.v = 2; c.sample();\n"
                       "    $display(\"%0.2f\", c.get_inst_coverage());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "50.00\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassTypedefScope, AMethodTakesItsClasssTypedefOfThePackageTypesName) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [5:0] w;\n"
                       "endpackage\n"
                       "class C;\n"
                       "  typedef p::w w;\n"
                       "  int r;\n"
                       "  function void f();\n"
                       "    w v;\n"
                       "    v = '1;\n"
                       "    r = v;\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  initial begin\n"
                       "    C c;\n"
                       "    c = new;\n"
                       "    c.f();\n"
                       "    $display(\"%0d\", c.r);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "63\n");
}

TEST(FormalNames, FormalsHideStructuresOfEachPairOfLayouts) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  struct { int a; } p1;          struct { int a, b; } q1;\n"
      "  struct { int a; } p2;          struct { shortint a, b; } q2;\n"
      "  struct { int a; } p3;          struct { int b; } q3;\n"
      "  struct { byte a; int b; } p4;  struct { int a; byte b; } q4;\n"
      "  union { int a; byte b; } p5;   union { int a; shortint b; } q5;\n"
      "  struct { int a[$]; } p6;       struct { longint a; } q6;\n"
      "  function automatic bit [5:0] same(\n"
      "      int p1, int q1, int p2, int q2, int p3, int q3,\n"
      "      int p4, int q4, int p5, int q5, int p6, int q6);\n"
      "    return {p1 === q1, p2 === q2, p3 === q3,\n"
      "            p4 === q4, p5 === q5, p6 === q6};\n"
      "  endfunction\n"
      "  initial $display(\"%b\", same(4, 4, 4, 5, 4, 4, 4, 5, 4, 4, 4, 5));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out, "101010\n");
}

TEST(OwnParameterQueues, HideTheModulesArraysInMethodsOfTheClassAndOfADerived) {
  SimFixture f;
  auto out = RunCapture(
      "class B;\n"
      "  parameter int Q [$] = '{1, 2, 3};\n"
      "  parameter int D [] = '{4, 5};\n"
      "  static function void show();\n"
      "    $display(\"%0d %0d %0d %0d\", Q.size(), Q[1], D.size(), D[1]);\n"
      "  endfunction\n"
      "endclass\n"
      "class E extends B;\n"
      "  static function void own();\n"
      "    $display(\"%0d %0d %0d %0d\", Q.size(), Q[2], D.size(), D[0]);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int Q [$] = '{7, 8, 9, 10};\n"
      "  int D [] = '{11, 12, 13};\n"
      "  initial begin\n"
      "    B::show();\n"
      "    E::own();\n"
      "    $display(\"%0d %0d %0d %0d\", Q.size(), Q[1], D.size(), D[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out, "3 2 2 5\n3 3 2 4\n4 8 3 12\n");
}

TEST(OwnParameterQueues, LeaveTheNamesInAnActualToTheModuleThatWritesIt) {
  SimFixture f;
  auto out = RunCapture(
      "class C #(parameter int A [2] = '{0, 0},\n"
      "          parameter int Q [$] = '{1, 2, 3},\n"
      "          parameter int D [] = '{4, 5});\n"
      "  localparam int AE = A[1];\n"
      "  localparam int QE = Q[1];\n"
      "  localparam int DE = D[1];\n"
      "  static function void show();\n"
      "    $display(\"%0d %0d %0d %0d %0d\", A[0], Q.size(), Q[1],\n"
      "             D.size(), D[1]);\n"
      "    $display(\"%0d %0d %0d\", AE, QE, DE);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  localparam int Q [$] = '{7, 8, 9, 10};\n"
      "  localparam int D [] = '{11, 12, 13};\n"
      "  initial begin\n"
      "    C#()::show();\n"
      "    C#(.Q(Q), .D(D))::show();\n"
      "    C#('{Q[0], D[0]})::show();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "0 3 2 2 5\n0 2 5\n"
            "0 4 8 3 12\n0 8 12\n"
            "7 3 2 2 5\n11 2 5\n");
}

}  // namespace
