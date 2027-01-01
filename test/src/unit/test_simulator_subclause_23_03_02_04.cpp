#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(WildcardPortConnectionSimulation, WildcardInputPropagatesValue) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] a, b;\n"
      "  assign a = 8'hAB;\n"
      "  child u0(.*);\n"
      "endmodule\n",
      f, "b");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xABu);
}

TEST(WildcardPortConnectionSimulation, NamedOverrideTakesPrecedence) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a, input logic [7:0] b,\n"
      "             output logic [7:0] c);\n"
      "  assign c = a + b;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] a, b, c;\n"
      "  assign a = 8'd10;\n"
      "  assign b = 8'd20;\n"
      "  child u0(.a(8'd99), .*);\n"
      "endmodule\n",
      f, "c");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 119u);
}

TEST(WildcardPortConnectionSimulation, DefaultValueUsedForMissingSignal) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a, input logic [7:0] b = 8'hFF,\n"
      "             output logic [7:0] c);\n"
      "  assign c = a + b;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] a, c;\n"
      "  assign a = 8'd1;\n"
      "  child u0(.*);\n"
      "endmodule\n",
      f, "c");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(WildcardPortConnectionSimulation,
     WildcardMixedWithImplicitNamePropagates) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module child(input logic [7:0] a, input logic [7:0] b,\n"
      "             output logic [7:0] c);\n"
      "  assign c = a + b;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] a, b, c;\n"
      "  assign a = 8'd3;\n"
      "  assign b = 8'd4;\n"
      "  child u0(.a, .*);\n"
      "endmodule\n",
      f, "c");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 7u);
}

TEST(WildcardPortConnectionSimulation,
     ExplicitImportIsConnectedAndWildcardIsNot) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  logic [7:0] sig = 8'h5A;\n"
                       "  logic [7:0] wc = 8'h77;\n"
                       "endpackage\n"
                       "module child(input logic [7:0] sig = 8'h11,\n"
                       "             input logic [7:0] wc = 8'h22);\n"
                       "  initial #1 $display(\"%h %h\", sig, wc);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  import p::sig;\n"
                       "  import p::*;\n"
                       "  child u0(.*);\n"
                       "endmodule\n",
                       f),
            "5a 22\n");
}

TEST(WildcardConnectionRun, AnInterfacePortTakesTheLikeNamedInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface bus;\n  logic r;\nendinterface\n"
                       "module c(bus b);\n"
                       "  initial #1 $display(\"%b\", b.r);\n"
                       "endmodule\n"
                       "module t;\n  bus b();\n  initial b.r = 1;\n"
                       "  c u(.*);\nendmodule\n",
                       f),
            "1\n");
}

TEST(WildcardConnectionRun, AMissingSignalLeavesTheDefaultInPlace) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module c(input a = 1);\n"
                       "  initial #1 $display(\"%b\", a);\n"
                       "endmodule\n"
                       "module t;\n  c u(.*);\nendmodule\n",
                       f),
            "1\n");
}

std::string WildcardImportRun(const std::string& connections, SimFixture& f) {
  return RunCapture(
      "package p;\n  logic wc = 1;\n  logic wd = 1;\nendpackage\n"
      "module child(input wc = 0, wd = 0);\n"
      "  initial #1 $display(\"%b %b\", wc, wd);\n"
      "endmodule\n"
      "module t;\n  import p::*;\n  child u0(" +
          connections + ");\nendmodule\n",
      f);
}

TEST(WildcardConnectionRun, AWildcardAloneImportsNoName) {
  SimFixture f;
  EXPECT_EQ(WildcardImportRun(".*", f), "0 0\n");
}

TEST(WildcardConnectionRun, AnImplicitNamedConnectionBesideItImportsTheName) {
  SimFixture f;
  EXPECT_EQ(WildcardImportRun(".*, .wc", f), "1 0\n");
}

TEST(WildcardConnectionRun, DISABLED_ANamedConnectionBesideItImportsTheName) {
  SimFixture f;
  EXPECT_EQ(WildcardImportRun(".*, .wd(wd)", f), "0 1\n");
}

std::string SinkShows(const std::string& items,
                      const std::string& unit_items = "") {
  SimFixture f;
  const std::string kSrc =
      "package p;\n  logic [7:0] y = 8'h66;\nendpackage\n"
      "package q;\n  logic [7:0] y = 8'h44;\nendpackage\n"
      "module sink(input logic [7:0] y = 8'h11, input logic [7:0] n = 8'h22);\n"
      "  initial #2 $display(\"%h\", y);\nendmodule\n"
      "module quiet(input logic [7:0] y);\nendmodule\n" +
      unit_items + "module t;\n" + items + "endmodule\n";
  const std::string kShown = RunCapture(kSrc, f);
  EXPECT_FALSE(f.diag.HasErrors()) << items;
  return kShown;
}

struct SinkRun {
  const char* items;
  const char* shown;
};

TEST(WildcardConnectionRun, ANameAReferenceAheadHasImportedIsConnected) {
  const SinkRun kRuns[] = {
      {"  import p::*;\n  wire [7:0] w = y;\n  sink u(.*);\n", "66\n"},
      {"  import p::*;\n  wire [7:0] w;\n  assign w = y;\n  sink u(.*);\n",
       "66\n"},
      {"  import p::*;\n  initial if (y == 0) $finish;\n  sink u(.*);\n",
       "66\n"},
      {"  import p::*;\n  quiet v(.y);\n  sink u(.*);\n", "66\n"},
      {"  import p::*;\n  sink u(.*, .n(y));\n", "66\n"},
      {"  import p::*;\n  wire [7:0] w = y;\n  if (1) begin : g\n"
       "    sink u(.*);\n  end\n",
       "66\n"},
      {"  import p::*;\n  if (1) begin : g\n    wire [7:0] w = y;\n  end\n"
       "  sink u(.*);\n",
       "66\n"},
      {"  import p::*;\n  for (genvar i = 0; i < 1; i++) begin : g\n"
       "    wire [7:0] w = y;\n    sink u(.*);\n  end\n",
       "66\n"},
      {"  logic [7:0] y = 8'h77;\n  if (1) begin : g\n    import p::*;\n"
       "    wire [7:0] w = y;\n    sink u(.*);\n  end\n",
       "66\n"},
      {"  import p::*;\n  wire [7:0] w = y;\n  if (1) begin : g\n"
       "    import q::*;\n    sink u(.*);\n  end\n",
       "66\n"},
      {"  import p::*;\n  wire [7:0] w = y;\n  if (1) begin : g\n"
       "    sink u(.*);\n    logic [7:0] y = 8'h33;\n  end\n",
       "66\n"},
  };
  for (const SinkRun& each : kRuns) {
    EXPECT_EQ(SinkShows(each.items), each.shown) << each.items;
  }
}

TEST(WildcardConnectionRun, ANameNoReferenceAheadHasImportedIsNotConnected) {
  const SinkRun kRuns[] = {
      {"  import p::*;\n  sink u(.*);\n  wire [7:0] w = y;\n", "11\n"},
      {"  import p::*;\n  initial begin\n    logic [7:0] y;\n    y = 1;\n"
       "  end\n  sink u(.*);\n",
       "11\n"},
      {"  import p::*;\n  function [7:0] f(input [7:0] y);\n    return y;\n"
       "  endfunction\n  sink u(.*);\n",
       "11\n"},
      {"  import p::*;\n  if (1) begin : g\n    logic [7:0] y;\n"
       "    wire [7:0] w = y;\n  end\n  sink u(.*);\n",
       "11\n"},
      {"  if (1) begin : g\n    import p::*;\n    wire [7:0] w = y;\n  end\n"
       "  sink u(.*);\n",
       "11\n"},
  };
  for (const SinkRun& each : kRuns) {
    EXPECT_EQ(SinkShows(each.items), each.shown) << each.items;
  }
}

TEST(WildcardConnectionRun, AReferenceThatReachesTheUnitImportsNoName) {
  for (const char* items :
       {"  initial #1 $display(\"%h\", y);\n  import p::*;\n  sink u(.*);\n",
        "  if (1) begin : g\n    initial #1 $display(\"%h\", y);\n  end\n"
        "  import p::*;\n  sink u(.*);\n",
        "  initial #1 $display(\"%h\", y);\n  import p::*;\n"
        "  if (1) begin : g\n    sink u(.*);\n  end\n"}) {
    EXPECT_EQ(SinkShows(items, "logic [7:0] y = 8'h99;\n"), "99\n11\n")
        << items;
  }
}

TEST(WildcardConnectionRun, AnInterfacePortTakesTheParentsInterfacePort) {
  const std::string kConnected = "  c u(.*);\nendmodule\n";
  const std::string kConnectedInABlock =
      "  if (1) begin : g\n    c u(.*);\n  end\nendmodule\n";
  const std::string kMids[] = {
      "module mid(bus b);\n" + kConnected,
      "module mid(bus.m b);\n" + kConnected,
      "module mid(interface b);\n" + kConnected,
      "module mid(bus b);\n" + kConnectedInABlock,
  };
  for (const std::string& mid : kMids) {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string("interface bus;\n  logic r;\n"
                                     "  modport m(input r);\nendinterface\n"
                                     "module c(bus b);\n"
                                     "  initial #1 $display(\"%b\", b.r);\n"
                                     "endmodule\n") +
                             mid +
                             "module t;\n  bus b();\n  initial b.r = 1;\n"
                             "  mid u(.b(b));\nendmodule\n",
                         f),
              "1\n")
        << mid;
  }
}

TEST(WildcardConnectionRun, AnInterfaceArrayPortTakesTheParentsArrayPort) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface bus;\n  logic r;\nendinterface\n"
                       "module c(bus b[2]);\n"
                       "  initial #1 $display(\"%b%b\", b[0].r, b[1].r);\n"
                       "endmodule\n"
                       "module mid(bus b[2]);\n  c u(.*);\nendmodule\n"
                       "module t;\n  bus b[2]();\n"
                       "  initial begin b[0].r = 0; b[1].r = 1; end\n"
                       "  mid u(.b(b));\nendmodule\n",
                       f),
            "01\n");
}

TEST(WildcardConnectionRun, ANameOutsideTheScopeLeavesTheDefaultInPlace) {
  {
    SimFixture f;
    EXPECT_EQ(RunCapture(R"(module c_a(input var integer a = 7);
  initial #1 $display("a %0d", a);
endmodule
module c_d(input var integer d = 8);
  initial #2 $display("d %0d", d);
endmodule
module t;
  if (1) begin : g
    integer d = 3;
  end
  c_a u_a(.*);
  if (1) begin : h
    c_d u_d(.*);
  end
endmodule
)",
                         f),
              "a 7\nd 8\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
  {
    SimFixture f;
    EXPECT_EQ(RunCapture(R"(integer b = 3;
module c_b(input var integer b = 7);
  initial #1 $display("b %0d", b);
endmodule
module t;
  c_b u_b(.*);
endmodule
)",
                         f),
              "b 7\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(WildcardConnectionRun, ALabelNoReferenceAheadHasImportedLeavesTheDefault) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef enum {A, B} e_t;
endpackage
module k (input var p::e_t A = p::B);
endmodule
module unread;
  import p::*;
  k u (.*);
endmodule
module named_import;
  import p::A;
  k u (.*);
endmodule
module in_a_block;
  if (1) begin : g
    import p::*;
    k u (.*);
  end
endmodule
module t;
  unread a ();
  named_import b ();
  in_a_block c ();
  initial #1 $display("%0d %0d %0d", a.u.A, b.u.A, c.g.u.A);
endmodule
)",
                       f),
            "1 0 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WildcardConnectionRun, ALabelAReferenceAheadHasImportedIsConnected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef enum {A, B} e_t;
endpackage
module k (input var p::e_t A = p::B);
endmodule
module read_before;
  import p::*;
  int n = A;
  k u (.*);
endmodule
module named_connection;
  import p::*;
  k u (.A);
endmodule
module t;
  read_before a ();
  named_connection b ();
  initial #1 $display("%0d %0d", a.u.A, b.u.A);
endmodule
)",
                       f),
            "0 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WildcardConnectionRun, ALabelOfTheUnitLeavesTheDefaultInPlace) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef enum {A, B} e_t;
integer n = 3;
module k (input var e_t A = B);
endmodule
module j (input var integer n = 1);
endmodule
module t;
  k a (.*);
  j b (.*);
  k c (.A(A));
  initial #1 $display("%0d %0d %0d", a.A, b.n, c.A);
endmodule
)",
                       f),
            "1 1 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WildcardConnectionRun, ASignalOfThePortsNamedSignedTypeIsConnected) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef int whole;
typedef logic signed [7:0] octet;
typedef enum int {lo = -5, hi = 5} ends;
typedef struct packed signed {logic [3:0] a, b;} pair;
module c(input var whole a, input octet b, input var ends e, input pair p);
  initial #1 $display("%0d %0d %0d %0d", a, b, e, p);
endmodule
module t;
  whole a = -3;
  octet b = -4;
  ends e = lo;
  pair p = -6;
  c u(.*);
endmodule
)",
                       f),
            "-3 -4 -5 -6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WildcardConnectionRun, ATypedefOfASignedTypeMatchesThatType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef int whole;
typedef logic signed [7:0] octet;
module c(input var whole a, input octet b, input var int d);
  initial #1 $display("%0d %0d %0d", a, b, d);
endmodule
module t;
  int a = -3;
  logic signed [7:0] b = -4;
  whole d = -7;
  c u(.*);
endmodule
)",
                       f),
            "-3 -4 -7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WildcardConnectionRun, ASignalOfThePortsTypeParameterIsConnected) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(R"(module c #(type T = logic)(input T n);
  initial #1 $display("%0d", n);
endmodule
module d #(type T = logic)(input T n);
  initial #2 $display("%0d", n);
endmodule
module s;
  logic signed [7:0] n = -3;
  c #(.T(logic signed [7:0])) u(.*);
endmodule
module r;
  logic [7:0] n = 253;
  d #(.T(logic [7:0])) u(.n);
endmodule
)",
                              f),
            "-3\n253\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WildcardConnectionRun, APortOfTheModuleIsPassedOnToOneOfItsType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          R"(module leaf(input var int a, input wire logic [7:0] b, input wire integer k);
  initial #1 $display("%0d %0d %0d", a, b, k);
endmodule
module mid(input var int a, input wire [7:0] b, input wire logic signed [31:0] k);
  leaf u(.*);
  leaf v(.a, .b, .k);
endmodule
module t;
  int a = -3;
  logic [7:0] b = 250;
  integer k = -5;
  mid m(a, b, k);
endmodule
)",
          f),
      "-3 250 -5\n-3 250 -5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WildcardConnectionRun, AReferenceInAProceduralBlockImportsTheName) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p; logic x = 1; endpackage
module c(input logic x = 0); initial #1 $display("x=%b", x); endmodule
module t;
  import p::*;
  initial begin logic y; y = x; end
  c u(.*);
endmodule
)",
                       f),
            "x=1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(WildcardConnectionRun,
     ANameImportedInAnOuterBlockIsConnectedOverALaterOne) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p; logic x = 1; endpackage
module c(input logic x = 0); initial #1 $display("x=%b", x); endmodule
module t;
  if (1) begin : g
    import p::*;
    wire w = x;
    if (1) begin : h
      c u(.*);
      logic x = 0;
    end
  end
endmodule
)",
                       f),
            "x=1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
