#include <gtest/gtest.h>

#include <format>
#include <string>

#include "fixture_library_binding_vpi_run.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(InterfacePortConnection, AnInterfaceArrayElementIsThePortsInstance) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc; logic [1:0] a; endinterface\n"
                       "module user #(int D = 1)(ifc p);\n"
                       "  initial #(D) $display(\"a=%0d\", p.a);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  ifc ia[2]();\n"
                       "  initial begin ia[0].a = 1; ia[1].a = 2; end\n"
                       "  user u0(ia[0]);\n"
                       "  user #(2) u1(.p(ia[1]));\n"
                       "endmodule\n",
                       f),
            "a=1\na=2\n");
}

TEST(InterfacePortConnection, AGenericPortTakesAnInterfaceArrayElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("interface ifc; logic [1:0] a; endinterface\n"
                       "module user(interface p);\n"
                       "  initial #1 $display(\"a=%0d\", p.a);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  ifc ia[2]();\n"
                       "  initial begin ia[0].a = 1; ia[1].a = 2; end\n"
                       "  user u(ia[1]);\n"
                       "endmodule\n",
                       f),
            "a=2\n");
}

TEST(InterfacePortConnection, EachConnectionThatIsNoInstanceIsReported) {
  SimFixture f;
  RunCapture(
      "interface bus_if; logic a; endinterface\n"
      "interface other_if; logic a; modport mp(input a); endinterface\n"
      "module child(bus_if p); endmodule\n"
      "module top;\n"
      "  struct { struct { logic n; } m; } s;\n"
      "  logic x;\n"
      "  other_if o();\n"
      "  child u1(.p());\n"
      "  child u2(.p(x + 1));\n"
      "  child u3(.p(s.m.n));\n"
      "  child u4(.p(o.mp));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' of module 'child' cannot be "
                            "left unconnected",
                            8, "23.3.3.4"));
  ExpectErrorsOn(f.diag.Diagnostics(),
                 "interface port 'p' must be connected to an interface "
                 "instance or interface port",
                 {9, 10}, "23.3.3.4");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' requires interface type "
                            "'bus_if' but is connected to instance of type "
                            "'other_if'",
                            11, "23.3.3.4"));
}

TEST_F(LibraryBindingVpiRun, APortOfACellAUseClauseBindsReadsItsInstance) {
  RunUnderConfig(
      "interface ifc; logic [7:0] s; modport mp(input s); endinterface\n"
      "module leaf(ifc.mp p, output logic [7:0] q);\n"
      "  assign q = p.s;\n"
      "endmodule\n"
      "module through_named(ifc.mp p, output logic [7:0] q);\n"
      "  leaf u(p, q);\n"
      "endmodule\n"
      "module through_generic(interface p, output logic [7:0] q);\n"
      "  leaf u(p, q);\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] a, b, c;\n"
      "  ifc i();\n"
      "  ifc j();\n"
      "  ifc k();\n"
      "  initial begin i.s = 1; j.s = 2; k.s = 3; end\n"
      "  leaf u(i, a);\n"
      "  through_named n(j, b);\n"
      "  through_generic g(k, c);\n"
      "endmodule\n"
      "config cfg;\n"
      "  design work.top;\n"
      "  instance top.u use work.leaf;\n"
      "  instance top.n.u use work.leaf;\n"
      "  instance top.g.u use work.leaf;\n"
      "endconfig\n");
  EXPECT_EQ(IntegerOf(By("top.a")), 1);
  EXPECT_EQ(IntegerOf(By("top.b")), 2);
  EXPECT_EQ(IntegerOf(By("top.c")), 3);
}

std::string DrivesAndUsers(const char* header, const std::string& modules) {
  return std::format(
             "interface ifc; int a; modport mp(input a); endinterface\n"
             "module drive #(int V = 0)(ifc p);\n"
             "  initial p.a = V;\n"
             "endmodule\n"
             "module user({} p);\n"
             "  int r;\n"
             "  initial #1 r = p.a;\n"
             "endmodule\n",
             header) +
         modules;
}

void ExpectRunOfBothHeaders(const std::string& modules,
                            const std::string& printed) {
  for (const char* header : {"ifc", "interface"}) {
    SCOPED_TRACE(header);
    SimFixture f;
    EXPECT_EQ(RunCapture(DrivesAndUsers(header, modules), f), printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

TEST(InterfaceArrayElementRun, AConstantExpressionSelectsTheElement) {
  ExpectRunOfBothHeaders(
      "module top #(parameter P = 1);\n"
      "  localparam L = 2;\n"
      "  ifc ia[2:-1]();\n"
      "  drive #(5) d0(ia[-1]);\n"
      "  drive #(6) d1(ia[0]);\n"
      "  drive #(7) d2(ia[1]);\n"
      "  drive #(8) d3(ia[2]);\n"
      "  user u0(ia[P]);\n"
      "  user u1(.p(ia[L]));\n"
      "  user u2(ia[P - 1]);\n"
      "  user u3(ia[P - L]);\n"
      "  initial #2 $display(\"%0d %0d %0d %0d\", u0.r, u1.r, u2.r, u3.r);\n"
      "endmodule\n",
      "7 8 6 5\n");
}

TEST(InterfaceArrayElementRun, AGenvarSelectsEachBlocksElement) {
  ExpectRunOfBothHeaders(
      "module top;\n"
      "  ifc ia[2]();\n"
      "  for (genvar i = 0; i < 2; i++) begin : g\n"
      "    ifc ib[2]();\n"
      "    drive #(10 + i) d(ia[i]);\n"
      "    drive #(20 + i) e(ib[0]);\n"
      "    drive #(30 + i) f(ib[1]);\n"
      "    user u(ia[i]);\n"
      "    user v(ib[1 - i]);\n"
      "  end\n"
      "  initial #2 $display(\"%0d %0d %0d %0d\", g[0].u.r, g[1].u.r,\n"
      "                      g[0].v.r, g[1].v.r);\n"
      "endmodule\n",
      "10 11 30 21\n");
}

TEST(InterfaceArrayElementRun, EveryDimensionSelectsTheElement) {
  ExpectRunOfBothHeaders(
      "module top;\n"
      "  ifc i[2][3:2]();\n"
      "  drive #(1) d0(i[0][3]);\n"
      "  drive #(2) d1(i[0][2]);\n"
      "  drive #(3) d2(i[1][3]);\n"
      "  drive #(4) d3(i[1][2]);\n"
      "  user u(i[0][3]);\n"
      "  user v(.p(i[1][2].mp));\n"
      "  initial #2 $display(\"%0d %0d\", u.r, v.r);\n"
      "endmodule\n",
      "1 4\n");
}

TEST(InterfaceArrayElementRun, AnElementOfAnArrayPortIsPassedOn) {
  ExpectRunOfBothHeaders(
      "module mid(ifc q[2:1]);\n"
      "  localparam K = 1;\n"
      "  user u(q[K]);\n"
      "  user v(q[K + 1]);\n"
      "endmodule\n"
      "module top;\n"
      "  ifc ia[2]();\n"
      "  drive #(4) d0(ia[0]);\n"
      "  drive #(5) d1(ia[1]);\n"
      "  mid m(ia);\n"
      "  initial #2 $display(\"%0d %0d\", m.u.r, m.v.r);\n"
      "endmodule\n",
      "5 4\n");
}

TEST(InterfaceArrayElementRun, ABoundInstanceTakesItsTargetsElement) {
  ExpectRunOfBothHeaders(
      "module mid(ifc q[2:1]);\n"
      "  localparam K = 1;\n"
      "  ifc ib[2]();\n"
      "  drive #(6) d0(ib[0]);\n"
      "  drive #(7) d1(ib[1]);\n"
      "endmodule\n"
      "module top;\n"
      "  ifc ia[2]();\n"
      "  drive #(4) d0(ia[0]);\n"
      "  drive #(5) d1(ia[1]);\n"
      "  mid m(ia);\n"
      "  initial #2 $display(\"%0d %0d\", m.u.r, m.v.r);\n"
      "endmodule\n"
      "bind mid user u(q[K]);\n"
      "bind mid user v(ib[K]);\n",
      "5 7\n");
}

TEST(InterfaceArrayElementRun, AnArrayAboveItsUserIsJoined) {
  ExpectRunOfBothHeaders(
      "module top;\n"
      "  ifc ia[2]();\n"
      "  user u(.p(ia[1]));\n"
      "  drive #(4) d0(ia[0]);\n"
      "  drive #(5) d1(ia[1]);\n"
      "  initial #2 $display(\"%0d\", u.r);\n"
      "endmodule\n",
      "5\n");
}

TEST(InterfaceArrayElementRun, AnArrayBelowItsUserIsReported) {
  for (const char* header : {"ifc", "interface"}) {
    SCOPED_TRACE(header);
    SimFixture f;
    ElaborateSrc(DrivesAndUsers(header,
                                "module top;\n"
                                "  user u(.p(ia[1]));\n"
                                "  ifc ia[2]();\n"
                                "  drive #(4) d0(ia[0]);\n"
                                "  drive #(5) d1(ia[1]);\n"
                                "  initial #2 $display(\"%0d\", u.r);\n"
                                "endmodule\n"),
                 f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "the connection of interface port 'p' names no single interface "
        "instance or interface port",
        10, "23.3.3.4"));
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                               "interface port 'p' must be connected to an "
                               "interface instance or interface port",
                               10, "23.3.3.4"));
    EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 12));
  }
}

TEST(InterfaceArrayElementRun, AWholeArrayJoinsNoGenericPort) {
  SimFixture f;
  RunCapture(DrivesAndUsers("interface",
                            "module top;\n"
                            "  ifc ia[2]();\n"
                            "  user u(ia);\n"
                            "endmodule\n"),
             f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "the connection of interface port 'p' names no single interface "
      "instance or interface port",
      11, "23.3.3.4"));
}

}  // namespace
