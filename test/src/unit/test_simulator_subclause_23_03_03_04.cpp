#include <gtest/gtest.h>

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

}  // namespace
