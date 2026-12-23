#include <gtest/gtest.h>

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

}  // namespace
