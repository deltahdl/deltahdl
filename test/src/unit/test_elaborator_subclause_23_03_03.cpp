#include <gtest/gtest.h>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_designs_reported.h"
#include "helpers_marked_reports.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(PortConnectionRulesElaboration, CompatibleIntegralTypesAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input logic [7:0] a, output logic [7:0] b);\n"
             "  assign b = a;\n"
             "endmodule\n"
             "module top;\n"
             "  bit [7:0] x;\n"
             "  logic [7:0] y;\n"
             "  child u(.a(x), .b(y));\n"
             "endmodule\n"));
}

TEST(PortConnectionRulesElaboration, DifferentWidthIntegralsAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input logic [7:0] a, output logic [7:0] b);\n"
             "  assign b = a;\n"
             "endmodule\n"
             "module top;\n"
             "  logic [3:0] x;\n"
             "  logic [7:0] y;\n"
             "  child u(.a(x), .b(y));\n"
             "endmodule\n"));
}

TEST(PortConnectionRulesElaboration, RealToIntegralPortAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input integer a, output integer b);\n"
             "  assign b = a;\n"
             "endmodule\n"
             "module top;\n"
             "  real x;\n"
             "  integer y;\n"
             "  child u(.a(x), .b(y));\n"
             "endmodule\n"));
}

TEST(PortConnectionRulesElaboration, IncompatibleTypesOnPortConnectionErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input logic [7:0] a);\n"
      "endmodule\n"
      "module top;\n"
      "  string s;\n"
      "  child u(.a(s));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "not assignment compatible with port 'a'", 5,
                            "23.3.3"));
}

TEST(PortConnectionRulesElaboration, NettypeSignalOnInputPortAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input logic [7:0] a);\n"
             "endmodule\n"
             "module top;\n"
             "  nettype logic [7:0] mytype;\n"
             "  mytype x;\n"
             "  child u(.a(x));\n"
             "endmodule\n"));
}

TEST(PortConnectionRulesElaboration, NettypeSignalOnOutputPortAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input logic [7:0] a, output logic [7:0] b);\n"
             "  assign b = a;\n"
             "endmodule\n"
             "module top;\n"
             "  nettype logic [7:0] mytype;\n"
             "  logic [7:0] x;\n"
             "  mytype y;\n"
             "  child u(.a(x), .b(y));\n"
             "endmodule\n"));
}

TEST(PortConnectionRulesElaboration, NettypeSignalOnInoutPortErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(inout wire [7:0] a);\n"
      "endmodule\n"
      "module top;\n"
      "  nettype logic [7:0] mytype;\n"
      "  mytype x;\n"
      "  child u(.a(x));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "user-defined nettype signal 'x' cannot connect to "
                            "inout port 'a'",
                            6, "23.3.3"));
}

TEST(PortConnectionRulesElaboration, InoutPortOfANettypeOnAPlainNetErrors) {
  ElabFixture f;
  ElaborateSrc(
      "typedef logic [7:0] T;\n"
      "nettype T mynet;\n"
      "module child(inout mynet q);\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] w;\n"
      "  mynet n;\n"
      "  child u1(.q(w));\n"
      "  child u2(.q(n));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "inout port 'q' of user-defined nettype 'mynet'", 8,
                            "23.3.3"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "inout port 'q'", 9, "23.3.3"));
}

TEST(PortConnectionRulesElaboration,
     OneSidedNettypeOfNonMatchingDataTypeErrors) {
  ElabFixture f;
  ElaborateSrc(
      "typedef logic [7:0] T;\n"
      "nettype T mynet;\n"
      "module child(input mynet p, input mynet s, input var bit [7:0] r,\n"
      "             input logic [7:0] k);\n"
      "endmodule\n"
      "module top;\n"
      "  logic signed [7:0] a;\n"
      "  logic [7:0] okv;\n"
      "  mynet n, m;\n"
      "  int i;\n"
      "  child u1(.p(a), .s(okv), .r(n), .k(m));\n"
      "  child u2(.p(i), .s(okv), .r(n), .k(m));\n"
      "endmodule\n",
      f);
  const char* message = "to a connection whose data type does not match it";
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "port 'p' joins", 11, "23.3.3"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "port 'r' joins", 11, "23.3.3"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "port 'p' joins", 12, "23.3.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 12, "23.3.3"));
  for (const char* port : {"port 's'", "port 'k'"}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), port, 11, "23.3.3"))
        << port;
  }
}

TEST(PortConnectionRulesElaboration, InputPortConnectionIsSourceToSink) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic [7:0] a);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] src;\n"
      "  child u(.a(src));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ASSERT_EQ(design->top_modules[0]->children.size(), 1u);
}

TEST(PortConnectionRulesElaboration, AnUnwrittenConnectionIsMarkedUnconnected) {
  ElabFixture f;
  auto* design = Elaborate(
      "module sub(input logic a, input logic n, input logic t); endmodule\n"
      "module top; logic w; sub u(.a(w), .n()); endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  const auto& top = *design->top_modules[0];
  ASSERT_EQ(top.children.size(), 1U);
  bool saw_a = false;
  for (const auto& binding : top.children[0].port_bindings) {
    if (binding.port_name == "a") {
      saw_a = true;
      EXPECT_FALSE(binding.unconnected);
    } else {
      EXPECT_TRUE(binding.unconnected) << binding.port_name;
    }
  }
  EXPECT_TRUE(saw_a);
}

TEST(PortConnectionRulesElaboration, PackageScopedNettypesMatchedAcrossAPort) {
  ElabFixture f;
  ElaborateSrc(
      "package P;\n"
      "  nettype logic [3:0] nt;\n"
      "  nettype logic [3:0] nt2;\n"
      "endpackage\n"
      "module c(input P::nt p);\n"
      "endmodule\n"
      "module m;\n"
      "  P::nt a;\n"
      "  P::nt2 b;\n"
      "  c u1(.p(a));\n"
      "  c u2(.p(b));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "port 'p' connects user-defined nettype 'P::nt' on "
                    "the instance side to non-matching nettype 'P::nt2'",
                    11, "23.3.3"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "port 'p' connects", 10, "23.3.3"));
}

TEST(PortConnectionRulesElaboration,
     AnEnumerationBehindAPortTakesNoPlainVector) {
  ExpectMarkedReports(
      {.where = "an enumeration as the port expression",
       .src = "typedef enum logic [2:0] { IDLE, BUSY } state_t;\n"
              "typedef struct packed { logic [1:0] a; logic b; } pair_t;\n"
              "module child(input .E(e), input .S(s));\n"
              "  state_t e;\n"
              "  pair_t s;\n"
              "endmodule\n"
              "module mid(input state_t p);\n"
              "  child u1(.E(p), .S());\n"
              "endmodule\n"
              "module top;\n"
              "  state_t v;\n"
              "  wire state_t n;\n"
              "  logic [2:0] x;\n"
              "  child u2(.E(v), .S(x));\n"
              "  child u3(.E(n), .S());\n"
              "  child u4(.E(x), .S());\n"
              "  mid u5(.p(v));\n"
              "endmodule\n",
       .reported = {"u4("},
       .accepted = {"u1(", "u2(", "u3(", "u5("}},
      "port connection type is not assignment compatible with port 'E'",
      "23.3.3");
}

TEST(PortConnectionRulesElaboration, AnotherDataTypeThanTheNettypesIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(nettype real nr;
nettype shortreal ns;
nettype int ni;
module c(input nr n);
endmodule
module d(input ns n);
endmodule
module e(input ni n);
endmodule
module f(input var int n);
endmodule
module t;
  real r = 2.5;
  shortreal s = 2.5;
  int i = 3;
  longint l = 3;
  nr w;
  d a(r);
  c b(i);
  e x(r);
  e y(s);
  c z(l);
  f g(w);
  d h(i);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'ns' to a "
                            "connection whose data type does not match it",
                            18, "23.3.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'nr' to a "
                            "connection whose data type does not match it",
                            19, "23.3.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'ni' to a "
                            "connection whose data type does not match it",
                            20, "23.3.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'ni' to a "
                            "connection whose data type does not match it",
                            21, "23.3.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'nr' to a "
                            "connection whose data type does not match it",
                            22, "23.3.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'nr' to a "
                            "connection whose data type does not match it",
                            23, "23.3.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'ns' to a "
                            "connection whose data type does not match it",
                            24, "23.3.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 7u);
}

TEST(PortConnectionRulesElaboration,
     ATypeOfOtherStatesThanTheNettypesIsReported) {
  ElabFixture f;
  ElaborateWithPreprocessor(R"(nettype int ni;
module c(input ni n);
endmodule
module d(input wire integer n);
endmodule
module e(input var integer n);
endmodule
module f(input var int unsigned n);
endmodule
module t;
  integer n = 3;
  d ok(.*);
  e ok2(.*);
  c u(.*);
endmodule
module s;
  ni n;
  assign n = 3;
  d u(.*);
  e v(.n);
endmodule
module r;
  int n = 3;
  f u(.*);
endmodule
)",
                            f, "", true);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      14, "23.3.2.4"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'ni' to a "
                            "connection whose data type does not match it",
                            14, "23.3.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      19, "23.3.2.4"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'ni' to a "
                            "connection whose data type does not match it",
                            19, "23.3.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      20, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'ni' to a "
                            "connection whose data type does not match it",
                            20, "23.3.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      24, "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 7u);
}

TEST(PortConnectionRulesElaboration, ANetOfAnotherNettypeIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(nettype int ni;
nettype int mi;
module other(input mi n);
endmodule
module four(input var integer n);
endmodule
module both(inout wire logic signed [31:0] n);
endmodule
module t;
  ni n;
  assign n = 3;
  other a(.n(n));
  four b(.n(n));
  both c(.n(n));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' connects user-defined nettype 'mi' on "
                            "the instance side to non-matching nettype 'ni'",
                            12, "23.3.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'ni' to a "
                            "connection whose data type does not match it",
                            13, "23.3.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "user-defined nettype signal 'n' cannot connect to inout port 'n'", 14,
      "23.3.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(PortConnectionRulesElaboration, APortOfAnotherNettypeIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(nettype int ni;
nettype int mi;
module other(input mi n);
endmodule
module four(input var integer n);
endmodule
module both(inout wire logic signed [31:0] n);
endmodule
module mid(input ni n);
  other a(.n(n));
  four b(.n(n));
  both c(.n(n));
endmodule
module t;
  ni s;
  assign s = 3;
  mid m(s);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' connects user-defined nettype 'mi' on "
                            "the instance side to non-matching nettype 'ni'",
                            10, "23.3.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'ni' to a "
                            "connection whose data type does not match it",
                            11, "23.3.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "user-defined nettype signal 'n' cannot connect to inout port 'n'", 12,
      "23.3.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(NettypeBehindAnExplicitPort, AnotherNetOutsideIsReported) {
  ExpectEachReported(
      "23.3.3", {
                    {R"(nettype logic bit_net;
module mid(.w(x));
  inout bit_net x;
endmodule
module t;
  wire p;
  mid m(.w(p));
endmodule
)",
                     "inout port 'w' of user-defined nettype 'bit_net' is "
                     "connected to no net of that nettype; a port with a "
                     "nettype on one side only shall be an input or an output",
                     7},
                    {R"(nettype logic bit_net;
module mid(inout .w(x));
  bit_net x;
endmodule
module t;
  wire p;
  mid m(.w(p));
endmodule
)",
                     "inout port 'w' of user-defined nettype 'bit_net' is "
                     "connected to no net of that nettype; a port with a "
                     "nettype on one side only shall be an input or an output",
                     7},
                    {R"(nettype logic bit_net;
nettype logic other_net;
module mid(.w(x));
  inout bit_net x;
endmodule
module t;
  other_net p;
  mid m(.w(p));
endmodule
)",
                     "port 'w' connects user-defined nettype 'bit_net' on the "
                     "instance side to non-matching nettype 'other_net'; both "
                     "sides shall be the same nettype",
                     8},
                });
}

TEST(NettypeOnAPortWithoutAName, ASecondPortOfAnotherDataTypeIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(nettype logic [7:0] n8;
module mid(c[7:0], a[1:0]);
  input [7:0] c;
  input [1:0] a;
endmodule
module t;
  n8 p;
  assign p = 8'ha5;
  wire w;
  mid m(8'd0, p);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port '' joins user-defined nettype 'n8' to a "
                            "connection whose data type does not match it",
                            10, "23.3.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(NettypeOnAnEmptyPort, APortOfANonAnsiHeaderIsAccepted) {
  ElabFixture f;
  ElaborateSrc(R"(nettype real nr;
module mid(.w());
endmodule
module t;
  nr p;
  assign p = 1.5;
  mid m(.w(p));
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NettypeOnAnEmptyPort, AnOutputIsAccepted) {
  ElabFixture f;
  ElaborateSrc(R"(nettype real nr;
module mid(output .w());
endmodule
module t;
  nr p;
  mid m(.w(p));
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(NettypePortOnAnotherDataType, ItIsReportedBesideOneThatMatches) {
  ElabFixture f;
  ElaborateSrc(R"(nettype int nt;
module c(input nt n);
endmodule
module t;
  byte v;
  int w;
  c u(v);
  c x(w);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'n' joins user-defined nettype 'nt' to a "
                            "connection whose data type does not match it",
                            7, "23.3.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
