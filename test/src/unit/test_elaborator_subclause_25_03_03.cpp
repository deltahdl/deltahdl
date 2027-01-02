#include <gtest/gtest.h>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace {

TEST(GenericInterfaceReference, MultipleGenericPortsElaborate) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "interface simple_bus;\n"
      "endinterface\n"
      "module cpuMod(interface d, interface j);\n"
      "endmodule\n"
      "module top;\n"
      "  simple_bus one(), two();\n"
      "  cpuMod c(.d(one), .j(two));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const RtlirModule& cpu = *design->top_modules[0]->children[2].resolved;
  ASSERT_EQ(cpu.ports.size(), 2u);
}

TEST(GenericInterfaceReference, NamedConnectionBindsGenericInterface) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "interface simple_bus;\n"
      "  logic req;\n"
      "endinterface\n"
      "module memMod(interface a, input logic clk);\n"
      "endmodule\n"
      "module top;\n"
      "  logic clk = 0;\n"
      "  simple_bus sb_intf();\n"
      "  memMod mem(.a(sb_intf), .clk(clk));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* top = design->top_modules[0];
  ASSERT_GE(top->children.size(), 2u);
  EXPECT_EQ(top->children[1].module_name, "memMod");
  EXPECT_NE(top->children[1].resolved, nullptr);
}

TEST(GenericInterfaceReference, PartialImplicitWithNamedGenericInterface) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "interface simple_bus;\n"
      "  logic req;\n"
      "endinterface\n"
      "module memMod(interface a, input logic clk);\n"
      "endmodule\n"
      "module top;\n"
      "  logic clk = 0;\n"
      "  simple_bus sb_intf();\n"
      "  memMod mem(.*, .a(sb_intf));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* top = design->top_modules[0];
  ASSERT_GE(top->children.size(), 2u);
  EXPECT_EQ(top->children[1].module_name, "memMod");
  EXPECT_NE(top->children[1].resolved, nullptr);
}

TEST(GenericInterfaceReference, ImplicitOnlyCannotReferenceGenericInterface) {
  ElabFixture f;
  ElaborateSrc(
      "interface simple_bus;\n"
      "  logic req;\n"
      "endinterface\n"
      "module memMod(interface a, input logic clk);\n"
      "endmodule\n"
      "module top;\n"
      "  logic clk = 0;\n"
      "  simple_bus a();\n"
      "  memMod mem(.*);\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection cannot reference generic interface "
      "port 'a' of module 'memMod'",
      9, "25.3.3"));
}

TEST(GenericInterfaceReference, FullExampleEndToEnd) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module memMod(interface a, input logic clk);\n"
      "endmodule\n"
      "module cpuMod(interface b, input logic clk);\n"
      "endmodule\n"
      "interface simple_bus;\n"
      "  logic req, gnt;\n"
      "  logic [7:0] addr, data;\n"
      "  logic [1:0] mode;\n"
      "  logic start, rdy;\n"
      "endinterface: simple_bus\n"
      "module top;\n"
      "  logic clk = 0;\n"
      "  simple_bus sb_intf();\n"
      "  memMod mem(.a(sb_intf), .clk(clk));\n"
      "  cpuMod cpu(.b(sb_intf), .clk(clk));\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* top = design->top_modules[0];
  ASSERT_GE(top->children.size(), 3u);
  EXPECT_EQ(top->children[0].module_name, "simple_bus");
  EXPECT_EQ(top->children[1].module_name, "memMod");
  EXPECT_EQ(top->children[2].module_name, "cpuMod");
}

TEST(GenericInterfaceReference, ImplicitGenericPortIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(
      "interface simple_bus; logic x; endinterface\n"
      "module memMod(interface sb_intf, input logic clk);\n"
      "endmodule\n"
      "module top;\n"
      "  logic clk = 0;\n"
      "  simple_bus sb_intf();\n"
      "  memMod mem(.*);\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection cannot reference generic interface "
      "port 'sb_intf' of module 'memMod'",
      7, "25.3.3"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "interface port 'sb_intf' of module 'memMod' "
                             "cannot be left unconnected",
                             7, "23.3.3.4"));
}

TEST(GenericInterfaceReference, ImplicitNameCannotReferenceGenericInterface) {
  ElabFixture f;
  ElaborateSrc(
      "interface simple_bus; logic req; endinterface\n"
      "module cpuMod(interface b, input logic clk); endmodule\n"
      "module top; logic clk = 0; simple_bus b(); cpuMod cpu(.b, .clk);\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .b port connection cannot reference generic interface "
      "port 'b' of module 'cpuMod'",
      3, "25.3.3"));
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .clk port connection cannot reference generic interface "
      "port 'clk' of module 'cpuMod'",
      3, "25.3.3"));
}

TEST(GenericInterfaceReference, ExplicitNameReachesGenericInterface) {
  EXPECT_TRUE(
      ElabOk("interface simple_bus; logic req; endinterface\n"
             "module cpuMod(interface b, input logic clk); endmodule\n"
             "module top; logic clk = 0; simple_bus b();\n"
             "  cpuMod cpu(.b(b), .clk);\n"
             "endmodule\n"));
}

TEST(GenericInterfaceReference,
     DISABLED_PositionalConnectionCannotReferenceGenericInterface) {
  ElabFixture f;
  ElaborateSrc(
      "interface simple_bus; logic req; endinterface\n"
      "module memMod(interface a, input logic clk); endmodule\n"
      "module top; logic clk = 0; simple_bus sb_intf();\n"
      "  memMod mem(sb_intf, clk);\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "positional port connection cannot reference generic interface "
      "port 'a' of module 'memMod'",
      4, "25.3.3"));
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(),
      "positional port connection cannot reference generic interface "
      "port 'clk' of module 'memMod'",
      4, "25.3.3"));
}

TEST(NetBehindAGenericPort, AProcedureOfTheModuleAroundTheInstanceIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  wire o;
endinterface
module mid(interface b);
endmodule
module t;
  bus i();
  mid m(.b(i));
  initial m.b.o = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "net 'm.b.o' cannot be the target of a procedural assignment", 9,
      "10.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(NetBehindAGenericPort, TwoDriversOfAUwireAreReportedAsThoseOfANet) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  uwire o;
endinterface
module mid(interface b);
endmodule
module t;
  bus i();
  mid m(.b(i));
  assign m.b.o = 1, m.b.o = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "uwire 'm.b.o' cannot have multiple drivers", 9,
                            "6.6.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(NetBehindAGenericPort,
     TwoDriversThroughAPortOfAnInterfaceInsideAnotherAreNotReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface inner;
  wire o;
endinterface
interface bus;
  inner n();
endinterface
module low(interface c);
  assign c.o = 1;
  assign c.o = 0;
endmodule
module mid(bus b);
  low l(.c(b.n));
endmodule
module t;
  bus i();
  mid m(i);
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
