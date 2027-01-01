#include <gtest/gtest.h>

#include <cstdint>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(PortCoercionElaboration, InputDrivenInsideModuleWarns) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input wire a);\n"
      "  assign a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire x;\n"
      "  child u(.a(x));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_GT(WarningCount(f.diag), 0u);
}

TEST(PortCoercionElaboration, OutputWithExternalDriverWarns) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(output wire b);\n"
      "  assign b = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire y;\n"
      "  assign y = 1'b0;\n"
      "  child u(.b(y));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_GT(WarningCount(f.diag), 0u);
}

TEST(PortCoercionElaboration, CorrectDirectionsNoWarning) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input logic [7:0] a, output logic [7:0] b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] x, y;\n"
      "  child u(.a(x), .b(y));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(PortCoercionElaboration, InoutPortNeedsNoCoercion) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(inout wire data);\n"
      "  assign data = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire bus;\n"
      "  assign bus = 1'b0;\n"
      "  child u(.data(bus));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(PortCoercionElaboration, VectorInputDrivenInsideModuleWarns) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(input wire [7:0] a);\n"
      "  assign a = 8'hFF;\n"
      "endmodule\n"
      "module top;\n"
      "  wire [7:0] x;\n"
      "  child u(.a(x));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_GT(WarningCount(f.diag), 0u);
}

TEST(PortCoercionElaboration, PositionalConnectionOutputWarns) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(output wire b);\n"
      "  assign b = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire y;\n"
      "  assign y = 1'b0;\n"
      "  child u(y);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_GT(WarningCount(f.diag), 0u);
}

TEST(PortCoercionElaboration, NonAnsiInputPortDrivenWarns) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(a);\n"
      "  input a;\n"
      "  assign a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire x;\n"
      "  child u(.a(x));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_GT(WarningCount(f.diag), 0u);
}

TEST(PortCoercionElaboration,
     NonAnsiInputPortRedeclaredAsVariableDrivenErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(a);\n"
      "  input a;\n"
      "  reg a;\n"
      "  initial a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire x;\n"
      "  child u(.a(x));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "is declared as an input port and cannot be the "
                            "target of an assignment",
                            4, "23.3.3.2"));
}

TEST(PortCoercionElaboration, NonAnsiVarInputPortDrivenErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(a);\n"
      "  input var a;\n"
      "  initial a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire x;\n"
      "  child u(.a(x));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "is declared as an input port and cannot be the "
                            "target of an assignment",
                            3, "23.3.3.2"));
}

TEST(PortCoercionElaboration, ADrivenInputVariableIsNotCoerced) {
  ElabFixture f;
  ElaborateSrc(
      "module leaf(input var logic a);\n"
      "  assign a = 1'b1;\n"
      "endmodule\n"
      "module top;\n"
      "  wire w;\n"
      "  leaf u(.a());\n"
      "  leaf v(.a(w));\n"
      "  leaf x(.a(1'b1));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'a' is declared as an input port and "
                            "cannot be the target of an assignment",
                            2, "23.3.3.2"));
  for (uint32_t line : {6u, 7u, 8u}) {
    EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                                "port 'a' is declared as input but is driven "
                                "inside module 'leaf'",
                                line, "23.3.3.1"));
  }
}

TEST(PortCoercionElaboration, ADrivenInputIsKnownByItsNameInside) {
  ElabFixture driven;
  ElaborateSrc(R"(module m(.a(x), .x(y));
  input x;
  inout y;
  assign x = 1'b1;
endmodule
module t;
  wire p, q;
  m u(.a(p), .x(q));
  initial #1 $display("%b %b", u.x, q);
endmodule
)",
               driven);
  EXPECT_FALSE(driven.diag.HasErrors());
  EXPECT_TRUE(ReportedWarning(driven.diag.Diagnostics(),
                              "port 'a' is declared as input but is driven "
                              "inside module 'm'",
                              8, "23.3.3.1"));
  EXPECT_EQ(WarningCount(driven.diag), 1u);
  ElabFixture crossed;
  ElaborateSrc(R"(module m(.a(b), .b(a));
  input b;
  output a;
  assign a = ~b;
endmodule
module t;
  logic i = 0;
  wire o, q;
  m u(.a(i), .b(o));
  m v(i, q);
  initial begin
    #1 $display("%b %b", o, q);
    i = 1;
    #1 $display("%b %b", o, q);
  end
endmodule
)",
               crossed);
  EXPECT_FALSE(crossed.diag.HasErrors());
  EXPECT_EQ(WarningCount(crossed.diag), 0u);
}

}  // namespace
