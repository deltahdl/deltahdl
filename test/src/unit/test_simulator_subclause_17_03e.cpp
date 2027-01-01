#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(CheckerActualInAProcedureRun, ALocalIsFoundByEachFormOfConnection) {
  ExpectOutput(R"(checker c(logic clk, logic v);
    a1: assert property (@(posedge clk) v) $display("pass");
    else $display("fail"); endchecker
module t;
  logic clk = 0, a = 1;
  initial begin #5 clk = 1; #5 clk = 0; #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin
    automatic logic v = a;
    c u(.clk(clk), .v(v));
  end
endmodule
)",
               "pass\npass\n");
  ExpectOutput(R"(checker c(logic clk, logic v);
    a1: assert property (@(posedge clk) v) $display("pass");
    else $display("fail"); endchecker
module t;
  logic clk = 0, a = 1;
  initial begin #5 clk = 1; #5 clk = 0; #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin
    automatic logic v = a;
    c u(.clk, .v);
  end
endmodule
)",
               "pass\npass\n");
  ExpectOutput(R"(checker c(logic clk, logic v);
    a1: assert property (@(posedge clk) v) $display("pass");
    else $display("fail"); endchecker
module t;
  logic clk = 0, a = 1;
  initial begin #5 clk = 1; #5 clk = 0; #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin
    automatic logic v = a;
    c u(.*);
  end
endmodule
)",
               "pass\npass\n");
  ExpectOutput(R"(checker c(logic clk, int i);
    a1: assert property (@(posedge clk) i < 2) $display("pass");
    else $display("fail"); endchecker
module t;
  logic clk = 0;
  initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) for (int i = 0; i < 2; i++) c u(.*);
endmodule
)",
               "pass\npass\n");
}

TEST(CheckerActualInAProcedureRun, AnActionBlockReadsAStaticActual) {
  ExpectOutput(R"(checker c(logic clk, int n);
    a1: assert property (@(posedge clk) 1) $display("%0d", n); endchecker
module t; logic clk = 0; int k = 3; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) c u(.clk(clk), .n(k)); endmodule
)",
               "3\n");
  ExpectOutput(R"(checker c(logic clk, int n);
    a1: assert property (@(posedge clk) 1) $display("%0d", n); endchecker
module t; logic clk = 0; int k = 3; initial begin #5 clk = 1; #1 $finish(0); end
  c u(.clk(clk), .n(k)); endmodule
)",
               "3\n");
}

TEST(CheckerActualInAProcedureRun,
     AWildcardConnectsAnOutputThatAnAlwaysFfAssigns) {
  ExpectOutput(R"(checker c(logic clk, output bit n);
  always_ff @(posedge clk) n <= 1;
endchecker
module t;
  logic clk = 0;
  bit n;
  c u(.*);
  initial begin
    #4 $display("%0d", n);
    #1 clk = 1;
    #1 $display("%0d", n);
    $finish(0);
  end
endmodule
)",
               "0\n1\n");
}

TEST(CheckerConnectionNameRun, AWildcardConnectsAFourStateVariableOfItsType) {
  ExpectOutput(
      R"(checker c(logic clk, integer n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; integer n = 3; c u(.*); initial begin #5 clk = 1; #1 $finish(0); end endmodule
)",
      "pass\n");
  ExpectOutput(
      R"(checker c(logic clk, logic signed [7:0] n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; logic signed [7:0] n = 3; c u(.*); initial begin #5 clk = 1; #1 $finish(0); end endmodule
)",
      "pass\n");
  ExpectOutput(
      R"(checker c(logic clk, logic [7:0] n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; logic [7:0] n = 3; c u(.*); initial begin #5 clk = 1; #1 $finish(0); end endmodule
)",
      "pass\n");
}

TEST(CheckerConnectionNameRun, ATwoStateFormalTakesAVariableOfItsType) {
  ExpectOutput(
      R"(checker c(logic clk, bit n); a1: assert property (@(posedge clk) n == 1) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; bit n = 1; c u(.*); initial begin #5 clk = 1; #1 $finish(0); end endmodule
)",
      "pass\n");
  ExpectOutput(
      R"(checker c(logic clk, byte n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; byte n = 3; c u(.*); initial begin #5 clk = 1; #1 $finish(0); end endmodule
)",
      "pass\n");
  ExpectOutput(
      R"(checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; int n = 3; c u(.*); initial begin #5 clk = 1; #1 $finish(0); end endmodule
)",
      "pass\n");
  ExpectOutput(
      R"(checker c(input logic clk, input int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; int n = 3; c u(.*); initial begin #5 clk = 1; #1 $finish(0); end endmodule
)",
      "pass\n");
  ExpectOutput(
      R"(checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; int n = 3; c u(.clk, .n); initial begin #5 clk = 1; #1 $finish(0); end endmodule
)",
      "pass\n");
}

TEST(CheckerConnectionNameRun, DISABLED_AnImportOfTheBlockIsConnected) {
  ExpectOutput(R"(package p; int n = 3; endpackage
checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::n; c u(.clk(clk), .n(n)); end endmodule
)",
               "pass\n");
  ExpectOutput(R"(package p; int n = 3; endpackage
checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::n; c u(.clk, .n); end endmodule
)",
               "pass\n");
  ExpectOutput(R"(package p; int n = 3; endpackage
checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::n; c u(.*); end endmodule
)",
               "pass\n");
  ExpectOutput(R"(package p; int n = 3; endpackage
checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; int n = 7; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::n; c u(.*); end endmodule
)",
               "pass\n");
  ExpectOutput(R"(package p; int n = 3; endpackage
checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::*; c u(.clk, .n); end endmodule
)",
               "pass\n");
  ExpectOutput(R"(package p; integer n = 3; endpackage
checker c(logic clk, integer n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::n; c u(clk, n); end endmodule
)",
               "pass\n");
  ExpectOutput(R"(package p; integer n = 3; endpackage
checker c(logic clk, integer n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; integer n = 7; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::n; c u(.clk(clk), .n(n)); end endmodule
)",
               "pass\n");
  ExpectOutput(R"(package p; integer n = 3; endpackage
checker c(logic clk, integer n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; integer n = 7; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::n; c u(.*); end endmodule
)",
               "pass\n");
  ExpectOutput(R"(package p; integer n = 3; endpackage
checker c(logic clk, integer n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::*; c u(.clk(clk), .n(n)); end endmodule
)",
               "pass\n");
}

TEST(CheckerConnectionNameRun, DISABLED_ALetOfTheBlockIsConnected) {
  ExpectOutput(
      R"(checker c(logic clk, logic n); a1: assert property (@(posedge clk) n) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0, n = 0; always @(posedge clk) begin let n = 1'b1; c u(.*); end initial begin #5 clk = 1; #1 $finish(0); end endmodule
)",
      "pass\n");
}

TEST(CheckerConnectionNameRun, AnAssertionReadsWhatItsBlockImports) {
  ExpectOutput(R"(package p; integer n = 3; endpackage
module t; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin import p::n; a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); end endmodule
)",
               "pass\n");
}

TEST(CheckerConnectionNameRun, AParameterOfTheBlockHidesTheModulesVariable) {
  ExpectOutput(
      R"(checker c(logic clk, integer n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; integer n = 7; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin localparam integer n = 3; c u(.clk(clk), .n(n)); end endmodule
)",
      "pass\n");
}

TEST(CheckerConnectionNameRun, AnImportOfTheModuleIsConnected) {
  ExpectOutput(R"(package p; integer n = 3; endpackage
checker c(logic clk, integer n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; import p::n; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin c u(.clk(clk), .n(n)); end endmodule
)",
               "pass\n");
}

TEST(CheckerConnectionNameRun, ANameTheBlockDeclaresLaterIsNotTheOneConnected) {
  ExpectOutput(R"(package p; integer n = 3; endpackage
checker c(logic clk, integer k); a1: assert property (@(posedge clk) k == 3) $display("imported"); else $display("other"); endchecker
module t; import p::*; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  if (1) begin : g
    always @(posedge clk) c u(.clk(clk), .k(n));
    integer n = 7;
  end
endmodule
)",
               "imported\n");
}

TEST(CheckerConnectionNameRun,
     AWildcardTakesWhatTheSameListImportsInEitherOrder) {
  ExpectOutput(R"(package p; integer n = 3; endpackage
checker c(logic clk, integer n = 7, integer k = 0); a1: assert property (@(posedge clk) n == 3) $display("imported"); else $display("default"); endchecker
module t; import p::*; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) c u(.k(n), .*);
endmodule
)",
               "imported\n");
  ExpectOutput(R"(package p; integer n = 3; endpackage
module c(input var integer n = 7, input var integer k = 0);
  initial #(k == 3 ? 1 : 9) $display("%0d", n);
endmodule
module t;
  import p::*;
  c u(.k(n), .*);
  c v(.*, .k(n));
endmodule
)",
               "3\n3\n");
}

TEST(CheckerConnectionNameRun, ATwoStateFormalOfEachTypeTakesAVariableOfIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          R"(checker c(logic clk, bit a, byte b, shortint s, int i, longint l, bit [7:0] v, bit signed [7:0] w);
  a1: assert property (@(posedge clk) a == 1 && b == -2 && s == -3 && i == -4 && l == -5 && v == 250 && w == -7)
    $display("pass");
  else $display("fail");
endchecker
module t;
  logic clk = 0;
  bit a = 1;
  byte b = -2;
  shortint s = -3;
  int i = -4;
  longint l = -5;
  bit [7:0] v = 250;
  bit signed [7:0] w = -7;
  c x(.*);
  c y(.clk, .a, .b, .s, .i, .l, .v, .w);
  initial begin
    #5 clk = 1;
    #1 $finish(0);
  end
endmodule
)",
          f),
      "pass\npass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(CheckerConnectionNameRun, ATwoStateFormalOfANamedTypeTakesAVariableOfIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef bit signed [3:0] nibble;
typedef enum bit [1:0] {red, green, blue} color;
typedef struct packed {bit [3:0] hi; byte lo;} pair;
checker c(logic clk, nibble a, color b, pair d);
  a1: assert property (@(posedge clk) a == -2 && b == blue && d == 12'h4ff)
    $display("pass");
  else $display("fail");
endchecker
module t;
  logic clk = 0;
  nibble a = -2;
  color b = blue;
  pair d = 12'h4ff;
  c x(.*);
  c y(.clk, .a, .b, .d);
  initial begin
    #5 clk = 1;
    #1 $finish(0);
  end
endmodule
)",
                       f),
            "pass\npass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(CheckerConnectionNameRun, ATwoStateFormalIsConnectedInEachPlace) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(checker c(logic clk, int n);
  a1: assert property (@(posedge clk) n == 3) $display("pass");
  else $display("fail");
endchecker
checker outer(logic clk, int n);
  c x(.*);
endchecker
interface bus(input logic clk);
  int n = 3;
  c x(.clk, .n);
endinterface
program p(input logic clk);
  int n = 3;
  c x(.*);
endprogram
module t;
  logic clk = 0;
  int n = 3;
  bus b(clk);
  p q(clk);
  outer o(.*);
  if (1) begin : g
    c x(.*);
  end
  always @(posedge clk) c x(.clk, .n);
  initial begin
    #5 clk = 1;
    #5 clk = 0;
    $finish(0);
  end
endmodule
)",
                       f),
            "pass\npass\npass\npass\npass\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
