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

}  // namespace
