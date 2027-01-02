#include <gtest/gtest.h>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ModulePathSourcesRun, EachSourceDelaysTheSharedDestinationByItsOwnPath) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module m(input a, input b, output q);\n"
                       "  assign q = a ^ b;\n"
                       "  specify\n"
                       "    (a => q) = 10;\n"
                       "    (b => q) = 12;\n"
                       "  endspecify\n"
                       "endmodule\n"
                       "module top;\n"
                       "  logic a, b;\n"
                       "  wire tq;\n"
                       "  m u(.a(a), .b(b), .q(tq));\n"
                       "  always @(tq) if ($time >= 50)\n"
                       "    $display(\"t=%0t q=%b\", $time, tq);\n"
                       "  initial begin\n"
                       "    a = 0; b = 0;\n"
                       "    #50 a = 1;\n"
                       "    #50 b = 1;\n"
                       "    #50 a = 0;\n"
                       "    #50 b = 0;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "t=60 q=1\nt=112 q=0\nt=160 q=1\nt=212 q=0\n");
}

TEST(PathFromANetBehindTwoPorts, AnInputFirstIsAPathSource) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module d(input .i(x), output .j(x), output y);
  wire x;
  assign y = x;
  specify
    (x => y) = 5;
  endspecify
endmodule
module t;
  logic a = 0;
  wire p, q;
  d u(.i(a), .j(p), .y(q));
  initial begin
    #10 a = 1;
    #4 $display("%b", q);
    #2 $display("%b", q);
  end
endmodule
)",
                       f),
            "0\n1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(PathFromANetBehindTwoPorts, AnOutputFirstIsAPathSource) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module d(output .j(x), input .i(x), output y);
  wire x;
  assign y = x;
  specify
    (x => y) = 5;
  endspecify
endmodule
module t;
  logic a = 0;
  wire p, q;
  d u(.i(a), .j(p), .y(q));
  initial begin
    #10 a = 1;
    #4 $display("%b", q);
    #2 $display("%b", q);
  end
endmodule
)",
                       f),
            "0\n1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
