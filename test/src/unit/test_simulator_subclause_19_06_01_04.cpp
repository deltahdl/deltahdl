#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "simulator/coverage.h"
#include "simulator/coverage_types.h"

using namespace delta;

namespace {

TEST(CovergroupInstanceSim,
     CrossSetExpressionSelectsTheProductsHoldingItsTuples) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] a, b; int n, t;\n"
                       "  covergroup cg;\n"
                       "    coverpoint a; coverpoint b;\n"
                       "    X: cross a, b { bins one = '{ '{1,2}, '{3,0} }; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin a = 1; b = 2; c.sample(); "
                       "void'(c.X.get_inst_coverage(n, t)); $display(\"n=%0d "
                       "t=%0d\", n, t); end\n"
                       "endmodule\n",
                       f),
            "n=1 t=15\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim,
     CrossSetFunctionSelectsTheProductsHoldingTheTuplesItReturns) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] a, b; int n, t;\n"
                       "  covergroup cg;\n"
                       "    coverpoint a; coverpoint b;\n"
                       "    X: cross a, b {\n"
                       "      function CrossQueueType mysel();\n"
                       "        mysel.push_back('{1,2});\n"
                       "        mysel.push_back('{3,0});\n"
                       "      endfunction\n"
                       "      bins one = mysel();\n"
                       "    }\n"
                       "  endgroup\n"
                       "  cg d = new;\n"
                       "  cg c = new;\n"
                       "  initial begin a = 1; b = 2; c.sample(); "
                       "void'(c.X.get_inst_coverage(n, t)); $display(\"n=%0d "
                       "t=%0d\", n, t); end\n"
                       "endmodule\n",
                       f),
            "n=1 t=15\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(CovergroupInstanceSim,
     CrossSetQueueAndSliceSelectTheProductsHoldingTuples) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  bit [1:0] a, b; int n, t, m, u;\n"
                       "  typedef struct { bit [1:0] a; bit [1:0] b; } vt;\n"
                       "  vt q[$] = '{ '{1,2}, '{3,0} };\n"
                       "  covergroup cg;\n"
                       "    coverpoint a; coverpoint b;\n"
                       "    X: cross a, b { bins one = q; }\n"
                       "    Y: cross a, b { bins one = q[0:$]; }\n"
                       "  endgroup\n"
                       "  cg c = new;\n"
                       "  initial begin a = 1; b = 2; c.sample(); "
                       "void'(c.X.get_inst_coverage(n, t)); "
                       "void'(c.Y.get_inst_coverage(m, u)); $display(\"%0d %0d "
                       "%0d %0d\", n, t, m, u); end\n"
                       "endmodule\n",
                       f),
            "1 15 1 15\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

std::string SetBinTuples(const char* group_name) {
  SimFixture f;
  RunCapture(
      "module top;\n"
      "  bit [1:0] a, b;\n"
      "  typedef struct { bit [1:0] ca; bit [1:0] cb; } pv_t;\n"
      "  typedef pv_t pq_t[$];\n"
      "  typedef struct { bit [3:0] w; } other_t;\n"
      "  other_t oq[$] = '{ '{4'h5} };\n"
      "  covergroup cg (int lim);\n"
      "    ca: coverpoint a { bins lo = {[0:1]}; bins hi = {[2:3]}; }\n"
      "    cb: coverpoint b { bins lo = {[0:1]}; bins hi = {[2:3]}; }\n"
      "    X: cross ca, cb {\n"
      "      function CrossQueueType mk(int n);\n"
      "        for (int i = 0; i < n; i++) mk.push_back('{i, i});\n"
      "      endfunction\n"
      "      bins d = '{ '{0,0}, '{2,0} };\n"
      "      bins m2 = '{ '{0,0}, '{1,1}, '{0,2} } matches 2;\n"
      "      bins all = '{ '{0,2}, '{0,3}, '{1,2}, '{1,3}, '{2,2} } "
      "matches $;\n"
      "      bins fn = mk(lim);\n"
      "      bins cst = pq_t'(oq);\n"
      "    }\n"
      "  endgroup\n"
      "  cg c = new(1);\n"
      "  cg g = new(3);\n"
      "  cg z = new(0);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
  const CoverGroup* group = f.ctx.CoverageData().FindGroup(group_name);
  if (group == nullptr || group->crosses.empty()) return "no cross";
  std::string tuples;
  for (const CrossBin& bin : group->crosses[0].bins) {
    if (bin.name.rfind('<', 0) == 0) continue;
    tuples += bin.name + "=" + std::to_string(bin.bin_tuples.size()) + " ";
  }
  return tuples;
}

TEST(CovergroupInstanceSim, SetPoliciesOverMultiValueBinsFromSource) {
  EXPECT_EQ(SetBinTuples("c"), "d=2 m2=1 all=1 fn=1 cst=1 ");
}

TEST(CovergroupInstanceSim, ACrossFunctionOfAFormalGivesBinsPerInstance) {
  EXPECT_EQ(SetBinTuples("g"), "d=2 m2=1 all=1 fn=2 cst=1 ");
}

TEST(CovergroupInstanceSim, AnEmptyQueueFromACrossFunctionSelectsNoTuple) {
  std::string tuples = SetBinTuples("z");
  EXPECT_TRUE(tuples == "d=2 m2=1 all=1 cst=1 " ||
              tuples == "d=2 m2=1 all=1 fn=0 cst=1 ")
      << tuples;
}

}  // namespace
