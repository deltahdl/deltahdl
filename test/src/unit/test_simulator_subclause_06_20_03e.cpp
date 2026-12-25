#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "helpers_final_output.h"
#include "helpers_instance_type_procedures.h"

namespace {

constexpr InstanceTypeSpelling kTypeParameter{"type T = int", "T", "T", ""};

TEST(ProceduralTypeParameterSim, EachInstanceDeclaresItsLocalsWithItsType) {
  ExpectEachInstanceTakesItsType(kTypeParameter, {"byte", "int", "shortint"},
                                 ByteIntShortintExpected());
}

TEST(ProceduralTypeParameterSim, GenerateLoopInstancesTakeTheirOwnTypes) {
  ExpectEachLoopInstanceTakesItsType(kTypeParameter, "T(logic [4*i+3:0])");
}

TEST(ProceduralTypeParameterSim,
     ACheckerInAGenerateBlockTakesTheTypeOfItsOwnInstance) {
  const std::string kSub =
      "module sub #(type T = int);\n"
      "  checker ck;\n"
      "    final begin\n"
      "      T l;\n"
      "      l = 300;\n"
      "      $display(\"%m %0d %0d\", l, $bits(l));\n"
      "    end\n"
      "  endchecker\n"
      "  if (1) begin : g\n"
      "    ck c();\n"
      "  end\n"
      "endmodule\n";
  const std::vector<std::string> kExpected{"t.a.g.c 44 8", "t.b.g.c 300 32"};
  EXPECT_EQ(
      SortedOutput(kSub +
                   "module t; sub #(byte) a(); sub #(int) b(); endmodule\n"),
      kExpected);
  EXPECT_EQ(
      SortedOutput(kSub +
                   "module t; sub #(int) b(); sub #(byte) a(); endmodule\n"),
      kExpected);
}

}  // namespace
