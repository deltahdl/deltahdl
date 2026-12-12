#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(ConstantClassPropertySim, GlobalConstantReadBack) {
  EXPECT_EQ(RunAndGet("class Jumbo_Packet;\n"
                      "  const int max_size = 9 * 1024;\n"
                      "  byte payload [];\n"
                      "  function new(int size);\n"
                      "    payload = new[size > max_size ? max_size : size];\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    Jumbo_Packet p;\n"
                      "    p = new(100);\n"
                      "    result = p.max_size;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            9u * 1024u);
}

TEST(ConstantClassPropertySim, InstanceConstantAssignedInConstructor) {
  EXPECT_EQ(RunAndGet("class Big_Packet;\n"
                      "  const int size;\n"
                      "  function new();\n"
                      "    size = 4096;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    Big_Packet p;\n"
                      "    p = new;\n"
                      "    result = p.size;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            4096u);
}

TEST(ConstantClassPropertySim, StaticGlobalConstantSharedAcrossInstances) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Config;\n"
      "  static const int VERSION = 3;\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    Config a, b;\n"
      "    a = new;\n"
      "    b = new;\n"
      "    r1 = a.VERSION;\n"
      "    r2 = b.VERSION;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 3u}, {"r2", 3u}});
}

TEST(ConstantClassPropertySim, GlobalAndInstanceConstTogether) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Packet;\n"
      "  const int max_size = 1024;\n"
      "  const int size;\n"
      "  function new(int s);\n"
      "    size = s;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int r_max, r_size;\n"
      "  initial begin\n"
      "    Packet p;\n"
      "    p = new(256);\n"
      "    r_max = p.max_size;\n"
      "    r_size = p.size;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r_max", 1024u}, {"r_size", 256u}});
}

TEST(ConstantClassPropertySim, InstanceConstantDifferentPerObject) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  const int id;\n"
      "  function new(int i);\n"
      "    id = i;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    C a, b;\n"
      "    a = new(10);\n"
      "    b = new(20);\n"
      "    r1 = a.id;\n"
      "    r2 = b.id;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 10u}, {"r2", 20u}});
}

}  // namespace
