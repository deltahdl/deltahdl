#include <gtest/gtest.h>

#include <cstdint>
#include <cstdio>
#include <fstream>
#include <string>

#include "fixture_simulator.h"
#include "helpers_lower_run.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

std::string WritePersonalityFile(const std::string& tag,
                                 const std::string& data) {
  std::string path = "/tmp/deltahdl_t201604_" + tag + ".mem";
  std::ofstream ofs(path);
  ofs << data;
  ofs.close();
  return path;
}

TEST(PlaPersonalityFormat, ArrayFormatExampleOneLoadedFromReadmembFile) {
  SimFixture f;
  std::string path =
      WritePersonalityFile("example1", "1100000\n0011100\n0000111\n");
  std::string src =
      "module t;\n"
      "  logic a1, a2, a3, a4, a5, a6, a7;\n"
      "  logic b1, b2, b3;\n"
      "  logic [1:7] mem [1:3];\n"
      "  initial begin\n"
      "    a1 = 1; a2 = 1; a3 = 1; a4 = 0; a5 = 1; a6 = 1; a7 = 1;\n"
      "    $readmemb(\"" +
      path +
      "\", mem);\n"
      "    $async$and$array(mem, {a1,a2,a3,a4,a5,a6,a7}, {b1,b2,b3});\n"
      "  end\n"
      "endmodule\n";
  auto* design = ElaborateSrc(src.c_str(), f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  std::remove(path.c_str());
  auto* b1 = f.ctx.FindVariable("b1");
  auto* b2 = f.ctx.FindVariable("b2");
  auto* b3 = f.ctx.FindVariable("b3");
  ASSERT_NE(b1, nullptr);
  ASSERT_NE(b2, nullptr);
  ASSERT_NE(b3, nullptr);
  EXPECT_EQ(b1->value.ToUint64(), 1u);
  EXPECT_EQ(b2->value.ToUint64(), 0u);
  EXPECT_EQ(b3->value.ToUint64(), 1u);
}

TEST(PlaPersonalityFormat, PlaneFormatCodesLoadedFromReadmembFile) {
  SimFixture f;
  std::string path = WritePersonalityFile("planecodes", "1z\n0z\n");
  std::string src =
      "module t;\n"
      "  logic [1:2] in;\n"
      "  logic [1:2] mem [1:2];\n"
      "  logic [1:2] out;\n"
      "  initial begin\n"
      "    in = 2'b11;\n"
      "    $readmemb(\"" +
      path +
      "\", mem);\n"
      "    $sync$and$plane(mem, in, out);\n"
      "  end\n"
      "endmodule\n";
  uint64_t out = RunModule(f, src.c_str(), "out");
  std::remove(path.c_str());
  EXPECT_EQ(out, 0b10u);
}

}  // namespace
