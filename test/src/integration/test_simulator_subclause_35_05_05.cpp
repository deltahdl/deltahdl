#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/sim_context.h"

using namespace delta;

namespace {

char NegativeByte() { return -100; }
void WriteNegativeByte(char* b) { *b = -100; }
unsigned int AllOnes() { return 0xFFFFFFFFU; }

TEST(DpiFunctionResult, AResultAndAnOutputAreSignedAsTheirTypesAre) {
  SimFixture f;
  RunWithImportsBound(
      "module t;\n"
      "  import \"DPI-C\" function byte negative_byte();\n"
      "  import \"DPI-C\" function void write_negative_byte(output byte b);\n"
      "  import \"DPI-C\" function int unsigned all_ones();\n"
      "  int r;\n"
      "  int o;\n"
      "  longint u;\n"
      "  initial begin\n"
      "    r = negative_byte();\n"
      "    write_negative_byte(o);\n"
      "    u = all_ones();\n"
      "  end\n"
      "endmodule\n",
      f,
      {{"negative_byte", reinterpret_cast<void*>(&NegativeByte)},
       {"write_negative_byte", reinterpret_cast<void*>(&WriteNegativeByte)},
       {"all_ones", reinterpret_cast<void*>(&AllOnes)}},
      "subclause_35_05_05_signedness");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  auto* r = f.ctx.FindVariable("r");
  auto* o = f.ctx.FindVariable("o");
  auto* u = f.ctx.FindVariable("u");
  ASSERT_NE(r, nullptr);
  ASSERT_NE(o, nullptr);
  ASSERT_NE(u, nullptr);
  EXPECT_EQ(r->value.ToUint64(), 0xFFFFFF9CU);
  EXPECT_EQ(o->value.ToUint64(), 0xFFFFFF9CU);
  EXPECT_EQ(u->value.ToUint64(), 0xFFFFFFFFU);
}

}  // namespace
