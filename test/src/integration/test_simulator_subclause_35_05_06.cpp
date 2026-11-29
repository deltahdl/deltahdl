#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "simulator/evaluation.h"

using namespace delta;

namespace {

int CountCharacters(const char* s) {
  int n = 0;
  while (s[n] != '\0') ++n;
  return n;
}
void GiveText(const char** o) { *o = "from C"; }
const char* ReturnedText() { return "returned"; }

TEST(DpiStringFormals, ADesignsStringsCrossAsTheirCharacters) {
  SimFixture f;
  RunWithImportsBound(
      "module t;\n"
      "  import \"DPI-C\" function int count_characters(input string s);\n"
      "  import \"DPI-C\" function void give_text(output string o);\n"
      "  import \"DPI-C\" function string returned_text();\n"
      "  string s = \"hello\";\n"
      "  string o;\n"
      "  string back;\n"
      "  int n;\n"
      "  initial begin\n"
      "    n = count_characters(s);\n"
      "    give_text(o);\n"
      "    back = returned_text();\n"
      "  end\n"
      "endmodule\n",
      f,
      {{"count_characters", reinterpret_cast<void*>(&CountCharacters)},
       {"give_text", reinterpret_cast<void*>(&GiveText)},
       {"returned_text", reinterpret_cast<void*>(&ReturnedText)}},
      "subclause_35_05_06_strings");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  auto* n = f.ctx.FindVariable("n");
  auto* o = f.ctx.FindVariable("o");
  auto* back = f.ctx.FindVariable("back");
  ASSERT_NE(n, nullptr);
  ASSERT_NE(o, nullptr);
  ASSERT_NE(back, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 5U);
  EXPECT_EQ(Logic4VecToString(o->value), "from C");
  EXPECT_EQ(Logic4VecToString(back->value), "returned");
}

}  // namespace
