#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"

using namespace delta;

namespace {

int WriteThenPeek(int* v) {
  auto peek = NamedExport<int (*)()>("sv_peek");
  *v = 9;
  return peek == nullptr ? -1 : peek();
}

void RunPeekDuring(const std::string& direction, SimFixture& f) {
  RunWithImportsBound(
      "module t;\n"
      "  import \"DPI-C\" context function int during(" +
          direction +
          " int v);\n"
          "  export \"DPI-C\" function sv_peek;\n"
          "  int a = 5;\n"
          "  int events, woken, seen;\n"
          "  function int sv_peek();\n"
          "    return a * 100 + events * 10 + woken;\n"
          "  endfunction\n"
          "  always @(a) events++;\n"
          "  initial begin wait (a == 9); woken = 1; end\n"
          "  initial #1 seen = during(a);\n"
          "endmodule\n",
      f, {{"during", reinterpret_cast<void*>(&WriteThenPeek)}},
      "annex_h_06_04_during");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(DpiValueChanges, ADesignsInoutChangesOnceAfterTheImportReturns) {
  SimFixture f;
  RunPeekDuring("inout", f);
  EXPECT_EQ(DesignValue(f, "seen"), 500U);
  EXPECT_EQ(DesignValue(f, "a"), 9U);
  EXPECT_EQ(DesignValue(f, "events"), 1U);
  EXPECT_EQ(DesignValue(f, "woken"), 1U);
}

TEST(DpiValueChanges, ADesignsOutputChangesOnceAfterTheImportReturns) {
  SimFixture f;
  RunPeekDuring("output", f);
  EXPECT_EQ(DesignValue(f, "seen"), 500U);
  EXPECT_EQ(DesignValue(f, "a"), 9U);
  EXPECT_EQ(DesignValue(f, "events"), 1U);
  EXPECT_EQ(DesignValue(f, "woken"), 1U);
}

void LeaveInout(int* v) { *v += 0; }

TEST(DpiValueChanges, AnInoutLeftAsItWasRaisesNoChangeInADesign) {
  SimFixture f;
  RunWithImportsBound(
      "module t;\n"
      "  import \"DPI-C\" function void leave(inout int v);\n"
      "  int a = 5;\n"
      "  int events;\n"
      "  always @(a) events++;\n"
      "  initial #1 leave(a);\n"
      "endmodule\n",
      f, {{"leave", reinterpret_cast<void*>(&LeaveInout)}},
      "annex_h_06_04_leave");
  EXPECT_EQ(DesignValue(f, "a"), 5U);
  EXPECT_EQ(DesignValue(f, "events"), 0U);
}

}  // namespace
