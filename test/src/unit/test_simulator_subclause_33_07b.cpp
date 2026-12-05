#include <gtest/gtest.h>

#include <initializer_list>

#include "fixture_library_binding_vpi_run.h"
#include "simulator/vpi_user.h"

using namespace delta;

namespace {

TEST_F(LibraryBindingVpiRun, InstanceReportsItsLibraryAndCell) {
  Run("module adder; endmodule\n"
      "module top; adder a2(); endmodule\n");
  vpiHandle a2 = By("top.a2");
  ASSERT_NE(a2, nullptr);
  EXPECT_STREQ(vpi_get_str(vpiLibrary, a2), "work");
  EXPECT_STREQ(vpi_get_str(vpiCell, a2), "adder");
  EXPECT_STREQ(vpi_get_str(vpiConfig, a2), "");
}

TEST_F(LibraryBindingVpiRun, InstanceBoundUnderAConfigReportsTheConfig) {
  RunUnderConfig(
      "module adder; endmodule\n"
      "module top; adder a1(); endmodule\n"
      "config cfg1; design work.top; endconfig\n");
  vpiHandle a1 = By("top.a1");
  ASSERT_NE(a1, nullptr);
  EXPECT_STREQ(vpi_get_str(vpiConfig, a1), "work.cfg1");
}

TEST_F(LibraryBindingVpiRun,
       DISABLED_TopInstanceReportsTheConfigOfItsDesignStatement) {
  RunUnderConfig(
      "module adder; endmodule\n"
      "module top; adder a1(); endmodule\n"
      "config cfg1; design work.top; endconfig\n");
  EXPECT_EQ(StrOf(vpiConfig, "top"), "work.cfg1");
}

TEST_F(LibraryBindingVpiRun, UseClauseBindingReportsTheCellItNames) {
  RunUnderConfig(
      "module adder; endmodule\n"
      "module fast; endmodule\n"
      "module top; adder a2(); endmodule\n"
      "config cfg1;\n"
      "  design work.top;\n"
      "  instance top.a2 use work.fast;\n"
      "endconfig\n");
  EXPECT_EQ(StrOf(vpiCell, "top.a2"), "fast");
  EXPECT_EQ(StrOf(vpiLibrary, "top.a2"), "work");
}

TEST_F(LibraryBindingVpiRun, DelegatedSubtreeReportsTheNestedConfig) {
  RunUnderConfig(
      "module m; endmodule\n"
      "module adder; m f1(); endmodule\n"
      "module top; adder a1(); adder a2(); endmodule\n"
      "config cfg6;\n"
      "  design work.top;\n"
      "  instance top.a2 use work.cfg5:config;\n"
      "endconfig\n"
      "config cfg5;\n"
      "  design work.adder;\n"
      "endconfig\n");
  EXPECT_EQ(StrOf(vpiConfig, "top.a1"), "work.cfg6");
  EXPECT_EQ(StrOf(vpiConfig, "top.a1.f1"), "work.cfg6");
  EXPECT_EQ(StrOf(vpiConfig, "top.a2"), "work.cfg5");
  EXPECT_EQ(StrOf(vpiConfig, "top.a2.f1"), "work.cfg5");
}

TEST_F(LibraryBindingVpiRun, VpiBindingPropertiesAreModuleScoped) {
  Run("module adder(input a); wire n; endmodule\n"
      "module top; wire x; adder a2(x); endmodule\n");
  vpiHandle a2 = By("top.a2");
  ASSERT_NE(a2, nullptr);
  EXPECT_STREQ(vpi_get_str(vpiCell, a2), "adder");
  for (vpiHandle inside : {Named(vpiPort, a2, "a"), By("top.a2.n")}) {
    ASSERT_NE(inside, nullptr);
    EXPECT_EQ(vpi_get_str(vpiLibrary, inside), nullptr);
    EXPECT_EQ(vpi_get_str(vpiCell, inside), nullptr);
    EXPECT_EQ(vpi_get_str(vpiConfig, inside), nullptr);
  }
}

}  // namespace
