#include <gtest/gtest.h>

#include <string>

#include "fixture_config_run.h"
#include "fixture_library_binding_vpi_run.h"
#include "fixture_scratch_dir.h"
#include "simulator/vpi_user.h"

using namespace delta;

namespace {

constexpr const char* kExampleMap =
    "library rtlLib top.v;\n"
    "library aLib adder.*;\n"
    "library gateLib adder.vg;\n";

constexpr const char* kSelectingRules =
    "config cfg1;\n"
    "  design rtlLib.top;\n"
    "  default liblist aLib rtlLib;\n"
    "  instance top.a2 liblist gateLib;\n"
    "endconfig\n";

class LibraryMapVpiRun : public LibraryBindingVpiRun {
 protected:
  void RunMapped(const std::string& map_text) {
    ASSERT_TRUE(design_.map.LoadMapFile(tmp_.Write("lib.map", map_text)));
    const std::string kAdder =
        "module adder; m f1(); endmodule\n"
        "module m; endmodule\n";
    ASSERT_TRUE(design_.Add(tmp_, "adder.v", kAdder));
    ASSERT_TRUE(design_.Add(tmp_, "adder.vg", kAdder));
    ASSERT_TRUE(design_.Add(tmp_, "top.v",
                            "module top; adder a1(); adder a2(); "
                            "endmodule\n"));
    RunConfiguredDesign(tmp_, design_, kSelectingRules, "cfg1");
    ASSERT_FALSE(design_.diag.HasErrors());
  }

  ScratchDir tmp_;
  BoundDesign design_;
};

TEST_F(LibraryMapVpiRun, ChildrenReportTheLibrariesTheirClausesChose) {
  RunMapped(kExampleMap);
  EXPECT_EQ(StrOf(vpiLibrary, "top.a1"), "aLib");
  EXPECT_EQ(StrOf(vpiLibrary, "top.a1.f1"), "aLib");
  EXPECT_EQ(StrOf(vpiLibrary, "top.a2"), "gateLib");
  EXPECT_EQ(StrOf(vpiLibrary, "top.a2.f1"), "gateLib");
}

TEST_F(LibraryMapVpiRun, DISABLED_TopReportsTheLibraryItsDesignStatementNamed) {
  RunMapped(kExampleMap);
  EXPECT_EQ(StrOf(vpiLibrary, "top"), "rtlLib");
  EXPECT_EQ(StrOf(vpiCell, "top"), "top");
}

TEST_F(LibraryMapVpiRun, ConfigMappedIntoALibraryReportsThatLibrary) {
  RunMapped(std::string(kExampleMap) + "library cfgLib cfg.sv;\n");
  EXPECT_EQ(StrOf(vpiConfig, "top.a2"), "cfgLib.cfg1");
}

TEST_F(LibraryMapVpiRun, ConfigLeftUnmappedReportsTheDefaultLibrary) {
  RunMapped(kExampleMap);
  EXPECT_EQ(StrOf(vpiConfig, "top.a2"), "work.cfg1");
}

}  // namespace
