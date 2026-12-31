#include <gtest/gtest.h>

#include "elaborator/rtlir.h"
#include "fixture_config_unit.h"
#include "fixture_elaborator.h"
#include "helpers_config_params.h"
#include "helpers_held_library.h"
#include "helpers_reported_error.h"
#include "parser/library_map.h"

using namespace delta;
namespace fs = std::filesystem;

namespace {

TEST(ConfigDesignStatement, DesignCellNamingConfigIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module dummy; endmodule\n"
      "config inner;\n"
      "  design dummy;\n"
      "endconfig\n"
      "config outer;\n"
      "  design inner;\n"
      "endconfig\n",
      f, "dummy");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "config 'outer' design statement names "
                            "configuration 'inner'; design cells must not be "
                            "configs",
                            6, "33.4.1.1"));
}

TEST(ConfigDesignStatement,
     DesignCellNamingConfigAmongMultipleCellsIsRejected) {
  ElabFixture f;
  ElaborateSrc(
      "module m; endmodule\n"
      "config sub;\n"
      "  design m;\n"
      "endconfig\n"
      "config outer;\n"
      "  design m sub;\n"
      "endconfig\n",
      f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "config 'outer' design statement names "
                            "configuration 'sub'; design cells must not be "
                            "configs",
                            6, "33.4.1.1"));
}

TEST(ConfigDesignStatement, ReportStandsAtTheOffendingDesignCell) {
  ElabFixture f;
  ElaborateSrc(
      "module first; endmodule\n"
      "module second; endmodule\n"
      "config sub;\n"
      "  design first;\n"
      "endconfig\n"
      "config outer;\n"
      "  design first\n"
      "         second\n"
      "         sub;\n"
      "endconfig\n",
      f, "first");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "config 'outer' design statement names "
                            "configuration 'sub'; design cells must not be "
                            "configs",
                            9, "33.4.1.1"));
}

TEST(ConfigDesignStatement, ProgramSharingNameWithConfigIsAccepted) {
  ConfigUnit u;
  ASSERT_TRUE(
      u.Parse("module top; endmodule\n"
              "program shared; endprogram\n"
              "config shared;\n"
              "  design shared;\n"
              "endconfig\n"));
  u.PlaceConfigInLibrary("altLib");
  u.ElaborateTop("top");
  EXPECT_FALSE(u.diag.HasErrors());
}

TEST(ConfigDesignStatement, DesignCellSharingNameWithConfigIsAccepted) {
  ConfigUnit u;
  ASSERT_TRUE(
      u.Parse("module shared; endmodule\n"
              "config shared;\n"
              "  design shared;\n"
              "endconfig\n"));
  u.PlaceConfigInLibrary("altLib");
  u.ElaborateTop("shared");
  EXPECT_FALSE(u.diag.HasErrors());
}

TEST(ConfigDesignStatement, DesignCellNoLibraryHoldsIsReportedAtThatCell) {
  ConfigUnit u;
  ASSERT_TRUE(
      u.Parse("module m; endmodule\n"
              "config cfg;\n"
              "  design m\n"
              "         missing;\n"
              "endconfig\n"));
  EXPECT_EQ(u.ElaborateConfig(0), nullptr);
  EXPECT_TRUE(ReportedError(u.diag.Diagnostics(),
                            "config 'cfg' design cell 'missing' not found", 4,
                            "33.4.1.1"));
}

TEST(ConfigDesignStatement, OmittedLibrarySearchesOnlyTheConfigsLibrary) {
  ConfigUnit u;
  ASSERT_TRUE(
      u.Parse("module top; endmodule\n"
              "config c;\n"
              "  design top;\n"
              "endconfig\n"));
  u.cu->modules[0]->library = "libT";
  u.cu->configs[0]->library = "libC";
  EXPECT_EQ(u.ElaborateConfig(0), nullptr);
  EXPECT_TRUE(ReportedError(u.diag.Diagnostics(),
                            "config 'c' design cell 'top' not found in "
                            "library 'libC'",
                            3, "33.4.1.1"));
}

TEST(ConfigDesignStatement, ConfigNamingNoDesignIsReportedAtItsDeclaration) {
  HeldLibrary held;
  held.Hold(
      "module top;\n"
      "endmodule\n"
      "config cfg_empty;\n"
      "  design;\n"
      "endconfig\n",
      "rtlLib");

  HeldBind h;
  ASSERT_TRUE(h.Load(held));
  EXPECT_EQ(h.binder.BindConfig("cfg_empty"), nullptr);
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "config 'cfg_empty' names no design", 3,
                            "33.4.1.1"));
}

TEST(ConfigDesignStatement, AMissingCellOfAConfigInNoLibraryNamesNoLibrary) {
  ConfigUnit u;
  ASSERT_TRUE(
      u.Parse("module m; endmodule\n"
              "config cfg;\n"
              "  design missing;\n"
              "endconfig\n"));
  u.PlaceConfigInLibrary("");
  EXPECT_EQ(u.ElaborateConfig(0), nullptr);
  EXPECT_EQ(ErrorsOf(u.diag.Diagnostics()),
            "3: config 'cfg' design cell 'missing' not found\n");
  EXPECT_TRUE(ReportedError(u.diag.Diagnostics(),
                            "config 'cfg' design cell 'missing' not found", 3,
                            "33.4.1.1"));
}

TEST(ConfigDesignStatement, ACellNamedByTheEmptyEscapedIdentifierIsFound) {
  ElabFixture f;
  const RtlirModule* leaf = ConfigElabFirstChild(f,
                                                 "module leaf;\n"
                                                 "endmodule\n"
                                                 "module \\ ;\n"
                                                 "  leaf \\ ();\n"
                                                 "endmodule\n"
                                                 "config c;\n"
                                                 "  design \\ ;\n"
                                                 "endconfig\n");
  ASSERT_NE(leaf, nullptr);
  EXPECT_EQ(leaf->name, "leaf");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
