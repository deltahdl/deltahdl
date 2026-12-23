#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "elaborator/command_line_bind.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_config_unit.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kModules =
    "module child; endmodule\n"
    "module top; child c(); endmodule\n"
    "module other; child o(); endmodule\n";
constexpr const char* kTopConfig = "config cfg_top; design top; endconfig\n";
constexpr const char* kOtherConfig =
    "config cfg_other; design other; endconfig\n";

struct CommandLineUnit : ConfigUnit {
  std::vector<std::string_view> Roots(const std::string& src,
                                      std::string_view top,
                                      std::string_view config) {
    if (!Parse(src)) {
      ADD_FAILURE() << "the source did not parse:\n" << src;
      return {};
    }
    PlaceModulesInLibraries({"work", "work", "work"});
    Elaborator elab(arena, diag, cu);
    const RtlirDesign* design =
        ElaborateCommandLine(elab, *cu, top, config, diag);
    std::vector<std::string_view> names;
    if (design == nullptr) return names;
    names.reserve(design->top_modules.size());
    for (const RtlirModule* mod : design->top_modules) {
      names.push_back(mod->name);
    }
    return names;
  }
};

using Names = std::vector<std::string_view>;

TEST(CommandLineConfiguration, TheConfigurationNamedRootsItsOwnDesign) {
  const std::string kSource = std::string(kModules) + kTopConfig + kOtherConfig;
  CommandLineUnit first;
  EXPECT_EQ(first.Roots(kSource, "", "cfg_top"), Names{"top"});
  EXPECT_FALSE(first.diag.HasErrors());
  CommandLineUnit second;
  EXPECT_EQ(second.Roots(kSource, "", "cfg_other"), Names{"other"});
  EXPECT_FALSE(second.diag.HasErrors());
}

TEST(CommandLineConfiguration, ANameNoConfigurationHasIsReported) {
  CommandLineUnit u;
  EXPECT_TRUE(u.Roots(std::string(kModules) + kTopConfig + kOtherConfig, "",
                      "cfg_absent")
                  .empty());
  EXPECT_TRUE(ReportedError(u.diag.Diagnostics(),
                            "no configuration named 'cfg_absent' is in force; "
                            "the command line put 2 in force",
                            0, "33.5.4"));
}

TEST(CommandLineConfiguration, TwoConfigurationsWithNeitherNamedAreReported) {
  CommandLineUnit u;
  EXPECT_TRUE(
      u.Roots(std::string(kModules) + kTopConfig + kOtherConfig, "top", "")
          .empty());
  EXPECT_TRUE(ReportedError(u.diag.Diagnostics(),
                            "command line puts 2 configurations in force; "
                            "'cfg_top' and 'cfg_other' each name a design of "
                            "their own",
                            0, "33.5.4"));
}

TEST(CommandLineConfiguration, TheOnlyConfigurationOutranksTheTopNamed) {
  CommandLineUnit u;
  EXPECT_EQ(u.Roots(std::string(kModules) + kTopConfig, "other", ""),
            Names{"top"});
  EXPECT_FALSE(u.diag.HasErrors());
}

TEST(CommandLineConfiguration, WithNoConfigurationTheTopNamedRootsTheDesign) {
  CommandLineUnit u;
  EXPECT_EQ(u.Roots(kModules, "other", ""), Names{"other"});
  EXPECT_FALSE(u.diag.HasErrors());
}

}  // namespace
