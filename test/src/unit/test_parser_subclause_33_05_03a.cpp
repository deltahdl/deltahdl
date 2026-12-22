#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <istream>
#include <stdexcept>
#include <streambuf>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/types.h"
#include "helpers_held_library.h"
#include "helpers_reported_error.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/precompiled_library.h"
#include "preprocessor/protect_license.h"

using namespace delta;

namespace {

constexpr std::string_view kLeaf = "module leaf;\nendmodule\n";
constexpr size_t kFormatMarkLength = 8;

TEST(SeparateCompilationTool, AllCellKindsRoundTrip) {
  HeldLibrary held;
  held.Hold(
      "module m;\n"
      "endmodule\n"
      "interface i;\n"
      "endinterface\n"
      "program p;\n"
      "endprogram\n"
      "checker chk;\n"
      "  logic flag = 0;\n"
      "endchecker\n"
      "primitive u(output o, input a);\n"
      "  table\n"
      "    0 : 0;\n"
      "    1 : 1;\n"
      "  endtable\n"
      "endprimitive\n"
      "package pk;\n"
      "endpackage\n"
      "config cfg;\n"
      "  design m;\n"
      "endconfig\n",
      "rtlLib");

  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_FALSE(cells.diag.HasErrors());
  const CompilationUnit& target = cells.target;
  ASSERT_EQ(target.modules.size(), 1u);
  ASSERT_EQ(target.interfaces.size(), 1u);
  ASSERT_EQ(target.programs.size(), 1u);
  ASSERT_EQ(target.checkers.size(), 1u);
  ASSERT_EQ(target.udps.size(), 1u);
  ASSERT_EQ(target.packages.size(), 1u);
  ASSERT_EQ(target.configs.size(), 1u);
  EXPECT_EQ(target.modules[0]->library, "rtlLib");
  EXPECT_EQ(target.interfaces[0]->library, "rtlLib");
  EXPECT_EQ(target.programs[0]->library, "rtlLib");
  EXPECT_EQ(target.checkers[0]->library, "rtlLib");
  EXPECT_EQ(target.udps[0]->library, "rtlLib");
  EXPECT_EQ(target.packages[0]->library, "rtlLib");
  EXPECT_EQ(target.configs[0]->library, "rtlLib");
}

TEST(SeparateCompilationTool, LoadRejectsAlienFile) {
  HeldCells cells;
  EXPECT_FALSE(cells.Load(std::string("not a precompiled library")));
}

TEST(SeparateCompilationTool, MultipleLibrariesPreserveTagsIndependently) {
  HeldLibrary held;
  held.Hold("module a;\nendmodule\n", "libA");
  held.Hold("module b;\nendmodule\n", "libB");

  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_FALSE(cells.diag.HasErrors());
  const CompilationUnit& target = cells.target;
  ASSERT_EQ(target.modules.size(), 2u);
  EXPECT_EQ(target.modules[0]->name, "a");
  EXPECT_EQ(target.modules[0]->library, "libA");
  EXPECT_EQ(target.modules[1]->name, "b");
  EXPECT_EQ(target.modules[1]->library, "libB");
}

TEST(SeparateCompilationTool, LoadFailsOnTruncatedChunk) {
  HeldCells cells;
  EXPECT_FALSE(cells.Load(std::string("DPLIB006\x10\0\0\0", 12)));
}

PrecompiledDirectives EveryDirectiveList() {
  ModuleDirectives leaf;
  leaf.module = "leaf";
  ProtectLicense license;
  license.library = "liblic.so";
  license.entry = "checkout";
  license.feature = "simulate";
  license.exit = "checkin";
  license.has_exit = true;
  license.match = 42;
  license.has_match = true;
  PrecompiledViewport viewport;
  viewport.object = "leaf";
  viewport.access = "r";
  viewport.line = 1;
  viewport.first_line = 1;
  viewport.last_line = 2;
  PrecompiledDirectives directives;
  directives.modules.push_back(leaf);
  directives.cell_modules.emplace_back("leaf");
  directives.runtime_licenses.push_back(license);
  directives.protected_lines.push_back(1);
  directives.viewports.push_back(viewport);
  return directives;
}

TEST(SeparateCompilationTool, ARecordCutAnywhereFailsToLoad) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib", EveryDirectiveList());
  const std::string kWhole = held.Bytes();
  for (size_t length = 0; length < kWhole.size(); ++length) {
    HeldCells cells;
    EXPECT_EQ(cells.Load(kWhole.substr(0, length)), length == kFormatMarkLength)
        << length;
    EXPECT_TRUE(cells.target.modules.empty()) << length;
    EXPECT_TRUE(cells.licenses.empty()) << length;
  }

  HeldCells cells;
  ASSERT_TRUE(cells.Load(kWhole));
  EXPECT_EQ(cells.target.modules.size(), 1u);
  EXPECT_EQ(cells.licenses.size(), 1u);
}

class BufferFailingAtItsEnd : public std::streambuf {
 public:
  explicit BufferFailingAtItsEnd(std::string held) : held_(std::move(held)) {
    setg(held_.data(), held_.data(), held_.data() + held_.size());
  }

 protected:
  int_type underflow() override {
    throw std::runtime_error("the device cannot be read");
  }

 private:
  std::string held_;
};

TEST(SeparateCompilationTool, AReadThatFailsPastARecordFailsTheLoad) {
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib");
  BufferFailingAtItsEnd buffer(held.Bytes());
  std::istream is(&buffer);
  HeldCells cells;
  EXPECT_FALSE(cells.LoadFrom(is));
}

TEST(SeparateCompilationTool, ARecordThatDoesNotParseFailsTheLoad) {
  HeldLibrary held;
  held.Hold("module broken;\nendmodule\n%\n", "rtlLib");
  HeldCells cells;
  EXPECT_FALSE(cells.Load(held));
  EXPECT_TRUE(ReportedError(cells.diag.Diagnostics(),
                            "expected top-level declaration", 3, "3.12.1"));
  EXPECT_TRUE(cells.target.modules.empty());
}

TEST(SeparateCompilationTool, LoadAppliesTheRecordedDirectiveState) {
  ModuleDirectives leaf;
  leaf.module = "leaf";
  leaf.has_timescale = true;
  leaf.timescale.unit = TimeUnit::kUs;
  leaf.timescale.magnitude = 10;
  leaf.timescale.precision = TimeUnit::kNs;
  leaf.timescale.prec_magnitude = 100;
  leaf.default_nettype = NetType::kTri;
  PrecompiledDirectives directives;
  directives.modules.push_back(leaf);
  directives.cell_modules.emplace_back("leaf");
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib", directives);

  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.target.modules.size(), 1u);
  const ModuleDecl* mod = cells.target.modules[0];
  EXPECT_TRUE(mod->has_directive_timescale);
  EXPECT_EQ(mod->directive_timescale.unit, TimeUnit::kUs);
  EXPECT_EQ(mod->directive_timescale.magnitude, 10);
  EXPECT_EQ(mod->directive_timescale.precision, TimeUnit::kNs);
  EXPECT_EQ(mod->directive_timescale.prec_magnitude, 100);
  EXPECT_EQ(mod->default_nettype, NetType::kTri);
  EXPECT_TRUE(mod->is_cell);
}

TEST(SeparateCompilationTool, LoadKeepsARealDefaultDecayTimeExact) {
  ModuleDirectives leaf;
  leaf.module = "leaf";
  leaf.decay_ticks = 3;
  leaf.decay_infinite = false;
  leaf.decay_is_real = true;
  leaf.decay_real = 2.5;
  PrecompiledDirectives directives;
  directives.modules.push_back(leaf);
  HeldLibrary held;
  held.Hold(kLeaf, "rtlLib", directives);

  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.target.modules.size(), 1u);
  const ModuleDecl* mod = cells.target.modules[0];
  EXPECT_EQ(mod->default_decay_time, 3u);
  EXPECT_FALSE(mod->default_decay_time_infinite);
  EXPECT_TRUE(mod->default_decay_time_is_real);
  EXPECT_EQ(mod->default_decay_time_real, 2.5);
}

TEST(SeparateCompilationTool, EachModuleKeepsTheDirectivesInForceAtIt) {
  ModuleDirectives first;
  first.module = "first";
  first.decay_ticks = 0x100000002ULL;
  first.decay_infinite = false;
  first.strength = 200;
  first.has_strength = true;
  first.delay_mode = DelayModeDirective::kPath;
  first.unconnected_drive = NetType::kTri1;
  ModuleDirectives second;
  second.module = "second";
  PrecompiledDirectives directives;
  directives.modules = {first, second};
  HeldLibrary held;
  held.Hold("module first;\nendmodule\nmodule second;\nendmodule\n", "rtlLib",
            directives);

  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.target.modules.size(), 2u);
  const ModuleDecl* set = cells.target.modules[0];
  EXPECT_EQ(set->default_decay_time, 0x100000002ULL);
  EXPECT_FALSE(set->default_decay_time_infinite);
  EXPECT_FALSE(set->default_decay_time_is_real);
  EXPECT_EQ(set->default_trireg_strength, 200u);
  EXPECT_TRUE(set->has_default_trireg_strength);
  EXPECT_EQ(set->delay_mode, DelayModeDirective::kPath);
  EXPECT_EQ(set->unconnected_drive, NetType::kTri1);
  EXPECT_FALSE(set->is_cell);
  const ModuleDecl* unset = cells.target.modules[1];
  EXPECT_TRUE(unset->default_decay_time_infinite);
  EXPECT_FALSE(unset->has_default_trireg_strength);
  EXPECT_EQ(unset->delay_mode, DelayModeDirective::kNone);
  EXPECT_EQ(unset->unconnected_drive, NetType::kWire);
  EXPECT_FALSE(unset->has_directive_timescale);
}

TEST(SeparateCompilationTool, APackagesTimescaleIsNotItsNamesakeModules) {
  ModuleDirectives package;
  package.module = "same";
  package.is_package = true;
  package.has_timescale = true;
  package.timescale.unit = TimeUnit::kPs;
  package.timescale.precision = TimeUnit::kFs;
  PrecompiledDirectives directives;
  directives.modules.push_back(package);
  HeldLibrary held;
  held.Hold("package same;\nendpackage\nmodule same;\nendmodule\n", "rtlLib",
            directives);

  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.target.packages.size(), 1u);
  ASSERT_EQ(cells.target.modules.size(), 1u);
  EXPECT_TRUE(cells.target.packages[0]->has_directive_timescale);
  EXPECT_EQ(cells.target.packages[0]->directive_timescale.unit, TimeUnit::kPs);
  EXPECT_FALSE(cells.target.modules[0]->has_directive_timescale);
}

PrecompiledDirectives Protecting(std::vector<uint32_t> lines) {
  PrecompiledDirectives directives;
  directives.protected_lines = std::move(lines);
  return directives;
}

TEST(SeparateCompilationTool, OnlyTheRecordedLinesComeBackProtected) {
  HeldLibrary held;
  held.Hold("module open;\nendmodule\nmodule sealed;\nendmodule\n", "rtlLib",
            Protecting({3, 4, 5}));
  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.target.modules.size(), 2u);
  EXPECT_FALSE(cells.mgr.IsProtected(cells.target.modules[0]->range.start));
  EXPECT_TRUE(cells.mgr.IsProtected(cells.target.modules[1]->range.start));
}

TEST(SeparateCompilationTool, AProtectedLineTheRecordLacksFailsTheLoad) {
  for (uint32_t line : {0U, 4U}) {
    HeldLibrary held;
    held.Hold(kLeaf, "rtlLib", Protecting({1, line}));
    HeldCells cells;
    EXPECT_FALSE(cells.Load(held)) << line;
    EXPECT_TRUE(cells.target.modules.empty()) << line;
  }
}

}  // namespace
