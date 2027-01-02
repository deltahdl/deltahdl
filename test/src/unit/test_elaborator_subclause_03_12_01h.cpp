#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

#include "common/source_loc.h"
#include "common/types.h"
#include "driver/cli_options.h"
#include "driver/protect_license_libraries.h"
#include "driver/source_units.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"

using namespace delta;

namespace {

NetType NetTypeOf(const RtlirModule& mod, std::string_view name) {
  const auto kNet = std::ranges::find(mod.nets, name, &RtlirNet::name);
  if (kNet == mod.nets.end()) {
    ADD_FAILURE() << "module " << mod.name << " has no net " << name;
    return NetType::kNone;
  }
  return kNet->net_type;
}

SourceReader ReaderOf(std::map<std::string, std::string> files) {
  return [held = std::move(files)](
             const std::string& path) -> std::optional<std::string> {
    const auto kFile = held.find(path);
    if (kFile == held.end()) return std::nullopt;
    return kFile->second;
  };
}

TEST(SourceFiles, AllOfThemMakeOneCompilationUnitWhoseDirectivesGoOn) {
  ElabFixture f;
  CliOptions opts;
  opts.source_files = {"a.sv", "b.sv"};
  ProtectLicenseLibraries licenses;
  const PreprocResult kRead = PreprocessSources(
      {opts, licenses,
       ReaderOf({{"a.sv",
                  "`default_nettype wand\n`define W 4\nmodule a; endmodule\n"},
                 {"b.sv", "module b; logic [`W-1:0] v; endmodule\n"}})},
      f.mgr, f.diag);
  EXPECT_FALSE(kRead.unreadable);
  EXPECT_EQ(kRead.default_nettype, NetType::kWand);
  EXPECT_EQ(SourceFileHoldingLine(kRead, 1), "a.sv");

  const CompilationUnit* unit = ParseSource(kRead, f.mgr, f.diag, f.arena);
  ASSERT_NE(unit, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(unit->modules.size(), 2u);
  EXPECT_EQ(unit->modules[0]->name, "a");
  EXPECT_EQ(unit->modules[1]->name, "b");
}

TEST(SourceFiles, OneThatCannotBeReadEndsTheReadingOfTheUnit) {
  ElabFixture f;
  CliOptions opts;
  opts.source_files = {"missing.sv", "a.sv"};
  ProtectLicenseLibraries licenses;
  const PreprocResult kRead = PreprocessSources(
      {opts, licenses, ReaderOf({{"a.sv", "module a; endmodule\n"}})}, f.mgr,
      f.diag);
  EXPECT_TRUE(kRead.unreadable);
  EXPECT_EQ(kRead.source, "");
}

TEST(SourceFiles, AnIncompleteDeclarationExtendsItsUnitThroughTheNextFile) {
  ElabFixture f;
  CliOptions opts;
  opts.source_files = {"a.sv", "b.sv", "c.sv"};
  ProtectLicenseLibraries licenses;
  const SeparateUnits kParsed = ParseSeparateUnits(
      {opts, licenses,
       ReaderOf({{"a.sv", "`default_nettype wand\nmodule a;\n"},
                 {"b.sv", "endmodule\n"},
                 {"c.sv", "module c; endmodule\n"}})},
      f.mgr, f.diag, f.arena);
  EXPECT_TRUE(kParsed.read);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(kParsed.units.size(), 2u);
  const CompilationUnit& first = *kParsed.units[0].cu;
  ASSERT_EQ(first.modules.size(), 1u);
  EXPECT_EQ(first.modules[0]->name, "a");
  EXPECT_EQ(first.default_nettype, NetType::kWand);
  const CompilationUnit& second = *kParsed.units[1].cu;
  ASSERT_EQ(second.modules.size(), 1u);
  EXPECT_EQ(second.modules[0]->name, "c");
  EXPECT_EQ(second.default_nettype, NetType::kWire);
}

TEST(SourceFiles, OneThatCannotBeReadEndsTheReadingOfSeparateUnits) {
  ElabFixture f;
  CliOptions opts;
  opts.source_files = {"a.sv", "missing.sv"};
  ProtectLicenseLibraries licenses;
  const SeparateUnits kParsed = ParseSeparateUnits(
      {opts, licenses, ReaderOf({{"a.sv", "module a; endmodule\n"}})}, f.mgr,
      f.diag, f.arena);
  EXPECT_FALSE(kParsed.read);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(kParsed.units.size(), 1u);
  ASSERT_EQ(kParsed.units[0].cu->modules.size(), 1u);
  EXPECT_EQ(kParsed.units[0].cu->modules[0]->name, "a");
}

TEST(CompilationUnitDirectives, TheDefaultNetTypeReachesAnImplicitNet) {
  ElabFixture f;
  PreprocResult pp;
  pp.source =
      "module first; assign w = 1'b1; endmodule\n"
      "module second; assign w = 1'b1; endmodule\n";
  pp.default_nettype = NetType::kWand;
  ModuleDirectives at_second;
  at_second.module = "second";
  at_second.default_nettype = NetType::kTriand;
  pp.module_directives.push_back(at_second);

  CompilationUnit* cu = ParseSource(pp, f.mgr, f.diag, f.arena);
  ASSERT_NE(cu, nullptr);
  ApplyPreprocMetadata(cu, pp);
  Elaborator elab(f.arena, f.diag, cu);
  const RtlirDesign* design = elab.Elaborate("");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(design->top_modules.size(), 2u);
  EXPECT_EQ(NetTypeOf(*design->top_modules[0], "w"), NetType::kWand);
  EXPECT_EQ(NetTypeOf(*design->top_modules[1], "w"), NetType::kTriand);
}

TEST(CompilationUnitDirectives, OnlyTheModulesTaggedAsCellsAreCells) {
  ElabFixture f;
  PreprocResult pp;
  pp.source =
      "module plain; endmodule\n"
      "module cell_a; endmodule\n";
  pp.cell_module_names.emplace_back("cell_a");

  CompilationUnit* cu = ParseSource(pp, f.mgr, f.diag, f.arena);
  ASSERT_NE(cu, nullptr);
  ApplyPreprocMetadata(cu, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(cu->modules.size(), 2u);
  EXPECT_FALSE(cu->modules[0]->is_cell);
  EXPECT_TRUE(cu->modules[1]->is_cell);
}

TEST(CompilationUnitDirectives, WhatEachDirectiveSetsReachesTheUnit) {
  ElabFixture f;
  PreprocResult pp;
  pp.source = "module m; endmodule\n";
  pp.unconnected_drive = NetType::kTri1;
  pp.default_decay_time = 100;
  pp.default_decay_time_real = 2.5;
  pp.default_decay_time_infinite = false;
  pp.default_decay_time_is_real = true;
  pp.default_trireg_strength = 30;
  pp.has_default_trireg_strength = true;
  pp.delay_mode_directive = DelayModeDirective::kPath;
  pp.has_global_precision = true;
  pp.global_precision = TimeUnit::kPs;
  pp.global_precision_magnitude = 10;

  CompilationUnit* cu = ParseSource(pp, f.mgr, f.diag, f.arena);
  ASSERT_NE(cu, nullptr);
  ApplyPreprocMetadata(cu, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(cu->unconnected_drive, NetType::kTri1);
  EXPECT_EQ(cu->default_decay_time, 100u);
  EXPECT_DOUBLE_EQ(cu->default_decay_time_real, 2.5);
  EXPECT_FALSE(cu->default_decay_time_infinite);
  EXPECT_TRUE(cu->default_decay_time_is_real);
  EXPECT_EQ(cu->default_trireg_strength, 30u);
  EXPECT_TRUE(cu->has_default_trireg_strength);
  EXPECT_EQ(cu->delay_mode_directive, DelayModeDirective::kPath);
  EXPECT_TRUE(cu->has_preproc_global_precision);
  EXPECT_EQ(cu->preproc_global_precision, TimeUnit::kPs);
  EXPECT_EQ(cu->preproc_global_precision_magnitude, 10);
}

TEST(CompilationUnitDirectives, AReportStandsAtTheLineOfTheOriginalSource) {
  ElabFixture f;
  const uint32_t kOriginal = f.mgr.AddFile("<original>", "\n\n\n\n\n");
  PreprocResult pp;
  pp.source =
      "module m;\n"
      "  int x\n"
      "endmodule\n";
  pp.line_origins = {{.file_id = kOriginal, .line = 2},
                     {.file_id = kOriginal, .line = 4},
                     {.file_id = kOriginal, .line = 5}};

  ParseSource(pp, f.mgr, f.diag, f.arena);
  ASSERT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "expected ';', got 'endmodule'", 3, "6.8"));
  const SourceLoc kAt = f.mgr.ResolveToOrigin(f.diag.Diagnostics().First().loc);
  EXPECT_EQ(kAt.file_id, kOriginal);
  EXPECT_EQ(kAt.line, 5u);
}

TEST(UnitPrefixPastANearerName, LeavesTheInstancesMissingItemReported) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed { logic a; logic b; } two;
two s;
module low;
  logic b;
endmodule
module t;
  low s();
  initial s.a = $unit::s.a;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'a' is not declared in module 'low'", 8, "23.6"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
