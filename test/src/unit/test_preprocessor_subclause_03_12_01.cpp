#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "common/types.h"
#include "fixture_parser.h"
#include "fixture_preprocessor.h"
#include "helpers_next_module_directives.h"
#include "helpers_reported_error.h"
#include "parser/ast_module.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

namespace {

TEST(CompilationUnitPreprocessing, IncludeBecomesPartOfCU) {
  auto r = ParseWithPreprocessor(
      "`define MY_CONST 42\n"
      "module m;\n"
      "  localparam C = `MY_CONST;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);

  ASSERT_EQ(r.cu->modules.size(), 1u);
}

TEST(CompilationUnitPreprocessing, GloballyVisibleDesignElements) {
  auto r = ParseWithPreprocessor(
      "package pkg; endpackage\n"
      "interface intf; endinterface\n"
      "program prog; endprogram\n"
      "module mod; endmodule\n"
      "primitive udp_and(output o, input a, b);\n"
      "  table\n"
      "    0 0 : 0;\n"
      "    0 1 : 0;\n"
      "    1 0 : 0;\n"
      "    1 1 : 1;\n"
      "  endtable\n"
      "endprimitive\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_EQ(r.cu->packages.size(), 1u);
  EXPECT_EQ(r.cu->interfaces.size(), 1u);
  EXPECT_EQ(r.cu->programs.size(), 1u);
  EXPECT_EQ(r.cu->modules.size(), 1u);
  EXPECT_EQ(r.cu->udps.size(), 1u);
}

TEST(CompilationUnitPreprocessing, CuScopeClassDecl) {
  auto r = ParseWithPreprocessor(
      "class my_class;\n"
      "  int x;\n"
      "endclass\n"
      "module m; endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->classes.size(), 1u);
  EXPECT_EQ(r.cu->classes[0]->name, "my_class");
}

static const ModuleItem* FindItemByKindAndName(
    const std::vector<ModuleItem*>& items, ModuleItemKind kind,
    const std::string& name) {
  for (const auto* item : items)
    if (item->kind == kind && item->name == name) return item;
  return nullptr;
}

TEST(CompilationUnitPreprocessing, NameResolutionOrder) {
  auto r = ParseWithPreprocessor(
      "function int helper(int x); return x; endfunction\n"
      "module m;\n"
      "  function int helper(int x); return x * 2; endfunction\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);

  ASSERT_EQ(r.cu->cu_items.size(), 1u);
  EXPECT_EQ(r.cu->cu_items[0]->name, "helper");

  ASSERT_EQ(r.cu->modules.size(), 1u);
  EXPECT_NE(FindItemByKindAndName(r.cu->modules[0]->items,
                                  ModuleItemKind::kFunctionDecl, "helper"),
            nullptr);
}

TEST(CompilationUnitPreprocessing, CuScopeCannotBeImported) {
  auto r = ParseWithPreprocessor(
      "package pkg;\n"
      "  typedef int myint;\n"
      "endpackage\n"
      "module m;\n"
      "  import pkg::*;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);

  EXPECT_TRUE(r.cu->cu_items.empty());
  ASSERT_EQ(r.cu->packages.size(), 1u);
}

TEST(CompilationUnitPreprocessing, HierRefFromCUScope) {
  auto r = ParseWithPreprocessor(
      "module top;\n"
      "  module_a u1();\n"
      "endmodule\n"
      "module module_a;\n"
      "  logic sig;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->modules.size(), 2u);
}

TEST(CompilationUnitPreprocessing, TypeSharingViaCUScope) {
  auto r = ParseWithPreprocessor(
      "class shared_type;\n"
      "  int value;\n"
      "endclass\n"
      "module m1;\n"
      "  shared_type obj;\n"
      "endmodule\n"
      "module m2;\n"
      "  shared_type obj;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->classes.size(), 1u);
  ASSERT_EQ(r.cu->modules.size(), 2u);
}

TEST(CompilationUnitPreprocessing, CheckerAtCUScope) {
  auto r = ParseWithPreprocessor(
      "checker my_chk;\n"
      "endchecker\n"
      "module m; endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->checkers.size(), 1u);
}

TEST(CompilationUnitPreprocessing, CuScopeTypedefStored) {
  auto r = ParseWithPreprocessor(
      "typedef logic [7:0] byte_t;\n"
      "module m; endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->cu_items.size(), 1u);
  EXPECT_EQ(r.cu->cu_items[0]->kind, ModuleItemKind::kTypedef);
  EXPECT_EQ(r.cu->cu_items[0]->name, "byte_t");
}

TEST(CompilationUnitPreprocessing, CuScopeLocalparamStored) {
  auto r = ParseWithPreprocessor(
      "localparam int WIDTH = 8;\n"
      "module m; endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->cu_items.size(), 1u);
  EXPECT_EQ(r.cu->cu_items[0]->kind, ModuleItemKind::kParamDecl);
  EXPECT_EQ(r.cu->cu_items[0]->name, "WIDTH");
}

TEST(CompilationUnitPreprocessing, CuScopeImportStored) {
  auto r = ParseWithPreprocessor(
      "package pkg;\n"
      "  typedef int myint;\n"
      "endpackage\n"
      "import pkg::*;\n"
      "module m; endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->cu_items.size(), 1u);
  EXPECT_EQ(r.cu->cu_items[0]->kind, ModuleItemKind::kImportDecl);
}

TEST(CompilationUnitPreprocessing, CuScopeVarDeclStored) {
  auto r = ParseWithPreprocessor(
      "int global_counter;\n"
      "module m; endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->cu_items.size(), 1u);
  EXPECT_EQ(r.cu->cu_items[0]->kind, ModuleItemKind::kVarDecl);
  EXPECT_EQ(r.cu->cu_items[0]->name, "global_counter");
}

TEST(CompilationUnitPreprocessing, DollarUnitScopeResolution) {
  auto r = ParseWithPreprocessor(
      "bit b;\n"
      "task t;\n"
      "  int b;\n"
      "  b = 5 + $unit::b;\n"
      "endtask\n"
      "module m; endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
}

TEST(CompilationUnitPreprocessing, ForwardRefOnlyDefinedNames) {
  auto r = ParseWithPreprocessor(
      "module m;\n"
      "  initial begin end\n"
      "endmodule\n"
      "int later_var;\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->cu_items.size(), 1u);
  EXPECT_EQ(r.cu->cu_items[0]->name, "later_var");
}

TEST(CompilationUnitPreprocessing, EmptySourceText) {
  auto r = ParseWithPreprocessor("");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(r.cu->modules.empty());
}

TEST(CompilationUnitPreprocessing, UnitScopeDeclarations) {
  auto r = ParseWithPreprocessor(
      "function automatic int helper(int x);\n"
      "  return x + 1;\n"
      "endfunction\n"
      "task automatic global_task(input int v);\n"
      "endtask\n"
      "module m;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_GE(r.cu->cu_items.size(), 2u);
  EXPECT_EQ(r.cu->cu_items[0]->kind, ModuleItemKind::kFunctionDecl);
  EXPECT_EQ(r.cu->cu_items[0]->name, "helper");
  EXPECT_EQ(r.cu->cu_items[1]->kind, ModuleItemKind::kTaskDecl);
  EXPECT_EQ(r.cu->cu_items[1]->name, "global_task");
  ASSERT_EQ(r.cu->modules.size(), 1u);
}

TEST(CompilationUnitPreprocessing, MultipleModules) {
  auto r = ParseWithPreprocessor(
      "module a; endmodule\n"
      "module b; endmodule\n"
      "module c; endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  ASSERT_EQ(r.cu->modules.size(), 3);
  EXPECT_EQ(r.cu->modules[0]->name, "a");
  EXPECT_EQ(r.cu->modules[1]->name, "b");
  EXPECT_EQ(r.cu->modules[2]->name, "c");
}

TEST(CompilationUnitPreprocessing, CuScopeItemWithMacroExpansion) {
  auto r = ParseWithPreprocessor(
      "`define DEFAULT_WIDTH 16\n"
      "localparam int WIDTH = `DEFAULT_WIDTH;\n"
      "module m; endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->cu_items.size(), 1u);
  EXPECT_EQ(r.cu->cu_items[0]->kind, ModuleItemKind::kParamDecl);
  EXPECT_EQ(r.cu->cu_items[0]->name, "WIDTH");
}

TEST(CompilationUnitPreprocessing, DirectiveDefinedBetweenModules) {
  auto r = ParseWithPreprocessor(
      "module m1; endmodule\n"
      "`define DEPTH 4\n"
      "module m2;\n"
      "  localparam D = `DEPTH;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  ASSERT_EQ(r.cu->modules.size(), 2u);
}

TEST(CompilationUnitPreprocessing,
     MacroDefinitionDoesNotCrossCompilationUnits) {
  SourceManager mgr_a;
  DiagEngine diag_a(mgr_a);
  auto fid_a =
      mgr_a.AddFile("<unit_a>", "`define WIDTH 8\nmodule a; endmodule\n");
  Preprocessor preproc_a(mgr_a, diag_a, {});
  (void)preproc_a.Preprocess(fid_a);

  SourceManager mgr_b;
  DiagEngine diag_b(mgr_b);
  auto fid_b = mgr_b.AddFile("<unit_b>",
                             "module b;\n"
                             "  localparam int W = `WIDTH;\n"
                             "endmodule\n");
  Preprocessor preproc_b(mgr_b, diag_b, {});
  auto pp_b = preproc_b.Preprocess(fid_b);
  EXPECT_TRUE(ReportedError(diag_b.Diagnostics(), "undefined macro 'WIDTH'", 2,
                            "22.5.1"));
  EXPECT_EQ(pp_b.find('8'), std::string::npos);
}

static std::string PreprocessFile(const std::string& src, PreprocFixture& f,
                                  Preprocessor& pp) {
  auto fid = f.mgr.AddFile("<file>", src);
  return pp.Preprocess(fid);
}

TEST(CompilationUnitPreprocessing, NewUnitUndefinesTheEarlierUnitsMacros) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessFile("`define WIDTH 8\nmodule a; endmodule\n", f, pp);
  pp.BeginCompilationUnit();
  auto out = PreprocessFile(
      "module b;\n"
      "  localparam int W = `WIDTH;\n"
      "endmodule\n",
      f, pp);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undefined macro 'WIDTH'", 2,
                            "22.5.1"));
  EXPECT_EQ(out.find('8'), std::string::npos);
}

TEST(CompilationUnitPreprocessing, CommandLineDefineReachesEveryUnit) {
  PreprocFixture f;
  PreprocConfig config;
  config.defines.emplace_back("DEPTH", "4");
  Preprocessor pp(f.mgr, f.diag, config);
  PreprocessFile("`undef DEPTH\nmodule a; endmodule\n", f, pp);
  pp.BeginCompilationUnit();
  auto out = PreprocessFile("localparam int D = `DEPTH;\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find('4'), std::string::npos);
}

TEST(CompilationUnitPreprocessing, NewUnitResetsDirectivesButKeepsPrecision) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessFile(
      "`timescale 1ns/1ps\n"
      "`default_nettype none\n"
      "`celldefine\n"
      "module a; endmodule\n",
      f, pp);
  pp.BeginCompilationUnit();
  EXPECT_FALSE(NextModuleDirectives(pp, f.mgr).has_timescale);
  EXPECT_EQ(pp.DefaultNetType(), NetType::kWire);
  EXPECT_FALSE(NextModuleIsACell(pp, f.mgr));
  EXPECT_TRUE(pp.HasGlobalPrecision());
  EXPECT_EQ(pp.GlobalPrecision(), TimeUnit::kPs);
}

TEST(CompilationUnitPreprocessing, TimescaleReachesTheUnitsLaterFile) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessFile("`timescale 1ns/1ps\nmodule a; endmodule\n", f, pp);
  PreprocessFile("module m;\n  initial #1;\nendmodule\n", f, pp);
  pp.BeginCompilationUnit();
  PreprocessFile("module z; endmodule\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  const auto& list = pp.ModuleDirectivesList();
  ASSERT_EQ(list.size(), 3u);
  EXPECT_EQ(list[1].module, "m");
  EXPECT_TRUE(list[1].has_timescale);
  EXPECT_EQ(list[1].timescale.unit, TimeUnit::kNs);
  EXPECT_EQ(list[1].timescale.precision, TimeUnit::kPs);
  EXPECT_EQ(list[2].module, "z");
  EXPECT_FALSE(list[2].has_timescale);
}

static std::vector<ModuleDirectives> RecordsAcrossUnits(
    const std::string& directive, PreprocFixture& f) {
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessFile(directive + "\nmodule a; endmodule\n", f, pp);
  pp.BeginCompilationUnit();
  PreprocessFile("module b; endmodule\n", f, pp);
  return pp.ModuleDirectivesList();
}

TEST(CompilationUnitPreprocessing, UnconnectedDriveStaysInItsUnit) {
  PreprocFixture f;
  auto list = RecordsAcrossUnits("`unconnected_drive pull1", f);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(list.size(), 2u);
  EXPECT_EQ(list[0].unconnected_drive, NetType::kTri1);
  EXPECT_EQ(list[1].unconnected_drive, NetType::kWire);
}

TEST(CompilationUnitPreprocessing, DefaultDecayTimeStaysInItsUnit) {
  PreprocFixture f;
  auto list = RecordsAcrossUnits("`default_decay_time 100", f);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(list.size(), 2u);
  EXPECT_FALSE(list[0].decay_infinite);
  EXPECT_EQ(list[0].decay_ticks, 100u);
  EXPECT_TRUE(list[1].decay_infinite);
  EXPECT_EQ(list[1].decay_ticks, 0u);
}

TEST(CompilationUnitPreprocessing, DefaultTriregStrengthStaysInItsUnit) {
  PreprocFixture f;
  auto list = RecordsAcrossUnits("`default_trireg_strength 30", f);
  EXPECT_FALSE(f.diag.HasErrors());
  ASSERT_EQ(list.size(), 2u);
  EXPECT_TRUE(list[0].has_strength);
  EXPECT_EQ(list[0].strength, 30u);
  EXPECT_FALSE(list[1].has_strength);
}

TEST(CompilationUnitPreprocessing, DelayModeStaysInItsUnit) {
  struct Mode {
    const char* directive;
    DelayModeDirective mode;
  };
  const Mode kModes[] = {
      {"`delay_mode_distributed", DelayModeDirective::kDistributed},
      {"`delay_mode_path", DelayModeDirective::kPath},
      {"`delay_mode_unit", DelayModeDirective::kUnit},
      {"`delay_mode_zero", DelayModeDirective::kZero},
  };
  for (const auto& written : kModes) {
    PreprocFixture f;
    auto list = RecordsAcrossUnits(written.directive, f);
    EXPECT_FALSE(f.diag.HasErrors()) << written.directive;
    ASSERT_EQ(list.size(), 2u) << written.directive;
    EXPECT_EQ(list[0].delay_mode, written.mode) << written.directive;
    EXPECT_EQ(list[1].delay_mode, DelayModeDirective::kNone)
        << written.directive;
  }
}

TEST(CompilationUnitPreprocessing, NewUnitRestoresPragmaKeywordDefaults) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessFile("`pragma protect author=\"ada\"\n", f, pp);
  ASSERT_FALSE(pp.ProtectKeywords().ValueOf("author").defaulted);
  pp.BeginCompilationUnit();
  EXPECT_TRUE(pp.ProtectKeywords().ValueOf("author").defaulted);
}

TEST(CompilationUnitPreprocessing, KeywordRegionOpenAtUnitEndIsReported) {
  PreprocFixture f;
  Preprocessor pp(f.mgr, f.diag, {});
  PreprocessFile("`begin_keywords \"1364-2001\"\nmodule a; endmodule\n", f, pp);
  EXPECT_FALSE(f.diag.HasErrors());
  pp.BeginCompilationUnit();
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`begin_keywords without matching `end_keywords", 1,
                            "22.14"));
}

}  // namespace
