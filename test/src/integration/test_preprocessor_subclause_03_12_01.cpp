#include <gtest/gtest.h>
#include <unistd.h>

#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "driver/protect_license_libraries.h"
#include "driver/source_units.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"
#include "helpers_separate_units.h"
#include "lexer/lexer.h"
#include "parser/ast_module.h"
#include "parser/parser.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_keywords.h"

using namespace delta;

namespace {

namespace fs = std::filesystem;

TEST(CompilationUnitPreprocessing, IncludeDirectiveContentBecomesPartOfCu) {
  fs::path dir = fs::temp_directory_path() /
                 ("delta_test_cu_include_" + std::to_string(getpid()));
  fs::create_directories(dir);
  std::ofstream(dir / "shared.svh")
      << "function int helper(int x); return x; endfunction\n";

  SourceManager mgr;
  Arena arena;
  DiagEngine diag(mgr);
  auto fid = mgr.AddFile((dir / "top.sv").string(),
                         "`include \"shared.svh\"\nmodule m; endmodule\n");
  Preprocessor preproc(mgr, diag, {});
  auto pp = preproc.Preprocess(fid);
  auto pp_fid = mgr.AddFile("<preprocessed>", pp);
  Lexer lexer(mgr.FileContent(pp_fid), pp_fid, diag,
              TextOrigin::kPreprocessorOutput);
  Parser parser(lexer, arena, diag);
  auto* cu = parser.Parse();

  ASSERT_NE(cu, nullptr);
  EXPECT_FALSE(diag.HasErrors());
  ASSERT_EQ(cu->modules.size(), 1u);
  EXPECT_EQ(cu->modules[0]->name, "m");
  ASSERT_EQ(cu->cu_items.size(), 1u);
  EXPECT_EQ(cu->cu_items[0]->kind, ModuleItemKind::kFunctionDecl);
  EXPECT_EQ(cu->cu_items[0]->name, "helper");

  fs::remove_all(dir);
}

static fs::path WriteHeader(const std::string& text) {
  fs::path dir = fs::temp_directory_path() /
                 ("delta_test_cu_header_" + std::to_string(getpid()));
  fs::create_directories(dir);
  std::ofstream(dir / "h.svh") << text;
  return dir;
}

static std::vector<std::string> PreprocessUnits(
    const fs::path& dir, const std::vector<std::string>& srcs, ElabFixture& f) {
  Preprocessor pp(f.mgr, f.diag, {});
  std::vector<std::string> texts;
  for (const auto& src : srcs) {
    if (!texts.empty()) pp.BeginCompilationUnit();
    auto path = dir / ("unit" + std::to_string(texts.size()) + ".sv");
    texts.push_back(pp.Preprocess(f.mgr.AddFile(path.string(), src)));
  }
  return texts;
}

static RtlirDesign* ElaborateTexts(const std::vector<std::string>& texts,
                                   ElabFixture& f) {
  Elaborator elab(f.arena, f.diag,
                  ParseUnitsApart(texts, f.mgr, f.arena, f.diag));
  auto* design = elab.Elaborate("top");
  f.has_errors = f.diag.HasErrors();
  return design;
}

TEST(CompilationUnitPreprocessing, HeaderOfOneUnitStaysOutOfAnother) {
  fs::path dir = WriteHeader("typedef logic [3:0] t;\n");
  ElabFixture f;
  ElaborateTexts(PreprocessUnits(dir,
                                 {"`include \"h.svh\"\n"
                                  "module a; endmodule\n",
                                  "module top;\n"
                                  "  t v;\n"
                                  "endmodule\n"},
                                 f),
                 f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "declaration of type 't' does not precede", 2,
                            "6.18"));
  fs::remove_all(dir);
}

TEST(CompilationUnitPreprocessing, HeaderDeclaresInTheIncludingUnit) {
  fs::path dir = WriteHeader("typedef logic [3:0] t;\n");
  ElabFixture f;
  auto* design = ElaborateTexts(PreprocessUnits(dir,
                                                {"`include \"h.svh\"\n"
                                                 "module top;\n"
                                                 "  t v;\n"
                                                 "endmodule\n",
                                                 "module b; endmodule\n"},
                                                f),
                                f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto* v = FindVar(design, "top", "v");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->width, 4u);
  fs::remove_all(dir);
}

TEST(CompilationUnitPreprocessing, HeaderOfTwoUnitsDeclaresInEachOnce) {
  fs::path dir = WriteHeader("int g;\n");
  ElabFixture f;
  auto* design = ElaborateTexts(PreprocessUnits(dir,
                                                {"`include \"h.svh\"\n"
                                                 "module top;\n"
                                                 "  int x;\n"
                                                 "  initial x = g;\n"
                                                 "  child c();\n"
                                                 "endmodule\n",
                                                 "`include \"h.svh\"\n"
                                                 "module child;\n"
                                                 "  int y;\n"
                                                 "  initial y = g;\n"
                                                 "endmodule\n"},
                                                f),
                                f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  fs::remove_all(dir);
}

TEST(CompilationUnitPreprocessing, HeaderIncludedTwiceByOneUnitRedeclares) {
  fs::path dir = WriteHeader("int g;\n");
  ElabFixture f;
  auto texts = PreprocessUnits(dir,
                               {"`include \"h.svh\"\n"
                                "`include \"h.svh\"\n"
                                "module top; endmodule\n"},
                               f);
  ASSERT_EQ(texts.size(), 1u);
  std::string_view text = texts[0];
  auto second = text.rfind("int g;");
  ASSERT_NE(second, std::string_view::npos);
  std::string_view before = text.substr(0, second);
  auto line =
      static_cast<uint32_t>(1 + std::count(before.begin(), before.end(), '\n'));
  ElaborateTexts(texts, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "redeclaration of 'g' in compilation-unit scope",
                            line, "3.13"));
  fs::remove_all(dir);
}

static std::vector<std::string> ModuleNamesOfEachUnit(
    const std::vector<std::string>& srcs) {
  fs::path dir = fs::temp_directory_path() /
                 ("delta_test_cu_names_" + std::to_string(getpid()));
  fs::create_directories(dir);
  CliOptions opts;
  for (const auto& src : srcs) {
    auto path =
        dir / ("unit" + std::to_string(opts.source_files.size()) + ".sv");
    std::ofstream(path) << src;
    opts.source_files.push_back(path.string());
  }
  SourceManager mgr;
  DiagEngine diag(mgr);
  ProtectLicenseLibraries licenses;
  Arena arena;
  auto parsed = ParseSeparateUnits(opts, mgr, diag, licenses, arena);
  std::vector<std::string> names;
  for (const auto& unit : parsed.units) {
    for (const auto* mod : unit.cu->modules) names.emplace_back(mod->name);
  }
  fs::remove_all(dir);
  return names;
}

TEST(CompilationUnitPreprocessing, ShortUnitsKeepTheirModuleNames) {
  EXPECT_EQ(
      ModuleNamesOfEachUnit({"module m; endmodule\n", "module n; endmodule\n",
                             "module p; endmodule\n"}),
      (std::vector<std::string>{"m", "n", "p"}));
}

TEST(CompilationUnitPreprocessing, LongUnitsKeepTheirModuleNames) {
  EXPECT_EQ(
      ModuleNamesOfEachUnit({"module first_unit_module;\n"
                             "  logic [7:0] data;\n"
                             "endmodule\n",
                             "module second_unit_module;\n"
                             "  logic [7:0] data;\n"
                             "endmodule\n"}),
      (std::vector<std::string>{"first_unit_module", "second_unit_module"}));
}

}  // namespace
