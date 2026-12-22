#include <gtest/gtest.h>

#include <filesystem>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "driver/precompile_run.h"
#include "fixture_diagnosed.h"
#include "helpers_captured_output.h"
#include "helpers_held_library.h"
#include "helpers_reported_error.h"
#include "helpers_viewport_envelopes.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/precompiled_library.h"

using namespace delta;

namespace {

constexpr std::string_view kLibraryFile = "rtl.dpl";

struct InMemoryRun {
  CliOptions opts;
  std::map<std::string, std::string> sources;
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  bool writable = true;
  HeldLibrary held;
  std::vector<PrecompiledDirectives> kept;
  std::string printed;

  InMemoryRun() {
    opts.precompile_library = "rtlLib";
    opts.precompile_output = std::string(kLibraryFile);
    opts.protect.exchange_key = std::string(kViewportEnvelopeKey);
  }

  void Give(const std::string& path, std::string_view text) {
    opts.source_files.push_back(path);
    sources.emplace(path, text);
  }

  int Run() {
    const PrecompileFiles kFiles{
        .read = [this](const std::string& path) -> std::optional<std::string> {
          auto source = sources.find(path);
          if (source == sources.end()) return std::nullopt;
          return source->second;
        },
        .save =
            [this](std::string_view source, std::string_view library,
                   const std::filesystem::path& path,
                   const PrecompiledDirectives& directives) {
              EXPECT_EQ(path, std::filesystem::path(kLibraryFile));
              if (!writable) return false;
              held.Hold(source, library, directives);
              kept.push_back(directives);
              return true;
            }};
    CaptureStderr();
    const int kStatus = RunPrecompile(opts, mgr, diag, kFiles);
    printed = GetCapturedStderr();
    return kStatus;
  }

  bool Printed(std::string_view text) const {
    return printed.find(text) != std::string::npos;
  }
};

TEST(PrecompileRun, EverySourceIsCompiledIntoTheLibraryNamed) {
  InMemoryRun run;
  run.Give("a.sv", "module a;\nendmodule\n");
  run.Give("b.sv", "module b;\nendmodule\n");
  ASSERT_EQ(run.Run(), 0);
  HeldCells cells;
  ASSERT_TRUE(cells.Load(run.held));
  ASSERT_EQ(cells.target.modules.size(), 2u);
  EXPECT_EQ(cells.target.modules[0]->name, "a");
  EXPECT_EQ(cells.target.modules[0]->library, "rtlLib");
  EXPECT_EQ(cells.target.modules[1]->name, "b");
  EXPECT_EQ(cells.target.modules[1]->library, "rtlLib");
}

TEST(PrecompileRun, TheLibraryAndItsFileAreNamedTogether) {
  InMemoryRun no_library;
  no_library.opts.precompile_library.clear();
  EXPECT_EQ(no_library.Run(), 1);
  EXPECT_TRUE(no_library.Printed(
      "--precompile-into and --precompile-out are used together\n"));

  InMemoryRun no_file;
  no_file.opts.precompile_output.clear();
  EXPECT_EQ(no_file.Run(), 1);
  EXPECT_TRUE(no_file.Printed(
      "--precompile-into and --precompile-out are used together\n"));
}

TEST(PrecompileRun, ASourceThatCannotBeReadLeavesTheLibraryAsItWas) {
  InMemoryRun run;
  run.Give("a.sv", "module a;\nendmodule\n");
  run.opts.source_files.emplace_back("missing.sv");
  EXPECT_EQ(run.Run(), 1);
  EXPECT_TRUE(run.kept.empty());
}

TEST(PrecompileRun, ASourceThatDoesNotPreprocessIsNotCompiled) {
  InMemoryRun run;
  run.Give("a.sv", "`begin_keywords \"1800-2023\"\nmodule a;\nendmodule\n");
  EXPECT_EQ(run.Run(), 1);
  EXPECT_TRUE(ReportedError(run.diag.Diagnostics(),
                            "`begin_keywords without matching `end_keywords", 1,
                            "22.14"));
  EXPECT_TRUE(run.kept.empty());
}

TEST(PrecompileRun, ASourceThatDoesNotParseIsNotCompiled) {
  InMemoryRun run;
  run.Give("a.sv", "module broken;\nendmodule\n%\n");
  EXPECT_EQ(run.Run(), 1);
  EXPECT_TRUE(ReportedError(run.diag.Diagnostics(),
                            "expected top-level declaration", 3, "3.12.1"));
  EXPECT_TRUE(run.Printed("could not precompile a.sv into rtl.dpl\n"));
  EXPECT_TRUE(run.kept.empty());
}

TEST(PrecompileRun, ALibraryThatCannotBeWrittenFailsTheRun) {
  InMemoryRun run;
  run.writable = false;
  run.Give("a.sv", "module a;\nendmodule\n");
  EXPECT_EQ(run.Run(), 1);
  EXPECT_TRUE(run.Printed("could not precompile a.sv into rtl.dpl\n"));
}

constexpr std::string_view kAdderGivenAgain =
    "module 'adder' is written to library 'rtlLib' more than once in this "
    "invocation";

void GiveTheAdderTwice(InMemoryRun& run) {
  run.Give("first.sv", "module adder;\nendmodule\n");
  run.Give("second.sv", "\n\nmodule adder;\nendmodule\n");
}

TEST(PrecompileRun, TwoModulesOfOneNameWarnAtTheSecond) {
  InMemoryRun run;
  GiveTheAdderTwice(run);
  EXPECT_EQ(run.Run(), 0);
  EXPECT_EQ(WarningCount(run.diag), 1u);
  EXPECT_TRUE(
      ReportedWarning(run.diag.Diagnostics(), kAdderGivenAgain, 3, "33.3.1.1"));
  HeldCells cells;
  ASSERT_TRUE(cells.Load(run.held));
  ASSERT_EQ(cells.target.modules.size(), 1u);
  EXPECT_EQ(cells.target.modules[0]->range.start.line, 3u);
}

TEST(PrecompileRun, TwoModulesOfOneNameInOneSourceWarnToo) {
  InMemoryRun run;
  run.Give("both.sv", "module adder;\nendmodule\nmodule adder;\nendmodule\n");
  EXPECT_EQ(run.Run(), 0);
  EXPECT_EQ(WarningCount(run.diag), 1u);
  EXPECT_TRUE(
      ReportedWarning(run.diag.Diagnostics(), kAdderGivenAgain, 3, "33.3.1.1"));
}

TEST(PrecompileRun, AWarningTakenAsAnErrorFailsTheRun) {
  InMemoryRun run;
  run.diag.Engine().SetWarningsAsErrors(true);
  GiveTheAdderTwice(run);
  EXPECT_EQ(run.Run(), 1);
  EXPECT_TRUE(
      ReportedError(run.diag.Diagnostics(), kAdderGivenAgain, 3, "33.3.1.1"));
}

TEST(PrecompileRun, TwoInterfacesOfOneNameDrawNoWarning) {
  InMemoryRun run;
  run.Give("first.sv", "interface bus;\nendinterface\n");
  run.Give("second.sv", "interface bus;\nendinterface\n");
  EXPECT_EQ(run.Run(), 0);
  EXPECT_EQ(WarningCount(run.diag), 0u);
}

TEST(PrecompileRun, AModuleAndItsExternDeclarationDrawNoWarning) {
  InMemoryRun run;
  run.Give("adder.sv",
           "extern module adder(input logic a);\n"
           "module adder(input logic a);\n"
           "endmodule\n"
           "extern module adder(input logic a);\n");
  EXPECT_EQ(run.Run(), 0);
  EXPECT_EQ(WarningCount(run.diag), 0u);
}

TEST(PrecompileRun, EachSourceKeepsOnlyItsOwnDirectives) {
  InMemoryRun run;
  run.Give("a.sv", "`celldefine\nmodule a;\nendmodule\n`endcelldefine\n");
  run.Give("b.sv", "module b;\nendmodule\n");
  ASSERT_EQ(run.Run(), 0);
  ASSERT_EQ(run.kept.size(), 2u);
  EXPECT_EQ(run.kept[0].cell_modules, std::vector<std::string>{"a"});
  EXPECT_TRUE(run.kept[1].cell_modules.empty());
  ASSERT_EQ(run.kept[1].modules.size(), 1u);
  EXPECT_EQ(run.kept[1].modules[0].module, "b");
}

TEST(PrecompileRun, ASealedModelKeepsItsLicenceAndItsProtection) {
  InMemoryRun run;
  run.Give("sealed.sv",
           Sealed("module open_m;\n"
                  "endmodule\n"
                  "`pragma protect begin\n"
                  "`pragma protect runtime_license=(library=\"liblic.so\", "
                  "entry=\"checkout\", feature=\"simulate\", match=7)\n"
                  "module sealed_m;\n"
                  "endmodule\n"
                  "`pragma protect end\n"));
  ASSERT_EQ(run.Run(), 0);
  HeldCells cells;
  ASSERT_TRUE(cells.Load(run.held));
  ASSERT_EQ(cells.licenses.size(), 1u);
  EXPECT_EQ(cells.licenses[0].license.library, "liblic.so");
  EXPECT_EQ(cells.licenses[0].license.feature, "simulate");
  EXPECT_EQ(cells.licenses[0].license.match, 7u);
  ASSERT_EQ(cells.target.modules.size(), 2u);
  EXPECT_FALSE(cells.mgr.IsProtected(cells.target.modules[0]->range.start));
  EXPECT_TRUE(cells.mgr.IsProtected(cells.target.modules[1]->range.start));
}

TEST(PrecompileRun, AViewportIsKeptWithTheLinesOfItsEnvelope) {
  InMemoryRun run;
  run.Give("open.sv", ModuleEnvelopeNaming("secret.inner"));
  ASSERT_EQ(run.Run(), 0);
  ASSERT_EQ(run.kept.size(), 1u);
  ASSERT_EQ(run.kept[0].viewports.size(), 1u);
  const PrecompiledViewport& viewport = run.kept[0].viewports[0];
  EXPECT_EQ(viewport.object, "secret.inner");
  EXPECT_EQ(viewport.access, "r");
  EXPECT_EQ(viewport.line, 2u);
  EXPECT_EQ(viewport.first_line, 1u);
  EXPECT_EQ(viewport.last_line, 11u);
}

bool StandsInItsEnvelope(const PrecompiledViewport& viewport) {
  return viewport.first_line > 0 && viewport.first_line <= viewport.line &&
         viewport.line <= viewport.last_line;
}

TEST(PrecompileRun, AViewportOfASealedEnvelopeIsKeptInsideIt) {
  InMemoryRun run;
  run.Give("sealed.sv", Sealed(ModuleEnvelopeNaming("secret.inner")));
  ASSERT_EQ(run.Run(), 0);
  ASSERT_EQ(run.kept.size(), 1u);
  ASSERT_EQ(run.kept[0].viewports.size(), 1u);
  const PrecompiledViewport& viewport = run.kept[0].viewports[0];
  EXPECT_TRUE(StandsInItsEnvelope(viewport));
  HeldCells cells;
  ASSERT_TRUE(cells.Load(run.held));
  ASSERT_EQ(cells.target.modules.size(), 4u);
  const ModuleDecl* secret = cells.target.modules[0];
  EXPECT_EQ(secret->name, "secret");
  EXPECT_LE(viewport.first_line, secret->range.start.line);
  EXPECT_GE(viewport.last_line, secret->range.end.line);
  EXPECT_LT(viewport.last_line, cells.target.modules[2]->range.start.line);
}

TEST(PrecompileRun, AViewportRenumberedByALineDirectiveStaysInItsEnvelope) {
  InMemoryRun run;
  run.Give("moved.sv",
           "`pragma protect begin\n"
           "`line 1 \"other.sv\" 0\n" +
               ViewportLine("secret.inner") +
               "module secret;\n"
               "  wire inner;\n"
               "endmodule\n"
               "`pragma protect end\n");
  ASSERT_EQ(run.Run(), 0);
  ASSERT_EQ(run.kept.size(), 1u);
  ASSERT_EQ(run.kept[0].viewports.size(), 1u);
  EXPECT_TRUE(StandsInItsEnvelope(run.kept[0].viewports[0]));
}

}  // namespace
