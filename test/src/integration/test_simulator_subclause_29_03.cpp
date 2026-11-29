#include <gtest/gtest.h>

#include <iostream>
#include <sstream>
#include <string>

#include "driver/cli_options.h"
#include "driver/protect_license_libraries.h"
#include "driver/source_units.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"
#include "parser/ast_design.h"
#include "parser/library_map.h"
#include "parser/single_pass_compile.h"

using namespace delta;

namespace {

constexpr const char* kLaterFileTop =
    "module top;\n"
    "  reg d, c;\n"
    "  wire q1, q2, q3, q4;\n"
    "  myudp (q1, d, c);\n"
    "  myudp u2 (q2, d, c);\n"
    "  myudp #5 u3 (q3, d, c);\n"
    "  myudp (strong1, weak0) u4 (q4, d, c);\n"
    "  initial begin\n"
    "    d = 1; c = 1;\n"
    "    #10 $display(\"%b%b%b%b %v\", q1, q2, q3, q4, q4);\n"
    "  end\n"
    "endmodule\n";

constexpr const char* kLaterFilePrimitive =
    "primitive myudp(output q, input d, c);\n"
    "  table\n"
    "    1 1 : 1;\n"
    "    0 ? : 0;\n"
    "    ? 0 : 0;\n"
    "  endtable\n"
    "endprimitive\n";

constexpr const char* kLaterFileOutput = "1111 St1\n";

std::string RunElaborated(RtlirDesign* design, SimFixture& f) {
  std::ostringstream captured;
  std::streambuf* old_buf = std::cout.rdbuf(captured.rdbuf());
  if (design != nullptr) LowerAndRun(design, f);
  std::cout.rdbuf(old_buf);
  return captured.str();
}

TEST(UdpDefinedInALaterFile, EveryInstanceFormRunsThroughTheDriver) {
  ScratchDir tmp;
  CliOptions opts;
  opts.source_files.push_back(tmp.Write("top.sv", kLaterFileTop).string());
  opts.source_files.push_back(
      tmp.Write("prim.sv", kLaterFilePrimitive).string());
  SimFixture f;
  ProtectLicenseLibraries licenses;
  auto pp = PreprocessSources(opts, f.mgr, f.diag, licenses);
  auto* cu = ParseSource(pp, f.mgr, f.diag, f.arena);
  ASSERT_NE(cu, nullptr);
  ApplyPreprocMetadata(cu, pp);
  Elaborator elab(f.arena, f.diag, cu);
  EXPECT_EQ(RunElaborated(elab.Elaborate("top"), f), kLaterFileOutput);
  EXPECT_FALSE(f.has_errors);
}

TEST(UdpDefinedInALaterFile, EveryInstanceFormRunsThroughTheCommandLine) {
  ScratchDir tmp;
  tmp.Write("lib.map", "library rtlLib src/*.sv;\n");
  auto top = tmp.Write("src/top.sv", kLaterFileTop);
  auto prim = tmp.Write("src/prim.sv", kLaterFilePrimitive);
  SimFixture f;
  LibraryMap libs;
  ASSERT_TRUE(libs.LoadMapFile(tmp.dir / "lib.map"));
  CompilationUnit unit;
  SinglePassCompiler compiler(libs, f.mgr, f.arena, f.diag);
  ASSERT_TRUE(compiler.CompileCommandLine({top, prim}, unit));
  Elaborator elab(f.arena, f.diag, &unit);
  EXPECT_EQ(RunElaborated(elab.Elaborate("top"), f), kLaterFileOutput);
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
