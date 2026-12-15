#include <gtest/gtest.h>

#include <fstream>
#include <string>
#include <string_view>

#include "fixture_extended_vcd_from_source.h"
#include "fixture_simulator.h"
#include "fixture_vcd_dump_from_source.h"
#include "fixture_vcd_dump_run.h"
#include "helpers_reported_error.h"
#include "helpers_text_lines.h"

namespace delta {
namespace {

class DumpportsSysTask : public VcdDumpRunTestBase {
 protected:
  std::string RunVcd(SimFixture& f, const std::string& src,
                     std::string_view file = "dumpports.vcd") {
    return RunVcdDump(f, src, {.file = file});
  }

  static bool Written(const std::string& content) {
    return content.rfind("$date", 0) == 0;
  }
};

TEST_F(DumpportsSysTask, NoArgumentFormsUseDefaults) {
  SimFixture f1;
  auto bare = RunVcd(f1,
                     "module t;\n"
                     "  logic a;\n"
                     "  initial begin\n"
                     "    a = 1'b1;\n"
                     "    $dumpports;\n"
                     "  end\n"
                     "endmodule\n");
  EXPECT_FALSE(f1.diag.HasErrors());
  EXPECT_EQ(f1.ctx.Vcd().GetDumpportsFileName(), "dumpports.vcd");
  EXPECT_TRUE(Written(bare)) << bare;

  SimFixture f2;
  auto content = RunVcd(f2,
                        "module t;\n"
                        "  logic a;\n"
                        "  initial begin\n"
                        "    a = 1'b1;\n"
                        "    $dumpports();\n"
                        "  end\n"
                        "endmodule\n");
  EXPECT_FALSE(f2.diag.HasErrors());
  EXPECT_EQ(f2.ctx.Vcd().GetDumpportsFileName(), "dumpports.vcd");
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, NullScopeCommaThenStringLiteralFilename) {
  SimFixture f;
  auto content = RunVcd(f,
                        "module t;\n"
                        "  logic a;\n"
                        "  logic b;\n"
                        "  initial begin\n"
                        "    a = 1'b1;\n"
                        "    b = 1'b0;\n"
                        "    $dumpports(, \"dump2.dump\");\n"
                        "  end\n"
                        "endmodule\n",
                        "dump2.dump");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.Vcd().GetDumpportsFileName(), "dump2.dump");
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, FilenameFromStringTypedVariable) {
  SimFixture f;
  auto content = RunVcd(f,
                        "module t;\n"
                        "  string fn;\n"
                        "  initial begin\n"
                        "    fn = \"sv.vcd\";\n"
                        "    $dumpports(, fn);\n"
                        "  end\n"
                        "endmodule\n",
                        "sv.vcd");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.Vcd().GetDumpportsFileName(), "sv.vcd");
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, FilenameFromIntegralVariable) {
  SimFixture f;
  auto content = RunVcd(f,
                        "module t;\n"
                        "  logic [55:0] fn;\n"
                        "  initial begin\n"
                        "    fn = \"int.vcd\";\n"
                        "    $dumpports(, fn);\n"
                        "  end\n"
                        "endmodule\n",
                        "int.vcd");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.Vcd().GetDumpportsFileName(), "int.vcd");
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, FilenameFromDeclarationInitializedVariable) {
  SimFixture f;
  auto content = RunVcd(f,
                        "module t;\n"
                        "  logic [55:0] fn = \"ini.vcd\";\n"
                        "  initial $dumpports(, fn);\n"
                        "endmodule\n",
                        "ini.vcd");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.Vcd().GetDumpportsFileName(), "ini.vcd");
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, FilenameFromParameterConstant) {
  SimFixture f;
  auto content = RunVcd(f,
                        "module t;\n"
                        "  parameter string FN = \"p.vc\";\n"
                        "  initial $dumpports(, FN);\n"
                        "endmodule\n",
                        "p.vc");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.Vcd().GetDumpportsFileName(), "p.vc");
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, FilenameFromLocalparamConstant) {
  SimFixture f;
  auto content = RunVcd(f,
                        "module t;\n"
                        "  localparam string FN = \"l.vc\";\n"
                        "  initial $dumpports(, FN);\n"
                        "endmodule\n",
                        "l.vc");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.Vcd().GetDumpportsFileName(), "l.vc");
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, NamesFileIndependentlyOfDumpfileCall) {
  SimFixture f;
  auto content = RunVcd(f,
                        "module t;\n"
                        "  logic a;\n"
                        "  initial begin\n"
                        "    a = 1'b1;\n"
                        "    $dumpfile(\"dump1.dump\");\n"
                        "    $dumpports(, \"dump2.dump\");\n"
                        "  end\n"
                        "endmodule\n",
                        "dump2.dump");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.Vcd().GetDumpportsFileName(), "dump2.dump");
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, UnwritablePathReportedAsError) {
  SimFixture f;
  RunDesign(f,
            "module t;\n"
            "  logic a;\n"
            "  initial begin\n"
            "    a = 1'b1;\n"
            "    $dumpports(, \"no_such_dir_21731/f.vcd\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot write dump file at path", 5, "21.7.3.1"));
}

TEST_F(DumpportsSysTask, ExistingFileSilentlyOverwritten) {
  {
    std::ofstream stale("dump2.dump");
    stale << "STALE-CONTENT\n";
  }
  SimFixture f;
  auto content = RunVcd(f,
                        "module t;\n"
                        "  logic a;\n"
                        "  initial begin\n"
                        "    a = 1'b1;\n"
                        "    $dumpports(, \"dump2.dump\");\n"
                        "  end\n"
                        "endmodule\n",
                        "dump2.dump");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(content.find("STALE-CONTENT"), std::string::npos) << content;
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, ScopeWithoutFilenameKeepsDefaultName) {
  SimFixture f;
  auto content = RunVcd(f,
                        "module midA;\n"
                        "  logic [7:0] own;\n"
                        "  initial own = 8'hA5;\n"
                        "endmodule\n"
                        "module t;\n"
                        "  midA c1();\n"
                        "  initial $dumpports(c1);\n"
                        "endmodule\n");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(f.ctx.Vcd().GetDumpportsFileName(), "dumpports.vcd");
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, StringLiteralScopeRejected) {
  SimFixture f;
  RunDesign(f,
            "module midA;\n"
            "  logic [7:0] own;\n"
            "  initial own = 8'hA5;\n"
            "endmodule\n"
            "module t;\n"
            "  midA c1();\n"
            "  initial $dumpports(\"c1\", \"dump2.dump\");\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "must be a module, not a string", 7, "21.7.3.1"));
}

TEST_F(DumpportsSysTask, VariableScopeRejected) {
  SimFixture f;
  RunDesign(f,
            "module t;\n"
            "  logic [7:0] v;\n"
            "  initial begin\n"
            "    v = 8'h01;\n"
            "    $dumpports(v, \"dump2.dump\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "scope_list entry must be a module, not a variable",
                            5, "21.7.3.1"));
}

TEST_F(DumpportsSysTask, DuplicateScopeWithinCallRejected) {
  SimFixture f;
  RunDesign(f,
            "module midA;\n"
            "  logic [7:0] own;\n"
            "  initial own = 8'hA5;\n"
            "endmodule\n"
            "module t;\n"
            "  midA c1();\n"
            "  initial $dumpports(c1, c1, \"dump2.dump\");\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "scope_list entries must be unique", 7,
                            "21.7.3.1"));
}

TEST_F(DumpportsSysTask, DuplicateScopeAcrossCallsRejected) {
  SimFixture f;
  RunDesign(f,
            "module midA;\n"
            "  logic [7:0] own;\n"
            "  initial own = 8'hA5;\n"
            "endmodule\n"
            "module t;\n"
            "  midA c1();\n"
            "  initial begin\n"
            "    $dumpports(c1, \"f1.vcd\");\n"
            "    $dumpports(c1, \"f2.vcd\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "scope already named by an earlier call", 9,
                            "21.7.3.1"));
}

TEST_F(DumpportsSysTask, RepeatedFileNameAcrossCallsRejected) {
  SimFixture f;
  RunDesign(f,
            "module ma;\n"
            "  logic [7:0] xa;\n"
            "  initial xa = 8'h11;\n"
            "endmodule\n"
            "module mb;\n"
            "  logic [7:0] xb;\n"
            "  initial xb = 8'h22;\n"
            "endmodule\n"
            "module t;\n"
            "  ma c1();\n"
            "  mb c2();\n"
            "  initial begin\n"
            "    $dumpports(c1, \"same.vcd\");\n"
            "    $dumpports(c2, \"same.vcd\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "may not name the same output file more than once",
                            14, "21.7.3.1"));
}

TEST_F(DumpportsSysTask, MultipleCallsAtSameTimeAllowed) {
  SimFixture f;
  auto content = RunVcd(f,
                        "module ma;\n"
                        "  logic [7:0] xa;\n"
                        "  initial xa = 8'h11;\n"
                        "endmodule\n"
                        "module mb;\n"
                        "  logic [7:0] xb;\n"
                        "  initial xb = 8'h22;\n"
                        "endmodule\n"
                        "module mc;\n"
                        "  logic [7:0] xc;\n"
                        "  initial xc = 8'h33;\n"
                        "endmodule\n"
                        "module t;\n"
                        "  ma c1();\n"
                        "  mb c2();\n"
                        "  mc c3();\n"
                        "  initial begin\n"
                        "    $dumpports(c1, \"f1.vcd\");\n"
                        "    $dumpports(c2, \"f2.vcd\");\n"
                        "  end\n"
                        "endmodule\n",
                        "f1.vcd");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(Written(content)) << content;
}

TEST_F(DumpportsSysTask, CallsAtDifferentTimesRejected) {
  SimFixture f;
  RunDesign(f,
            "module ma;\n"
            "  logic [7:0] xa;\n"
            "  initial xa = 8'h11;\n"
            "endmodule\n"
            "module mb;\n"
            "  logic [7:0] xb;\n"
            "  initial xb = 8'h22;\n"
            "endmodule\n"
            "module t;\n"
            "  ma c1();\n"
            "  mb c2();\n"
            "  initial begin\n"
            "    $dumpports(c1, \"f1.vcd\");\n"
            "    #10 $dumpports(c2, \"f2.vcd\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "all $dumpports tasks must execute at the same simulation time", 14,
      "21.7.3.1"));
}

TEST_F(DumpportsSysTask, UnwritablePathNames21_7_3_1) {
  SimFixture f;
  RunDesign(f,
            "module t;\n"
            "  logic b;\n"
            "  initial begin\n"
            "    b = 1'b0;\n"
            "    $dumpports(, \"absent_dir_217310/g.vcd\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot write dump file at path", 5, "21.7.3.1"));
}

TEST_F(DumpportsSysTask, StringLiteralScopeNames21_7_3_1) {
  SimFixture f;
  RunDesign(f,
            "module subA;\n"
            "  logic [7:0] own;\n"
            "  initial own = 8'h5A;\n"
            "endmodule\n"
            "module t;\n"
            "  subA k1();\n"
            "  initial $dumpports(\"k1\", \"lit.dump\");\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "not a string literal", 7,
                            "21.7.3.1"));
}

TEST_F(DumpportsSysTask, VariableScopeNames21_7_3_1) {
  SimFixture f;
  RunDesign(f,
            "module t;\n"
            "  logic [7:0] w;\n"
            "  initial begin\n"
            "    w = 8'h02;\n"
            "    $dumpports(w, \"var.dump\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), "not a variable", 5, "21.7.3.1"));
}

TEST_F(DumpportsSysTask, DuplicateScopeWithinCallNames21_7_3_1) {
  SimFixture f;
  RunDesign(f,
            "module subB;\n"
            "  logic [7:0] own;\n"
            "  initial own = 8'h5B;\n"
            "endmodule\n"
            "module t;\n"
            "  subB k2();\n"
            "  initial $dumpports(k2, k2, \"dup.dump\");\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "scope_list entries must be unique", 7,
                            "21.7.3.1"));
}

TEST_F(DumpportsSysTask, DuplicateScopeAcrossCallsNames21_7_3_1) {
  SimFixture f;
  RunDesign(f,
            "module subC;\n"
            "  logic [7:0] own;\n"
            "  initial own = 8'h5C;\n"
            "endmodule\n"
            "module t;\n"
            "  subC k3();\n"
            "  initial begin\n"
            "    $dumpports(k3, \"g1.vcd\");\n"
            "    $dumpports(k3, \"g2.vcd\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "scope already named by an earlier call", 9,
                            "21.7.3.1"));
}

TEST_F(DumpportsSysTask, RepeatedFileNameNames21_7_3_1) {
  SimFixture f;
  RunDesign(f,
            "module na;\n"
            "  logic [7:0] ya;\n"
            "  initial ya = 8'h31;\n"
            "endmodule\n"
            "module nb;\n"
            "  logic [7:0] yb;\n"
            "  initial yb = 8'h32;\n"
            "endmodule\n"
            "module t;\n"
            "  na k4();\n"
            "  nb k5();\n"
            "  initial begin\n"
            "    $dumpports(k4, \"twice.vcd\");\n"
            "    $dumpports(k5, \"twice.vcd\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "may not name the same output file", 14,
                            "21.7.3.1"));
}

TEST_F(DumpportsSysTask, CallsAtDifferentTimesName21_7_3_1) {
  SimFixture f;
  RunDesign(f,
            "module nc;\n"
            "  logic [7:0] yc;\n"
            "  initial yc = 8'h41;\n"
            "endmodule\n"
            "module nd;\n"
            "  logic [7:0] yd;\n"
            "  initial yd = 8'h42;\n"
            "endmodule\n"
            "module t;\n"
            "  nc k6();\n"
            "  nd k7();\n"
            "  initial begin\n"
            "    $dumpports(k6, \"h1.vcd\");\n"
            "    #20 $dumpports(k7, \"h2.vcd\");\n"
            "  end\n"
            "endmodule\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "at the same simulation time",
                            14, "21.7.3.1"));
}

class DumpvarsAndDumpportsFromSource : public VcdDumpFromSourceTestBase {
 protected:
  static std::string SourceCalling(const std::string& tasks) {
    return "module t;\n"
           "  logic a;\n"
           "  initial begin\n"
           "    a = 1'b0;\n" +
           tasks +
           "    #1 a = 1'b1;\n"
           "  end\n"
           "endmodule\n";
  }
};

TEST_F(DumpvarsAndDumpportsFromSource, DumpvarsThenDumpportsWritesBothFiles) {
  RunSource(
      SourceCalling("    $dumpfile(\"a.vcd\");\n"
                    "    $dumpvars;\n"
                    "    $dumpports;\n"));
  EXPECT_EQ(NamesWritten(), "a.vcd dumpports.vcd");
  auto four_state = DumpFile("a.vcd");
  EXPECT_TRUE(Holds(four_state, "$var ")) << four_state;
  EXPECT_FALSE(Holds(four_state, "$var port ")) << four_state;
  EXPECT_TRUE(Holds(DumpFile("dumpports.vcd"), "$var port "))
      << DumpFile("dumpports.vcd");
}

TEST_F(DumpvarsAndDumpportsFromSource, DumpportsThenDumpvarsWritesBothFiles) {
  RunSource(
      SourceCalling("    $dumpports;\n"
                    "    $dumpfile(\"a.vcd\");\n"
                    "    $dumpvars;\n"));
  EXPECT_EQ(NamesWritten(), "a.vcd dumpports.vcd");
  auto four_state = DumpFile("a.vcd");
  EXPECT_TRUE(Holds(four_state, "$var ")) << four_state;
  EXPECT_FALSE(Holds(four_state, "$var port ")) << four_state;
  EXPECT_TRUE(Holds(DumpFile("dumpports.vcd"), "$var port "))
      << DumpFile("dumpports.vcd");
}

TEST_F(DumpvarsAndDumpportsFromSource, DumpportsAloneWritesOnlyItsOwnDefault) {
  RunSource(SourceCalling("    $dumpports;\n"));
  EXPECT_EQ(NamesWritten(), "dumpports.vcd");
}

class DumpportsSelection : public ExtendedVcdFromSource {};

TEST_F(DumpportsSelection, DISABLED_OnlyTheListedModulesOwnPortsAreDumped) {
  EXPECT_EQ(Declared(Run("    $dumpports(u, \"one.vcd\");\n"
                         "    #1 a = 1'b1;\n")),
            "u.a u.b");
}

TEST_F(DumpportsSelection, DISABLED_TwoListedModulesEachGetOnlyTheirPorts) {
  EXPECT_EQ(Declared(Run("    $dumpports(u, v, \"one.vcd\");\n"
                         "    #1 a = 1'b1;\n")),
            "u.a u.b v.c");
}

TEST_F(DumpportsSelection,
       DISABLED_WithNoScopeTheCallingModulesPortsAreDumped) {
  RunSource(
      "module m2(input c, output d);\n"
      "  logic body_var;\n"
      "  assign d = c;\n"
      "  initial $dumpports(, \"self.vcd\");\n"
      "endmodule\n"
      "module t;\n"
      "  logic c = 1'b0;\n"
      "  wire d;\n"
      "  m2 v(c, d);\n"
      "  initial #1 c = 1'b1;\n"
      "endmodule\n");
  EXPECT_EQ(Declared(DumpFile("self.vcd")), "v.c v.d");
}

TEST_F(DumpportsSelection, AnExistingFileIsOverwrittenSilently) {
  {
    std::ofstream stale(scratch_.dir / "one.vcd");
    stale << "stale contents\n";
  }
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 a = 1'b1;\n");
  EXPECT_EQ(content.find("stale"), std::string::npos) << content;
  EXPECT_EQ(content.rfind("$date", 0), 0u) << content;
  EXPECT_TRUE(f_.diag.Diagnostics().empty());
}

TEST_F(DumpportsSelection, DISABLED_SeveralCallsAtOneTimeEachWriteTheirFile) {
  auto one =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    $dumpports(v, \"two.vcd\");\n"
          "    #1 c = 1'b1;\n");
  EXPECT_EQ(Declared(one), "u.a u.b");
  EXPECT_EQ(Declared(DumpFile("two.vcd")), "v.c");
}

TEST_F(DumpportsSelection, DumpingStartsAtTheEndOfATimeZeroUnit) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    a = 1'b1;\n    #1;\n");
  EXPECT_EQ(
      StatesFor(Section(content, "$dumpports"), PortCode(content, "u", "a")),
      "U")
      << content;
}

TEST_F(DumpportsSelection, DumpingStartsAtTheEndOfALaterUnit) {
  auto content =
      Run("    #5 $dumpports(u, \"one.vcd\");\n"
          "    a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(
      StatesFor(Section(content, "$dumpports"), PortCode(content, "u", "a")),
      "U")
      << content;
  EXPECT_LT(content.find("#5"), content.find("\n$dumpports\n")) << content;
}

TEST_F(DumpportsSelection, DumpingStartsAfterTheUnitsNonblockingUpdates) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    a <= 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(
      StatesFor(Section(content, "$dumpports"), PortCode(content, "u", "a")),
      "U")
      << content;
}

TEST_F(DumpportsSelection, APathNameSelectsTheModuleItReaches) {
  auto content =
      Run("    $dumpports(u.lf, \"one.vcd\");\n"
          "    #1;\n");
  auto checkpoint = Section(content, "$dumpports");
  EXPECT_EQ(StatesFor(checkpoint, PortCode(content, "lf", "l")), "D")
      << content;
  EXPECT_EQ(StatesFor(checkpoint, PortCode(content, "u", "a")), "") << content;
}

}  // namespace
}  // namespace delta
