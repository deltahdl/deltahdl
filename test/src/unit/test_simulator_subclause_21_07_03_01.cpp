#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_memory_dump_run.h"
#include "fixture_memory_vcd.h"
#include "helpers_reported_error.h"
#include "helpers_text_lines.h"
#include "helpers_text_section.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

struct ScheduledPortsVcd : MemoryVcd {
  std::vector<Variable*> held;

  explicit ScheduledPortsVcd(const std::vector<std::string_view>& ports) {
    vcd.SetExtended();
    vcd.SetExtendedPortNodes();
    vcd.SetTopScope("t");
    for (std::string_view port : ports) {
      held.push_back(Holding("0"));
      vcd.RegisterSignal(VcdSignalSpec{port, 1, held.back()});
    }
  }

  std::string RecordedPorts() {
    std::string codes;
    for (const std::string& record :
         Lines(Added([](VcdWriter& w) { w.DumpChangedValues(0); }))) {
      if (record[0] == 'p') codes += record.substr(record.find('<'));
    }
    return codes;
  }

  std::string PortsAfterAChange() {
    for (Variable* port : held) port->value = Bits("1");
    return RecordedPorts();
  }
};

TEST(VcdPortSelection, ACallWithNoScopeDumpsThePortsOfItsOwnModule) {
  ScheduledPortsVcd dump({"p"});
  dump.vcd.SchedulePortDumpStart({}, 3);
  EXPECT_EQ(dump.RecordedPorts(), "<0");
  EXPECT_EQ(dump.PortsAfterAChange(), "<0");
}

TEST(VcdPortSelection, EachCallAddsThePortsOfItsScopesAndNoneBelowThem) {
  ScheduledPortsVcd dump({"p", "u1.a", "u1.s.b", "u2.c"});
  dump.vcd.SchedulePortDumpStart({"t.u1"}, 3);
  dump.vcd.SchedulePortDumpStart({"t.u2"}, 3);
  EXPECT_EQ(dump.RecordedPorts(), "<1<3");
  EXPECT_EQ(dump.PortsAfterAChange(), "<1<3");
}

TEST(VcdPortSelection, ACallWithNoScopeKeepsThePortsAnotherCallNames) {
  ScheduledPortsVcd named_first({"p", "u1.a"});
  named_first.vcd.SchedulePortDumpStart({"t.u1"}, 3);
  named_first.vcd.SchedulePortDumpStart({}, 3);
  EXPECT_EQ(named_first.RecordedPorts(), "<0<1");
  EXPECT_EQ(named_first.PortsAfterAChange(), "<0<1");
  ScheduledPortsVcd named_last({"p", "u1.a"});
  named_last.vcd.SchedulePortDumpStart({}, 3);
  named_last.vcd.SchedulePortDumpStart({"t.u1"}, 3);
  EXPECT_EQ(named_last.RecordedPorts(), "<0<1");
  EXPECT_EQ(named_last.PortsAfterAChange(), "<0<1");
}

std::string DumpportsDesign(const std::string& calls) {
  return "module leaf(input i);\n"
         "endmodule\n"
         "module dut(input i);\n"
         "  leaf s(i);\n"
         "endmodule\n"
         "module t;\n"
         "  parameter string PAR = \"par.vcd\";\n"
         "  logic a = 1'b0;\n"
         "  logic [3:0] v = 4'd1;\n"
         "  struct packed {logic b; logic c;} rec = 2'b10;\n"
         "  string fn = \"var.vcd\";\n"
         "  string names [0:1] = '{\"zero.vcd\", \"one.vcd\"};\n"
         "  dut u(a);\n"
         "  dut w [0:1] (a);\n"
         "  initial begin\n"
         "    " +
         calls +
         ";\n"
         "    #1;\n"
         "  end\n"
         "endmodule\n";
}

void ExpectDumpportsReported(const std::string& calls, const std::string& at,
                             const std::string& message) {
  const std::string kSource = DumpportsDesign(calls);
  MemoryDumpRun run;
  run.Run(kSource);
  EXPECT_TRUE(ReportedError(run.f.diag.Diagnostics(), message,
                            LineHolding(kSource, at), "21.7.3.1"))
      << calls;
}

TEST(DumpportsTask, AScopeThatIsNoModuleIsReported) {
  const std::vector<std::vector<std::string>> kEntries = {
      {"\"u\"", "a string literal"}, {"v", "a variable"},
      {"v[0]", "a variable"},        {"rec.b", "a variable"},
      {"v + 1", "an expression"},
  };
  for (const std::vector<std::string>& entry : kEntries) {
    const std::string kCall =
        std::format("$dumpports({}, \"p.vcd\")", entry[0]);
    ExpectDumpportsReported(
        kCall, kCall,
        "$dumpports scope_list entry must be a module, not " + entry[1]);
  }
}

TEST(DumpportsTask, AScopeNamedTwiceIsReported) {
  for (const char* call :
       {"$dumpports(u, u, \"p.vcd\")", "$dumpports(w[1].s, w[1].s)"}) {
    ExpectDumpportsReported(call, call,
                            "$dumpports scope_list entries must be unique");
  }
  ExpectDumpportsReported(
      "$dumpports(u, \"p.vcd\");\n    $dumpports(u, \"q.vcd\")",
      "$dumpports(u, \"q.vcd\")",
      "$dumpports scope already named by an earlier call");
}

TEST(DumpportsTask, DifferentModulesAreAccepted) {
  for (const char* call :
       {"$dumpports(u, \"p.vcd\")", "$dumpports(t.u, u.s, \"p.vcd\")",
        "$dumpports(w[0].s, w[1].s, \"p.vcd\")",
        "$dumpports(u, \"p.vcd\");\n    $dumpports(u.s, \"q.vcd\")"}) {
    MemoryDumpRun run;
    run.Run(DumpportsDesign(call));
    EXPECT_FALSE(run.f.has_errors) << call;
  }
}

TEST(DumpportsTask, AFileNamedTwiceIsReported) {
  ExpectDumpportsReported(
      "$dumpports(u, \"p.vcd\");\n    $dumpports(u.s, \"p.vcd\")",
      "$dumpports(u.s",
      "$dumpports may not name the same output file more than once");
}

TEST(DumpportsTask, ACallAtAnotherTimeIsReported) {
  ExpectDumpportsReported(
      "$dumpports(u, \"p.vcd\");\n    #1 $dumpports(u.s, \"q.vcd\")",
      "#1 $dumpports",
      "all $dumpports tasks must execute at the same simulation time");
}

struct DumpportsFile {
  const char* call;
  const char* names;
};

TEST(DumpportsTask, EveryFormOfFilenameNamesTheFile) {
  const std::vector<DumpportsFile> kCalls = {
      {"$dumpports", "dumpports.vcd "},
      {"$dumpports()", "dumpports.vcd "},
      {"$dumpports(u)", "dumpports.vcd "},
      {"$dumpports(u, )", "dumpports.vcd "},
      {"$dumpports(, \"lit.vcd\")", "lit.vcd "},
      {"$dumpports(\"alone.vcd\")", "alone.vcd "},
      {"$dumpports(u, \"oct\\056vcd\")", "oct.vcd "},
      {"$dumpports(u, fn)", "var.vcd "},
      {"$dumpports(u, names[1])", "one.vcd "},
      {"$dumpports(u, PAR)", "par.vcd "},
      {"$dumpports(u, {\"two\", \".vcd\"})", "two.vcd "},
      {"$dumpports(u, $sformatf(\"s%0d.vcd\", 7))", "s7.vcd "},
  };
  for (const DumpportsFile& written : kCalls) {
    MemoryDumpRun run;
    run.Run(DumpportsDesign(written.call));
    EXPECT_EQ(run.Names(), written.names) << written.call;
    EXPECT_FALSE(run.f.has_errors) << written.call;
    EXPECT_EQ(TextBetween(run.OnlyFile(), "DeltaHDL 0.1.0\n  ", "\n$end")
                  .substr(0, 10),
              "$dumpports")
        << written.call;
  }
}

TEST(DumpportsTask, TheVersionHoldsEveryCallAsItIsWritten) {
  MemoryDumpRun run;
  run.Run(
      DumpportsDesign("$dumpports(u, {\"two\", \".vcd\"});\n"
                      "    $dumpports(u.s, fn)"));
  EXPECT_EQ(TextBetween(TextFrom(run.files.begin()->second.str(), "$version"),
                        "DeltaHDL 0.1.0\n", "$end"),
            "  $dumpports(u, {\"two\", \".vcd\"})\n"
            "  $dumpports(u.s, fn)\n");
}

struct DumpportsFolder {
  const char* file;
  const char* folder;
};

TEST(DumpportsTask, AFileInAFolderThatTakesNoWritesIsReported) {
  const std::vector<DumpportsFolder> kFiles = {
      {"p.vcd", "."}, {"/p.vcd", "/"}, {"d/e/p.vcd", "d/e"}};
  for (const DumpportsFolder& named : kFiles) {
    const std::string kCall = std::format("$dumpports(u, \"{}\")", named.file);
    const std::string kSource = DumpportsDesign(kCall);
    MemoryDumpRun run;
    run.folders_are_writable = false;
    run.Run(kSource);
    EXPECT_EQ(run.folders_checked, std::vector<std::string>{named.folder})
        << named.file;
    EXPECT_TRUE(ReportedError(
        run.f.diag.Diagnostics(),
        "$dumpports cannot write dump file at path: " + std::string(named.file),
        LineHolding(kSource, kCall), "21.7.3.1"))
        << named.file;
  }
}

TEST(DumpportsTask, AFileThatDoesNotOpenHoldsNoDump) {
  MemoryDumpRun run;
  run.files_open = false;
  run.Run(DumpportsDesign("$dumpports(u, \"p.vcd\");\n    #1 a = 1'b1"));
  EXPECT_EQ(run.Names(), "");
}

}  // namespace
