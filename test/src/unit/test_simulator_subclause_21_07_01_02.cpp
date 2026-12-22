#include <gtest/gtest.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_memory_dump_run.h"
#include "fixture_memory_vcd.h"
#include "helpers_reported_error.h"
#include "helpers_text_lines.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

constexpr std::array<std::string_view, 6> kVariables = {
    "a", "mod1.b", "mod1.v.c", "mod10.d", "mod2.net1", "mod2.net2"};

struct SelectionVcd : MemoryVcd {
  SelectionVcd() {
    for (std::string_view name : kVariables) {
      vcd.RegisterSignal(VcdSignalSpec{name, 1, Holding("1")});
    }
  }

  std::string Selected(const std::vector<std::string_view>& scopes,
                       uint64_t level) {
    std::string names;
    for (const std::string& record : Lines(Added([&](VcdWriter& w) {
           w.DumpScopeSelectedValues(scopes, level);
         }))) {
      if (record[0] != '1') continue;
      names += kVariables.at(static_cast<size_t>(record[1] - '!'));
      names += ' ';
    }
    return names;
  }
};

struct SelectionCase {
  const char* name;
  std::vector<std::string_view> scopes;
  uint64_t level;
  const char* selected;
};

TEST(VcdVariableSelection, TheLevelAndTheScopesChooseTheVariables) {
  const std::vector<SelectionCase> kCases = {
      {"the whole top module",
       {"top"},
       0,
       "a mod1.b mod1.v.c mod10.d mod2.net1 mod2.net2 "},
      {"the top module alone", {"top"}, 1, "a "},
      {"the top module and one level below",
       {"top"},
       2,
       "a mod1.b mod10.d mod2.net1 mod2.net2 "},
      {"an instance and all below it", {"top.mod1"}, 0, "mod1.b mod1.v.c "},
      {"an instance alone", {"top.mod1"}, 1, "mod1.b "},
      {"an instance named from the top module", {"mod1"}, 1, "mod1.b "},
      {"an instance and a variable of another",
       {"top.mod1", "top.mod2.net1"},
       0,
       "mod1.b mod1.v.c mod2.net1 "},
      {"a variable at level 1", {"top.mod2.net1"}, 1, "mod2.net1 "},
      {"a scope whose name only begins like the top module's",
       {"topmost.mod1"},
       0,
       ""},
      {"a scope of another top module", {"other.mod1"}, 0, ""},
  };
  for (const SelectionCase& call : kCases) {
    SelectionVcd dump;
    dump.vcd.SetTopScope("top");
    EXPECT_EQ(dump.Selected(call.scopes, call.level), call.selected)
        << call.name;
  }
}

TEST(VcdVariableSelection, AFileWithNoTopScopeTakesAScopeAsItIsNamed) {
  SelectionVcd dump;
  EXPECT_EQ(dump.Selected({"mod1"}, 0), "mod1.b mod1.v.c ");
}

TEST(VcdVariableSelection, OnlyTheListedVariablesAndTheirScopesAreDeclared) {
  MemoryVcd dump;
  const auto kDeclare = [&dump](std::string_view path, std::string_view name) {
    VcdSignalSpec spec;
    spec.name = path;
    spec.var = dump.Holding("1");
    spec.ref_name = name;
    dump.vcd.RegisterSignal(spec);
  };
  dump.vcd.SetTopScope("top");
  dump.vcd.BufferDeclarations();
  dump.vcd.BeginScope("top");
  kDeclare("a", "a");
  dump.vcd.BeginScope("mod1");
  kDeclare("mod1.b", "b");
  dump.vcd.EndScope();
  dump.vcd.BeginScope("mod2");
  kDeclare("mod2.net1", "net1");
  kDeclare("mod2.net2", "net2");
  dump.vcd.EndScope();
  dump.vcd.EndScope();
  dump.vcd.EndDefinitions();
  EXPECT_EQ(dump.text.str(), "");
  dump.vcd.DumpScopeSelectedValues({"top.mod2.net1"}, 0);
  dump.vcd.Flush();
  EXPECT_EQ(dump.text.str(),
            "$scope module top $end\n"
            "$scope module mod2 $end\n"
            "$var wire 1 # net1 $end\n"
            "$upscope $end\n"
            "$upscope $end\n"
            "$enddefinitions $end\n"
            "$dumpvars\n"
            "1#\n"
            "$end\n");
}

std::string DumpvarsDesign(const std::string& calls) {
  return "module leaf(input i);\n"
         "  logic x = 1'b1;\n"
         "endmodule\n"
         "module mid(input i);\n"
         "  leaf s(i);\n"
         "endmodule\n"
         "module t;\n"
         "  logic a = 1'b0;\n"
         "  logic [3:0] v = 4'd9;\n"
         "  struct packed {logic b; logic c;} rec = 2'b10;\n"
         "  mid m(a);\n"
         "  initial begin\n"
         "    " +
         calls +
         ";\n"
         "    #1;\n"
         "  end\n"
         "endmodule\n";
}

struct DumpvarsCall {
  const char* calls;
  const char* outline;
};

TEST(DumpvarsTask, ItsArgumentsChooseTheVariablesOfTheFile) {
  const char* const kEverything =
      "module t{ a module m{ i module s{ i x } } rec v } ";
  const std::vector<DumpvarsCall> kCalls = {
      {"$dumpvars", kEverything},
      {"$dumpvars(0)", kEverything},
      {"$dumpvars(1, t)", "module t{ a rec v } "},
      {"$dumpvars(0, m)", "module t{ module m{ i module s{ i x } } } "},
      {"$dumpvars(1, t.m)", "module t{ module m{ i } } "},
      {"$dumpvars(0, m.s, a)", "module t{ a module m{ module s{ i x } } } "},
      {"$dumpvars(1, t.m.s.x)", "module t{ module m{ module s{ x } } } "},
      {"$dumpvars(1, v[2])", "module t{ v } "},
      {"$dumpvars(1, v[2:1])", "module t{ v } "},
      {"$dumpvars(1, rec.b)", "module t{ rec } "},
      {"$dumpvars(1, v);\n    $dumpvars(1, a)", "module t{ a v } "},
  };
  for (const DumpvarsCall& written : kCalls) {
    MemoryDumpRun run;
    run.Run(DumpvarsDesign(written.calls));
    EXPECT_EQ(DumpOutline(run.OnlyFile()), written.outline) << written.calls;
  }
}

TEST(DumpvarsTask, ATaskAtAnotherTimeIsReported) {
  const std::string kSource =
      DumpvarsDesign("$dumpvars(1, a);\n    #1 $dumpvars(1, v)");
  MemoryDumpRun run;
  run.Run(kSource);
  EXPECT_TRUE(ReportedError(
      run.f.diag.Diagnostics(),
      "all $dumpvars tasks must execute at the same simulation time",
      LineHolding(kSource, "#1 $dumpvars"), "21.7.1.2"));
  EXPECT_EQ(DumpOutline(run.OnlyFile()), "module t{ a } ");
}

TEST(DumpvarsTask, AFileThatDoesNotOpenHoldsNoDump) {
  MemoryDumpRun run;
  run.files_open = false;
  run.Run(DumpvarsDesign("$dumpvars;\n    #1 a = 1'b1"));
  EXPECT_EQ(run.Names(), "");
}

}  // namespace
