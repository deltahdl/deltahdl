#include <gtest/gtest.h>

#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_memory_vcd.h"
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

}  // namespace
