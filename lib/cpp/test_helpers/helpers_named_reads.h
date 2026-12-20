#pragma once

#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

namespace delta {

struct NamedRead {
  const char* declarations;
  const char* read;
  const char* unrelated;
  const char* related;
};

inline constexpr NamedRead kNamedReads[] = {
    {"struct packed { logic a; logic b; } s = 0; logic a = 0;", "s.a", "a = 1",
     "s.a = 1"},
    {"leaf u(); logic v = 0;", "u.v", "v = 1", "u.v = 1"},
    {"int q[$]; int size = 0;", "q.size", "size = 1", "q.push_back(3)"},
    {"leaf u[2](); logic v = 0;", "u[1].v", "v = 1; u[0].v = 1", "u[1].v = 1"},
    {"for (genvar i = 0; i < 2; i++) begin : g logic v = 0; end logic v = 0;",
     "g[0].v", "v = 1; g[1].v = 1", "g[0].v = 1"},
    {"localparam int P = 1; leaf u[2](); logic v = 0;", "u[P].v",
     "v = 1; u[0].v = 1", "u[1].v = 1"}};

struct UnitRead {
  const char* unit;
  NamedRead named;
};

inline constexpr UnitRead kUnitReads[] = {
    {.unit = "int x;\n",
     .named = {.declarations = "int x;",
               .read = "$unit::x",
               .unrelated = "x = 1",
               .related = "$unit::x = 1"}},
    {.unit = "logic [3:0] v = 0;\n",
     .named = {.declarations = "logic [3:0] v = 0;",
               .read = "$unit::v[1]",
               .unrelated = "v[1] = 1",
               .related = "$unit::v[1] = 1"}},
    {.unit = "logic [3:0] v = 0;\n",
     .named = {.declarations = "logic [3:0] v = 0;",
               .read = "$unit::v[2:1]",
               .unrelated = "v[2:1] = 1",
               .related = "$unit::v[2:1] = 1"}},
    {.unit = "int a[2];\n",
     .named = {.declarations = "int a[2];",
               .read = "$unit::a[1]",
               .unrelated = "a[1] = 1",
               .related = "$unit::a[1] = 1"}},
    {.unit = "int a[2];\n",
     .named = {.declarations = "int a[2]; int i = 1;",
               .read = "$unit::a[i]",
               .unrelated = "a[1] = 1",
               .related = "$unit::a[1] = 1"}},
    {.unit = "typedef struct packed { logic a; logic b; } st;\nst s = 0;\n",
     .named = {.declarations = "st s = 0;",
               .read = "$unit::s.a",
               .unrelated = "s.a = 1",
               .related = "$unit::s.a = 1"}},
    {.unit = "int q[$];\n",
     .named = {.declarations = "int q[$];",
               .read = "$unit::q.size()",
               .unrelated = "q.push_back(1)",
               .related = "$unit::q.push_back(1)"}}};

inline void ExpectRunsAt(const std::string& procedure, const NamedRead& named,
                         const std::string& times,
                         const std::string& unit = "") {
  const std::string kSource = unit +
                              "module leaf;\n"
                              "  logic v = 0;\n"
                              "endmodule\n"
                              "module t;\n  " +
                              std::string(named.declarations) +
                              "\n  int y;\n  " + procedure +
                              " begin\n    y = " + named.read +
                              ";\n    $display(\"%0t\", $time);\n  end\n"
                              "  initial begin\n    #1 " +
                              named.unrelated + ";\n    #1 " + named.related +
                              ";\n  end\n"
                              "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCapture(kSource, f), times) << kSource;
  EXPECT_FALSE(f.diag.HasErrors()) << kSource;
}

}  // namespace delta
