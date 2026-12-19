#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <utility>

#include "fixture_simulator.h"
#include "helpers_lowered_compilation_units.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

void ExpectWhenRun(
    const std::string& src,
    std::initializer_list<std::pair<const char*, uint64_t>> checks) {
  SimFixture f;
  auto* design = ElaborateSrc(src, f);
  EXPECT_FALSE(f.has_errors) << src;
  LowerRunAndCheck(f, design, checks);
}

TEST(UnitFunctionInitializerSim, AUnitsVariableTakesTheCallsValue) {
  ExpectWhenRun(
      "parameter W = 5;\n"
      "function automatic int f(int x);\n"
      "  return x + W;\n"
      "endfunction\n"
      "int g = f(1);\n"
      "int h = f(2) * 10;\n"
      "module top;\n"
      "  int r1, r2;\n"
      "  initial begin r1 = g; r2 = h; end\n"
      "endmodule\n",
      {{"r1", 6u}, {"r2", 70u}});
}

TEST(UnitFunctionInitializerSim, AUnitClassesDefaultConstantsTakeIt) {
  ExpectWhenRun(
      "function automatic int f(int x);\n"
      "  return x + 5;\n"
      "endfunction\n"
      "class F #(parameter B = 1, parameter A = f(B));\n"
      "  localparam L = f(B) + 1;\n"
      "endclass\n"
      "module top;\n"
      "  F d;\n"
      "  int r1, r2, r3, r4, r5;\n"
      "  initial begin\n"
      "    d = new;\n"
      "    r1 = F#()::A; r2 = F#()::L;\n"
      "    r3 = d.A; r4 = d.L;\n"
      "    r5 = F#(3)::A;\n"
      "  end\n"
      "endmodule\n",
      {{"r1", 6u}, {"r2", 7u}, {"r3", 6u}, {"r4", 7u}, {"r5", 8u}});
}

TEST(UnitFunctionInitializerSim, AUnitClassesStaticPropertyTakesIt) {
  ExpectWhenRun(
      "function automatic int f(int x);\n"
      "  return x + 5;\n"
      "endfunction\n"
      "class P;\n"
      "  static int s = f(2);\n"
      "  class I;\n"
      "    static int s = f(3);\n"
      "  endclass\n"
      "endclass\n"
      "class F #(parameter B = 4);\n"
      "  static int s = f(B);\n"
      "endclass\n"
      "module top;\n"
      "  int r1, r2, r3;\n"
      "  initial begin r1 = P::s; r2 = P::I::s; r3 = F#()::s; end\n"
      "endmodule\n",
      {{"r1", 7u}, {"r2", 8u}, {"r3", 9u}});
}

TEST(UnitFunctionInitializerSim, TheUnitsFunctionHidesAnImportedOne) {
  ExpectWhenRun(
      "package p;\n"
      "  function automatic int f(int x);\n"
      "    return x + 200;\n"
      "  endfunction\n"
      "  function automatic int k(int x);\n"
      "    return x + 300;\n"
      "  endfunction\n"
      "endpackage\n"
      "import p::*;\n"
      "function automatic int f(int x);\n"
      "  return x + 5;\n"
      "endfunction\n"
      "int g = f(1);\n"
      "int h = k(1);\n"
      "class F #(parameter B = 1, parameter A = f(B), parameter C = k(B));\n"
      "endclass\n"
      "module top;\n"
      "  int r1, r2, r3, r4;\n"
      "  initial begin r1 = g; r2 = h; r3 = F#()::A; r4 = F#()::C; end\n"
      "endmodule\n",
      {{"r1", 6u}, {"r2", 301u}, {"r3", 6u}, {"r4", 301u}});
}

TEST(UnitFunctionInitializerSim, EachUnitsItemsCallItsOwnFunction) {
  SimFixture f;
  ASSERT_NE(
      LowerUnits({"function automatic int f(int x);\n"
                  "  return x + 5;\n"
                  "endfunction\n"
                  "int g = f(1);\n"
                  "class F #(parameter B = 1, parameter A = f(B));\n"
                  "  static int s = f(2);\n"
                  "endclass\n"
                  "module top;\n"
                  "  int r1, r2, r3;\n"
                  "  child c();\n"
                  "  initial begin r1 = g; r2 = F#()::A; r3 = F#()::s; end\n"
                  "endmodule\n",
                  "function automatic int f(int x);\n"
                  "  return x + 50;\n"
                  "endfunction\n"
                  "int g = f(1);\n"
                  "class E #(parameter B = 1, parameter A = f(B));\n"
                  "  static int s = f(2);\n"
                  "endclass\n"
                  "module child;\n"
                  "  int q1, q2, q3;\n"
                  "  initial begin q1 = g; q2 = E#()::A; q3 = E#()::s; end\n"
                  "endmodule\n"},
                 f),
      nullptr);
  f.scheduler.Run();
  EXPECT_EQ(ValueOf(f, "r1"), 6u);
  EXPECT_EQ(ValueOf(f, "r2"), 6u);
  EXPECT_EQ(ValueOf(f, "r3"), 7u);
  EXPECT_EQ(ValueOf(f, "c.q1"), 51u);
  EXPECT_EQ(ValueOf(f, "c.q2"), 51u);
  EXPECT_EQ(ValueOf(f, "c.q3"), 52u);
}

TEST(UnitFunctionInitializerSim, APackagesItemsCallThePackagesFunction) {
  ExpectWhenRun(
      "function automatic int f(int x);\n"
      "  return x + 200;\n"
      "endfunction\n"
      "package p;\n"
      "  function automatic int f(int x);\n"
      "    return x + 5;\n"
      "  endfunction\n"
      "  int g = f(1);\n"
      "  class F #(parameter B = 1, parameter A = f(B));\n"
      "    localparam L = f(B) + 1;\n"
      "    static int s = f(2);\n"
      "  endclass\n"
      "endpackage\n"
      "module top;\n"
      "  int r1, r2, r3, r4;\n"
      "  initial begin\n"
      "    r1 = p::g; r2 = p::F#()::A; r3 = p::F#()::L; r4 = p::F#()::s;\n"
      "  end\n"
      "endmodule\n",
      {{"r1", 6u}, {"r2", 6u}, {"r3", 7u}, {"r4", 7u}});
}

}  // namespace
