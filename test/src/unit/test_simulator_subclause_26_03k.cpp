#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>
#include <utility>

#include "fixture_simulator.h"
#include "helpers_lowered_compilation_units.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

void ExpectWhenRun(
    std::initializer_list<std::string_view> parts,
    std::initializer_list<std::pair<const char*, uint64_t>> checks) {
  std::string src;
  for (std::string_view part : parts) src += part;
  SimFixture f;
  auto* design = ElaborateSrc(src, f);
  EXPECT_FALSE(f.has_errors) << src;
  LowerRunAndCheck(f, design, checks);
}

constexpr std::string_view kUnitClass =
    "parameter W = 5;\n"
    "class C #(parameter B = 1, parameter A = W + B);\n"
    "  localparam L = W * 2 + B;\n"
    "endclass\n";

constexpr std::string_view kModuleClass =
    "  localparam V = 3;\n"
    "  class M #(parameter B = 1, parameter A = V + B);\n"
    "    localparam L = V * 2 + B;\n"
    "  endclass\n";

TEST(ClassDefaultNameBindingSim, AUnitClassTakesTheUnitsConstant) {
  ExpectWhenRun({kUnitClass,
                 "module top;\n"
                 "  localparam W = 100;\n"
                 "  C#(3) c;\n"
                 "  C d;\n"
                 "  int r1, r2, r3, r4, r5, r6, r7;\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    d = new;\n"
                 "    r1 = C#(2)::A; r2 = C#(2)::L;\n"
                 "    r3 = c.A; r4 = c.L;\n"
                 "    r5 = d.A; r6 = d.L;\n"
                 "    r7 = W;\n"
                 "  end\n"
                 "endmodule\n"},
                {{"r1", 7u},
                 {"r2", 12u},
                 {"r3", 8u},
                 {"r4", 13u},
                 {"r5", 6u},
                 {"r6", 11u},
                 {"r7", 100u}});
}

TEST(ClassDefaultNameBindingSim, ALocalOfTheReaderHidesNoName) {
  ExpectWhenRun({kUnitClass, "module top;\n", kModuleClass,
                 "  int r1, r2, r3, r4, r5, r6;\n"
                 "  function automatic int f(int W, int V);\n"
                 "    return C#(2)::A * 1000 + M#(4)::A;\n"
                 "  endfunction\n"
                 "  task automatic t(input int W, input int V, output int o);\n"
                 "    o = C#(2)::L * 1000 + M#(4)::L;\n"
                 "  endtask\n"
                 "  initial begin\n"
                 "    automatic int W = 100;\n"
                 "    automatic int V = 50;\n"
                 "    C#(3) c;\n"
                 "    M#(5) m;\n"
                 "    c = new;\n"
                 "    m = new;\n"
                 "    r1 = c.A; r2 = c.L; r3 = m.A; r4 = m.L;\n"
                 "    r5 = f(100, 50);\n"
                 "    t(100, 50, r6);\n"
                 "  end\n"
                 "endmodule\n"},
                {{"r1", 8u},
                 {"r2", 13u},
                 {"r3", 8u},
                 {"r4", 11u},
                 {"r5", 7007u},
                 {"r6", 12010u}});
}

TEST(ClassDefaultNameBindingSim, AGenerateBlocksConstantHidesNoName) {
  ExpectWhenRun({kUnitClass, "module top;\n", kModuleClass,
                 "  int r1, r2, r3, r4, r5, r6, r7, r8;\n"
                 "  if (1) begin : g\n"
                 "    localparam W = 100;\n"
                 "    localparam V = 50;\n"
                 "    initial begin\n"
                 "      M#(5) m;\n"
                 "      M d;\n"
                 "      m = new;\n"
                 "      d = new;\n"
                 "      r1 = C#(2)::A; r2 = C#(2)::L;\n"
                 "      r3 = M#(4)::A; r4 = M#(4)::L;\n"
                 "      r5 = m.A; r6 = m.L;\n"
                 "      r7 = d.A; r8 = V;\n"
                 "    end\n"
                 "  end\n"
                 "endmodule\n"},
                {{"r1", 7u},
                 {"r2", 12u},
                 {"r3", 7u},
                 {"r4", 10u},
                 {"r5", 8u},
                 {"r6", 11u},
                 {"r7", 4u},
                 {"r8", 50u}});
}

TEST(ClassDefaultNameBindingSim, AGenerateBlocksClassTakesTheBlocksConstant) {
  ExpectWhenRun({"module top;\n"
                 "  localparam V = 3;\n"
                 "  int r1, r2, r3;\n"
                 "  if (1) begin : g\n"
                 "    localparam V = 10;\n"
                 "    class G #(parameter B = 1, parameter A = V + B);\n"
                 "      localparam L = V * 2 + B;\n"
                 "      class N #(parameter P = 1, parameter Q = V + P);\n"
                 "      endclass\n"
                 "    endclass\n"
                 "    initial begin\n"
                 "      r1 = G#(2)::A; r2 = G#(2)::L; r3 = G#(2)::N#(4)::Q;\n"
                 "    end\n"
                 "  end\n"
                 "endmodule\n"},
                {{"r1", 12u}, {"r2", 22u}, {"r3", 14u}});
}

TEST(ClassDefaultNameBindingSim, AReadingClassHidesNoName) {
  ExpectWhenRun({kUnitClass,
                 "class R #(parameter W = 100);\n"
                 "  static function int a();\n"
                 "    return C#(2)::A;\n"
                 "  endfunction\n"
                 "  static function int l();\n"
                 "    return C#(2)::L;\n"
                 "  endfunction\n"
                 "  function int made();\n"
                 "    C#(3) c = new;\n"
                 "    return c.A * 100 + c.L;\n"
                 "  endfunction\n"
                 "endclass\n"
                 "module top;\n"
                 "  R#(70) r = new;\n"
                 "  int r1, r2, r3;\n"
                 "  initial begin\n"
                 "    r1 = R#(70)::a(); r2 = R#(70)::l(); r3 = r.made();\n"
                 "  end\n"
                 "endmodule\n"},
                {{"r1", 7u}, {"r2", 12u}, {"r3", 813u}});
}

TEST(ClassDefaultNameBindingSim, AWrittenArgumentTakesTheReadersConstant) {
  ExpectWhenRun({kUnitClass,
                 "module top;\n"
                 "  localparam W = 100;\n"
                 "  int r1, r2, r3, r4;\n"
                 "  initial begin r1 = C#(W)::B; r2 = C#(W)::A; end\n"
                 "  if (1) begin : g\n"
                 "    localparam W = 40;\n"
                 "    initial begin r3 = C#(W)::A; r4 = C#(W)::L; end\n"
                 "  end\n"
                 "endmodule\n"},
                {{"r1", 100u}, {"r2", 105u}, {"r3", 45u}, {"r4", 50u}});
}

TEST(ClassDefaultNameBindingSim, APackagesClassTakesThePackagesConstant) {
  ExpectWhenRun({"package p;\n"
                 "  localparam W = 5;\n"
                 "  class C #(parameter B = 1, parameter A = W + B);\n"
                 "    localparam L = W * 2 + B;\n"
                 "  endclass\n"
                 "endpackage\n"
                 "module top;\n"
                 "  localparam W = 100;\n"
                 "  p::C#(3) c;\n"
                 "  int r1, r2, r3, r4;\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    r1 = p::C#(2)::A; r2 = p::C#(2)::L; r3 = c.A; r4 = c.L;\n"
                 "  end\n"
                 "endmodule\n"},
                {{"r1", 7u}, {"r2", 12u}, {"r3", 8u}, {"r4", 13u}});
}

TEST(ClassDefaultNameBindingSim, ANestedClassTakesItsOuterClasssConstant) {
  ExpectWhenRun({"class O #(parameter K = 1);\n"
                 "  class I #(parameter B = 1, parameter Q = K * 10 + B);\n"
                 "    localparam R = K + B;\n"
                 "  endclass\n"
                 "endclass\n"
                 "module top;\n"
                 "  localparam K = 7;\n"
                 "  int r1, r2;\n"
                 "  initial begin\n"
                 "    automatic int K = 90;\n"
                 "    r1 = O#(5)::I#(2)::Q; r2 = O#(5)::I#(2)::R;\n"
                 "  end\n"
                 "endmodule\n"},
                {{"r1", 52u}, {"r2", 7u}});
}

TEST(ClassDefaultNameBindingSim, AFunctionInADefaultIsTheUnits) {
  ExpectWhenRun({"parameter W = 5;\n"
                 "function int f(int x);\n"
                 "  return x + W;\n"
                 "endfunction\n"
                 "class F #(parameter B = 1, parameter A = f(B));\n"
                 "  localparam L = f(B) + 1;\n"
                 "endclass\n"
                 "module top;\n"
                 "  localparam W = 100;\n"
                 "  int r1, r2;\n"
                 "  function int f(int x);\n"
                 "    return x + 200;\n"
                 "  endfunction\n"
                 "  initial begin r1 = F#(2)::A; r2 = F#(2)::L; end\n"
                 "endmodule\n"},
                {{"r1", 7u}, {"r2", 8u}});
}

TEST(ClassDefaultNameBindingSim, ARealOrStringDefaultTakesTheUnitsConstant) {
  ExpectWhenRun({"parameter real R = 1.5;\n"
                 "parameter string S = \"q\";\n"
                 "class D #(parameter B = 1, parameter real X = R * B,\n"
                 "          parameter string N = S);\n"
                 "  localparam real Y = X + R;\n"
                 "endclass\n"
                 "module top;\n"
                 "  localparam real R = 9.0;\n"
                 "  localparam string S = \"z\";\n"
                 "  int r1, r2, r3;\n"
                 "  initial begin\n"
                 "    r1 = D#(2)::X == 3.0;\n"
                 "    r2 = D#(2)::N == \"q\";\n"
                 "    r3 = D#(2)::Y == 4.5;\n"
                 "  end\n"
                 "endmodule\n"},
                {{"r1", 1u}, {"r2", 1u}, {"r3", 1u}});
}

TEST(ClassDefaultNameBindingSim, AWrittenTypeIsTheReaders) {
  ExpectWhenRun(
      {"class S #(type T = int, parameter B = 1, parameter A = $bits(T) + B);\n"
       "  localparam T L = 31;\n"
       "  static function int again();\n"
       "    return S#(T, 2)::A;\n"
       "  endfunction\n"
       "endclass\n"
       "class H #(type U = int);\n"
       "  function int made();\n"
       "    S#(U, 3) s = new;\n"
       "    return s.L;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  H#(bit [2:0]) h = new;\n"
       "  int r1, r2, r3;\n"
       "  if (1) begin : g\n"
       "    localparam type U = bit [3:0];\n"
       "    initial r1 = S#(U)::L;\n"
       "  end\n"
       "  initial begin r2 = S#(byte)::again(); r3 = h.made(); end\n"
       "endmodule\n"},
      {{"r1", 15u}, {"r2", 10u}, {"r3", 7u}});
}

TEST(ClassDefaultNameBindingSim, AWrittenTypeIsTheReadersUnits) {
  SimFixture f;
  ASSERT_NE(LowerUnits({"package p;\n"
                        "  class S #(type T = int);\n"
                        "    localparam T L = 300;\n"
                        "  endclass\n"
                        "endpackage\n"
                        "typedef bit [3:0] t;\n"
                        "module top;\n"
                        "  int a;\n"
                        "  child c();\n"
                        "  initial a = p::S#(t)::L;\n"
                        "endmodule\n",
                        "typedef bit [7:0] t;\n"
                        "module child;\n"
                        "  int b;\n"
                        "  initial b = p::S#(t)::L;\n"
                        "endmodule\n"},
                       f),
            nullptr);
  f.scheduler.Run();
  EXPECT_EQ(ValueOf(f, "a"), 12u);
  EXPECT_EQ(ValueOf(f, "c.b"), 44u);
}

TEST(ClassDefaultNameBindingSim, AReadersTypeParameterHidesItsUnitsTypedef) {
  SimFixture f;
  ASSERT_NE(LowerUnits({"package p;\n"
                        "  class S #(type T = int);\n"
                        "    localparam T L = 300;\n"
                        "  endclass\n"
                        "endpackage\n"
                        "typedef bit [7:0] MT;\n"
                        "module top #(type MT = bit [4:0]);\n"
                        "  int a;\n"
                        "  child c();\n"
                        "  initial a = p::S#(MT)::L;\n"
                        "endmodule\n",
                        "module child;\n"
                        "endmodule\n"},
                       f),
            nullptr);
  f.scheduler.Run();
  EXPECT_EQ(ValueOf(f, "a"), 12u);
}

}  // namespace
