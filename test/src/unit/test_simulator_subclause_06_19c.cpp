#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kChildren =
    "module m #(type T = int) (); T x; endmodule\n"
    "interface i #(type T = int) (); T x; endinterface\n"
    "program p #(type T = int) (); T x; endprogram\n";

std::string Printed(std::string_view design) {
  std::string text(kChildren);
  text.append(design);
  SCOPED_TRACE(text);
  SimFixture f;
  return RunCapture(text, f);
}

TEST(OverrideEnumerationSim, ModuleInstanceDeclaresItsConstantsInItsParent) {
  EXPECT_EQ(Printed("module top;\n"
                    "  m #(enum {A, B}) u();\n"
                    "  m #(.T(enum {C, D = 5})) v1(), v2();\n"
                    "  int y = B;\n"
                    "  initial $display(\"%0d %0d\", y, D);\n"
                    "endmodule\n"),
            "1 5\n");
}

TEST(OverrideEnumerationSim, InterfaceAndProgramInstancesDeclareTheirs) {
  EXPECT_EQ(Printed("module top;\n"
                    "  i #(enum logic [1:0] {E = 2, F}) w();\n"
                    "  p #(.T(enum {G = 7, H})) z();\n"
                    "  initial $display(\"%0d %0d %0d\", F, H, $bits(w.x));\n"
                    "endmodule\n"),
            "3 8 2\n");
}

TEST(OverrideEnumerationSim, InstanceInAnInterfaceDeclaresInTheInterface) {
  EXPECT_EQ(Printed("interface j;\n"
                    "  i #(enum {A, B = 4}) w();\n"
                    "  int y = B;\n"
                    "endinterface\n"
                    "module top;\n"
                    "  j k();\n"
                    "  initial #1 $display(\"%0d\", k.y);\n"
                    "endmodule\n"),
            "4\n");
}

TEST(OverrideEnumerationSim, InstanceInAGenerateBlockDeclaresInTheBlock) {
  EXPECT_EQ(Printed("module top;\n"
                    "  if (1) begin : g\n"
                    "    m #(enum {A, B = 6}) u();\n"
                    "    initial $display(\"%0d\", B);\n"
                    "  end\n"
                    "  for (genvar n = 0; n < 2; n++) begin : l\n"
                    "    m #(.T(enum {C = 8, D})) u();\n"
                    "    initial #1 $display(\"%0d\", D + n);\n"
                    "  end\n"
                    "endmodule\n"),
            "6\n9\n10\n");
}

struct Place {
  std::string_view open;
  std::string_view close;
};

constexpr Place kDeclarationPlaces[] = {
    {"module top;\n", "endmodule\n"},
    {"interface j;\n", "endinterface\nmodule top; j u(); endmodule\n"},
    {"program q;\n", "endprogram\nmodule top; q u(); endmodule\n"},
    {"module top;\nif (1) begin : g\n", "end\nendmodule\n"},
    {"module top;\nfor (genvar n = 0; n < 1; n++) begin : l\n",
     "end\nendmodule\n"},
};

TEST(SpecializationEnumerationSim, ArgumentDeclaresItsConstantsInEachPlace) {
  for (const Place& place : kDeclarationPlaces) {
    std::string design = "class X #(type T = int); T v; endclass\n";
    design.append(place.open)
        .append(
            "  X #(enum {A, B}) k = new;\n"
            "  X #(.T(enum {C, D = 5})) h = new, g = new;\n"
            "  typedef X #(enum logic [1:0] {E = 2, F}) x_t;\n"
            "  x_t s = new;\n"
            "  x_t r = new;\n"
            "  initial begin\n"
            "    k.v = B;\n"
            "    $display(\"%0d %0d %0d %0d\", k.v, D, F, $bits(s.v));\n"
            "  end\n")
        .append(place.close);
    EXPECT_EQ(Printed(design), "1 5 3 2\n");
  }
}

TEST(InitializerOperandEnumerationSim, OperandDeclaresItsConstantsInEachPlace) {
  for (const Place& place : kDeclarationPlaces) {
    std::string design(place.open);
    design
        .append(
            "  int w = $bits(enum {A, B}), v = $bits(enum {C, D = 5});\n"
            "  int y = B;\n"
            "  int u = $bits(type(enum logic [1:0] {E = 2, F}));\n"
            "  localparam int P = $bits(enum {G, H = 7});\n"
            "  wire integer z = $bits(enum {I = 3, J});\n"
            "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\",\n"
            "                      w, y, v, D, u, F, P + H, z, J);\n")
        .append(place.close);
    EXPECT_EQ(Printed(design), "32 1 32 5 2 3 39 32 4\n");
  }
}

TEST(TypeReferenceEnumerationSim, DeclarationDeclaresItsConstantsInEachPlace) {
  for (const Place& place : kDeclarationPlaces) {
    std::string design(place.open);
    design
        .append(
            "  var type(enum {A, B}) e = B, g;\n"
            "  var type(enum logic [1:0] {C = 2, D}) f;\n"
            "  initial #1 $display(\"%0d %0d %0d %0d %0d\",\n"
            "                      e, $bits(e), $bits(f), D, g);\n")
        .append(place.close);
    EXPECT_EQ(Printed(design), "1 32 2 3 0\n");
  }
}

TEST(StatementOperandEnumerationSim, OperandDeclaresItsConstantsInEachPlace) {
  for (const Place& place : kDeclarationPlaces) {
    std::string design(place.open);
    design
        .append(
            "  int w, k, v, u;\n"
            "  assign w = $bits(enum {A, B}), k = $bits(enum {G, H = 7});\n"
            "  int y = B;\n"
            "  initial v = $bits(enum {C, D = 5});\n"
            "  initial if (1) u = $bits(type(enum logic [1:0] {E = 2, F}));\n"
            "  initial #1 $display(\"%0d %0d %0d %0d %0d %0d %0d\",\n"
            "                      w, y, v, D, u, F, k + H);\n")
        .append(place.close);
    EXPECT_EQ(Printed(design), "32 1 32 5 2 3 39\n");
  }
}

TEST(StatementOperandEnumerationSim, AlwaysStatementDeclaresInItsScope) {
  for (const Place& place : kDeclarationPlaces) {
    if (place.open.starts_with("program")) continue;
    std::string design(place.open);
    design
        .append(
            "  int x;\n"
            "  always_comb x = $bits(enum logic [3:0] {I = 9, J});\n"
            "  initial #1 $display(\"%0d %0d\", x, J);\n")
        .append(place.close);
    EXPECT_EQ(Printed(design), "4 10\n");
  }
}

constexpr std::string_view kHoldingStructures[] = {
    "struct { enum { A = 3, B } k; int n; } s;\n",
    "struct packed { enum bit [3:0] { A = 3, B } k; bit [3:0] n; } s;\n",
    "union { enum { A = 3, B } k; int n; } s;\n",
    "struct { struct { enum { A = 3, B } j; } in; int k; } s;\n",
    "typedef struct { enum { A = 3, B } k; int n; } s_t;\ns_t s;\n",
};

constexpr Place kSubroutinePlaces[] = {
    {"module top;\ninitial begin\n", "end\nendmodule\n"},
    {"module top;\ninitial begin\nint n;\nn = 1;\nbegin\n",
     "end\nend\nendmodule\n"},
    {"module top;\ntask show();\n", "endtask\ninitial show();\nendmodule\n"},
    {"module top;\nfunction automatic void show();\n",
     "endfunction\ninitial show();\nendmodule\n"},
    {"function automatic void show();\n",
     "endfunction\nmodule top;\ninitial show();\nendmodule\n"},
    {"package p;\nfunction automatic void show();\n",
     "endfunction\nendpackage\nmodule top;\ninitial p::show();\nendmodule\n"},
    {"class C;\nstatic function void show();\n",
     "endfunction\nendclass\nmodule top;\ninitial C::show();\nendmodule\n"},
};

TEST(StructureEnumerationSim, MemberDeclaresItsConstantsInEachProcedure) {
  for (const Place& place : kSubroutinePlaces) {
    for (std::string_view structure : kHoldingStructures) {
      std::string design(place.open);
      design.append(structure)
          .append(
              "s.k = B;\n"
              "$display(\"%0d %0d %0d %s\", s.k, A, B, B.name());\n")
          .append(place.close);
      EXPECT_EQ(Printed(design), "4 3 4 B\n");
    }
  }
}

TEST(StructureEnumerationSim, MemberDeclaresTheConstantsARangeGenerates) {
  EXPECT_EQ(Printed("module top;\n"
                    "  initial begin\n"
                    "    struct { enum { Z, L[2] = 5 } k; } s;\n"
                    "    s.k = L1;\n"
                    "    $display(\"%0d %0d %0d\", Z, L0, s.k);\n"
                    "  end\n"
                    "endmodule\n"),
            "0 5 6\n");
}

TEST(StructureEnumerationSim, BlocksConstantHidesTheModulesUntilItsEnd) {
  EXPECT_EQ(Printed("module top;\n"
                    "  localparam int B = 9;\n"
                    "  initial begin\n"
                    "    begin\n"
                    "      struct { enum { A = 3, B } k; } s;\n"
                    "      $display(\"%0d\", B);\n"
                    "    end\n"
                    "    $display(\"%0d\", B);\n"
                    "  end\n"
                    "endmodule\n"),
            "4\n9\n");
}

TEST(StructureEnumerationSim, MemberReferringToAnEnumerationDeclaresNothing) {
  EXPECT_EQ(Printed("enum { A = 3, B } e;\n"
                    "module top;\n"
                    "  localparam int B = 9;\n"
                    "  initial begin\n"
                    "    struct { type($unit::e) k; } s;\n"
                    "    $display(\"%0d\", B);\n"
                    "  end\n"
                    "endmodule\n"),
            "9\n");
}

TEST(StructureEnumerationSim, MemberDeclaresItsConstantsInAClass) {
  for (std::string_view structure : kHoldingStructures) {
    std::string design("class C;\n");
    design.append(structure).append(
        "function int get(); return B; endfunction\n"
        "static function int first(); return A; endfunction\n"
        "endclass\n"
        "module top;\n"
        "  C c = new;\n"
        "  initial $display(\"%0d %0d %0d\", c.get(), C::first(), C::B);\n"
        "endmodule\n");
    EXPECT_EQ(Printed(design), "4 3 4\n");
  }
}

TEST(BlockEnumerationBeforeProcessesSim,
     APackageVariableInitializerRunsAFunctionDeclaringOne) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  function automatic int pick();\n"
                       "    enum {A = 5, B, C} e;\n"
                       "    e = C;\n"
                       "    return e;\n"
                       "  endfunction\n"
                       "  int v = pick();\n"
                       "endpackage\n"
                       "module top;\n"
                       "  initial $display(\"%0d %0d\", pk::v, pk::pick());\n"
                       "endmodule\n",
                       f),
            "7 7\n");
}

TEST(BlockEnumerationBeforeProcessesSim,
     APackageVariableInitializerRunsAFunctionWithABlockTypedef) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  function automatic int pick();\n"
                       "    typedef enum {X = 3, Y} t_e;\n"
                       "    t_e e = Y;\n"
                       "    return e;\n"
                       "  endfunction\n"
                       "  int v = pick();\n"
                       "endpackage\n"
                       "module top;\n"
                       "  initial $display(\"%0d\", pk::v);\n"
                       "endmodule\n",
                       f),
            "4\n");
}

TEST(BlockEnumerationBeforeProcessesSim,
     APackageVariableInitializerRunsAFunctionWithAStructureMember) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package pk;\n"
                 "  function automatic int pick();\n"
                 "    struct packed {enum logic [2:0] {P = 1, Q, R} k;} s;\n"
                 "    s.k = R;\n"
                 "    return s.k;\n"
                 "  endfunction\n"
                 "  int v = pick();\n"
                 "endpackage\n"
                 "module top;\n"
                 "  initial $display(\"%0d\", pk::v);\n"
                 "endmodule\n",
                 f),
      "3\n");
}

TEST(BlockEnumerationBeforeProcessesSim,
     AUnitVariableInitializerRunsAUnitFunctionDeclaringOne) {
  SimFixture f;
  EXPECT_EQ(RunCapture("function automatic int pick();\n"
                       "  enum {U = 10, V} e;\n"
                       "  e = V;\n"
                       "  return e;\n"
                       "endfunction\n"
                       "int uv = pick();\n"
                       "module top;\n"
                       "  initial $display(\"%0d\", uv);\n"
                       "endmodule\n",
                       f),
            "11\n");
}

TEST(BlockEnumerationBeforeProcessesSim,
     APackageClassStaticPropertyInitializerRunsAStaticMethodDeclaringOne) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  class K;\n"
                       "    static function int make();\n"
                       "      enum {M = 8, N} e;\n"
                       "      e = N;\n"
                       "      return e;\n"
                       "    endfunction\n"
                       "    static int s = make();\n"
                       "  endclass\n"
                       "endpackage\n"
                       "module top;\n"
                       "  initial $display(\"%0d\", pk::K::s);\n"
                       "endmodule\n",
                       f),
            "9\n");
}

TEST(EnumerationBaseSim, DISABLED_ATypedefOfAScopedTypeIsABase) {
  struct Design {
    const char* source;
    const char* output;
  };
  const Design kDesigns[] = {
      {"typedef logic signed [4:0] t;\n"
       "module top;\n"
       "  typedef $unit::t w;\n"
       "  typedef enum w {A = -1, B} e;\n"
       "  e v;\n"
       "  initial begin\n"
       "    v = A;\n"
       "    $display(\"%0d %0d\", v, $bits(v));\n"
       "  end\n"
       "endmodule\n",
       "-1 5\n"},
      {"package p; typedef logic signed [4:0] t; endpackage\n"
       "module top;\n"
       "  typedef p::t w;\n"
       "  typedef enum w {A = -1, B} e;\n"
       "  e v;\n"
       "  initial begin\n"
       "    v = A;\n"
       "    $display(\"%0d %0d\", v, $bits(v));\n"
       "  end\n"
       "endmodule\n",
       "-1 5\n"},
  };
  for (const Design& design : kDesigns) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

}  // namespace
