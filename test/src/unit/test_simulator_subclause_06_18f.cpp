#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct EnumerationDesign {
  std::string_view source;
  std::string_view output;
};

void ExpectOutputs(std::span<const EnumerationDesign> designs) {
  for (const EnumerationDesign& design : designs) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string(design.source), f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(InterfaceEnumerationSim, TheModulesOwnNameKeepsItsValue) {
  constexpr EnumerationDesign kDesigns[] = {
      {"interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
       "module sub(i p); localparam int A = 40; typedef p.t t; t v;\n"
       "  initial begin v = v.last(); $display(\"%s %0d %0d\", v.name(), v, A);"
       " end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "B 6 40\n"},
      {"interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
       "module sub(i p); typedef p.t t; t v; localparam int A = 40;\n"
       "  initial begin v = v.last(); $display(\"%s %0d %0d\", v.name(), v, A);"
       " end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "B 6 40\n"},
      {"interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
       "module sub(i p); logic [7:0] A; typedef p.t t; t v;\n"
       "  initial begin A = 200; v = v.first();\n"
       "    $display(\"%s %0d %0d\", v.name(), v, A); end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "A 1 200\n"},
      {"interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
       "module sub(i p); typedef p.t t; t v; wire [7:0] B; assign B = 77;\n"
       "  initial begin v = v.last();\n"
       "    #1 $display(\"%s %0d %0d\", v.name(), v, B); end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "B 6 77\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(InterfaceEnumerationSim, TwoTypedefsOfOneEnumerationAreOneType) {
  constexpr EnumerationDesign kDesigns[] = {
      {"interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
       "module sub(i p); typedef p.t t; typedef p.t u; t v; u w;\n"
       "  initial begin v = v.last(); w = v;\n"
       "    $display(\"%s %0d %0d\", w.name(), w, type(t) == type(u)); end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "B 6 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(InterfaceEnumerationSim, TwoInterfacesMayNameAConstantAlike) {
  constexpr EnumerationDesign kDesigns[] = {
      {"interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
       "interface j; typedef enum logic [3:0] {A = 9, C = 3} t; endinterface\n"
       "module sub(i p, j q); typedef p.t t; typedef q.t u; t v; u w;\n"
       "  initial begin v = v.first(); w = w.first();\n"
       "    $display(\"%s %0d %s %0d\", v.name(), v, w.name(), w);\n"
       "    v = v.next(); w = w.next();\n"
       "    $display(\"%s %0d %s %0d\", v.name(), v, w.name(), w); end\n"
       "endmodule\n"
       "module top; i n(); j m(); sub s(n, m); endmodule\n",
       "A 1 A 9\nB 6 C 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(InterfaceEnumerationSim, AStructuresMemberDeclaresNoConstantEither) {
  constexpr EnumerationDesign kDesigns[] = {
      {"interface i;\n"
       "  typedef struct { enum logic [2:0] {A = 1, B = 6} m; int k; } t;\n"
       "endinterface\n"
       "module sub(i p); localparam int A = 40; typedef p.t t; t v;\n"
       "  initial begin v.k = 7; $display(\"%0d %0d %0d\", v.k, A,\n"
       "    $bits(v.m)); end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "7 40 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(InterfaceEnumerationSim, AGenerateBlocksTypedefDeclaresNoConstant) {
  constexpr EnumerationDesign kDesigns[] = {
      {"interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
       "module sub(i p); localparam int A = 40;\n"
       "  if (1) begin : g\n"
       "    typedef p.t t; t v;\n"
       "    initial begin v = v.last(); $display(\"%s %0d\", v.name(), A); "
       "end\n"
       "  end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "B 40\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(InterfaceEnumerationSim, TheVariableKeepsEveryMethod) {
  constexpr EnumerationDesign kDesigns[] = {
      {"interface i;\n"
       "  typedef enum logic [2:0] {A = 1, B = 6, C = 3} t;\n"
       "endinterface\n"
       "module sub(i p); typedef p.t t; t v;\n"
       "  initial begin v = v.first(); $write(\"%s %0d \", v.name(), "
       "v.num());\n"
       "    v = v.next(); $write(\"%s \", v.name());\n"
       "    v = v.last(); $write(\"%s \", v.name());\n"
       "    v = v.prev(); $display(\"%s %0d\", v.name(), v); end\n"
       "endmodule\n"
       "module top; i n(); sub s(n); endmodule\n",
       "A 3 B C B 6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(InterfaceEnumerationSim, EveryInstanceTakesTheEnumerationAlike) {
  constexpr EnumerationDesign kDesigns[] = {
      {"interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
       "module sub #(int D = 0) (i p); localparam int A = 40 + D;\n"
       "  typedef p.t t; t v;\n"
       "  initial begin #D v = v.last();\n"
       "    $display(\"%s %0d %0d\", v.name(), v, A); end\n"
       "endmodule\n"
       "module top; i n(); sub #(1) s(n); sub #(2) r(n); endmodule\n",
       "B 6 41\nB 6 42\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
