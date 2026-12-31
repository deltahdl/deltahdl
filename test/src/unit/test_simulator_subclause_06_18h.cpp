#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct ClassUse {
  std::string_view type;
  std::string_view members;
  std::string_view run;
  std::string_view output;
};

void ExpectRuns(const std::string& source, std::string_view output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

std::string DesignOf(const ClassUse& use) {
  std::string source("interface i; ");
  source.append(use.type).append(
      " endinterface\nmodule sub(i p);\n  class K; ");
  source.append(use.members)
      .append(" endclass\n  K k = new;\n  initial begin ");
  source.append(use.run).append(" end\nendmodule\n");
  source.append("module top; i n(); sub s(n); endmodule\n");
  return source;
}

void ExpectUses(std::span<const ClassUse> uses) {
  for (const ClassUse& use : uses) ExpectRuns(DesignOf(use), use.output);
}

constexpr std::string_view kFive = "typedef logic [4:0] t;";

TEST(ClassInterfaceTypedefSim, AMemberOfTheTypeHasTheInterfacesWidth) {
  constexpr ClassUse kUses[] = {
      {kFive, "typedef p.t t; t v;", "k.v = '1; $display(\"%0d\", k.v);",
       "31\n"},
      {kFive, "typedef p.t t; static t v;",
       "K::v = '1; $display(\"%0d\", K::v);", "31\n"},
      {kFive,
       "typedef p.t t; function int f(); t v; v = '1; return v;"
       " endfunction",
       "$display(\"%0d\", k.f());", "31\n"},
      {kFive, "typedef p.t t; function int f(t v); return v; endfunction",
       "$display(\"%0d\", k.f(8'hFF));", "31\n"},
      {kFive, "typedef p.t t; function t f(); return '1; endfunction",
       "$display(\"%0d\", k.f());", "31\n"},
      {kFive, "typedef p.t t; function int f(); return $bits(t); endfunction",
       "$display(\"%0d\", k.f());", "5\n"},
      {kFive, "typedef p.t t; function int f(); return t'(8'hFF); endfunction",
       "$display(\"%0d\", k.f());", "31\n"},
      {kFive, "typedef p.t u; u v;",
       "k.v = '1; $display(\"%0d %0d\", k.v, $bits(k.v));", "31 5\n"},
  };
  ExpectUses(kUses);
}

TEST(ClassInterfaceTypedefSim, ANestedClassSeesTheTypeAndTakesItsOwn) {
  constexpr ClassUse kUses[] = {
      {kFive, "typedef p.t t; class N; t v; endclass N n = new;",
       "k.n.v = '1; $display(\"%0d\", k.n.v);", "31\n"},
      {kFive, "class N; typedef p.t t; t v; endclass N n = new;",
       "k.n.v = '1; $display(\"%0d\", k.n.v);", "31\n"},
  };
  ExpectUses(kUses);
}

TEST(ClassInterfaceTypedefSim, EveryKindOfTypeIsTaken) {
  constexpr ClassUse kUses[] = {
      {"typedef logic [4:0] t [2];", "typedef p.t t; t v;",
       "k.v[1] = '1; $display(\"%0d\", k.v[1]);", "31\n"},
      {"typedef struct {int a; logic [4:0] b;} t;", "typedef p.t t; t v;",
       "k.v.a = 9; k.v.b = '1; $display(\"%0d %0d\", k.v.a, k.v.b);", "9 31\n"},
      {"typedef enum logic [2:0] {A = 1, B = 6} t;", "typedef p.t t; t v;",
       "k.v = k.v.last(); $display(\"%s %0d\", k.v.name(), k.v);", "B 6\n"},
      {"class C; int x = 7; endclass typedef C t;", "typedef p.t t; t v = new;",
       "$display(\"%0d\", k.v.x);", "7\n"},
      {"typedef string t;", "typedef p.t t; t v;",
       "k.v = \"abc\"; $display(\"%s\", k.v);", "abc\n"},
      {"typedef real t;", "typedef p.t t; t v;",
       "k.v = 1.5; $display(\"%0.2f\", k.v);", "1.50\n"},
      {"typedef logic [6:0] u; typedef u t;", "typedef p.t t; t v;",
       "k.v = '1; $display(\"%0d\", k.v);", "127\n"},
      {"typedef logic [6:0] u; typedef u t;", "typedef p.t u; u v;",
       "k.v = '1; $display(\"%0d\", k.v);", "127\n"},
  };
  ExpectUses(kUses);
}

TEST(ClassInterfaceTypedefSim, TheTypeIsNamedThroughTheClass) {
  ExpectRuns(
      "interface i; typedef logic [4:0] t; endinterface\n"
      "module sub(i p); class K; typedef p.t t; endclass\n"
      "  K::t v;\n"
      "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(K::t)); end\n"
      "endmodule\n"
      "module top; i n(); sub s(n); endmodule\n",
      "31 5\n");
  ExpectRuns(
      "interface i; typedef logic [4:0] t; endinterface\n"
      "module sub(i p);\n"
      "  class K #(int W = 1); typedef p.t t; t v; endclass\n"
      "  K #(2)::t v; K #(2) k = new;\n"
      "  initial begin v = '1; k.v = '1; $display(\"%0d %0d\", v, k.v); end\n"
      "endmodule\n"
      "module top; i n(); sub s(n); endmodule\n",
      "31 31\n");
}

TEST(ClassInterfaceTypedefSim, TheEnumerationsConstantsStayInTheInterface) {
  ExpectRuns(
      "interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
      "module sub(i p); localparam int A = 40;\n"
      "  class K; typedef p.t t; t v; function int f(); return A; endfunction\n"
      "  endclass\n"
      "  K k = new;\n"
      "  initial $display(\"%0d %0d\", A, k.f());\n"
      "endmodule\n"
      "module top; i n(); sub s(n); endmodule\n",
      "40 40\n");
}

TEST(ClassInterfaceTypedefSim, EveryInstanceOfTheModuleTakesTheType) {
  ExpectRuns(
      "interface i; typedef logic [4:0] t; endinterface\n"
      "module sub #(int D = 0) (i p);\n"
      "  class K; typedef p.t t; t v; endclass\n"
      "  K k = new;\n"
      "  initial begin #D k.v = '1; $display(\"%0d %0d\", D, k.v); end\n"
      "endmodule\n"
      "module top; i n(); i m(); sub #(1) s(n); sub #(2) r(m); endmodule\n",
      "1 31\n2 31\n");
}

TEST(ClassInterfaceTypedefSim, AGenerateBlocksClassTakesTheType) {
  ExpectRuns(
      "interface i; typedef logic [4:0] t; endinterface\n"
      "module sub(i p);\n"
      "  if (1) begin : g\n"
      "    class K; typedef p.t t; t v; endclass\n"
      "    K k = new;\n"
      "    initial begin k.v = '1; $display(\"%0d\", k.v); end\n"
      "  end\n"
      "endmodule\n"
      "module top; i n(); sub s(n); endmodule\n",
      "31\n");
}

TEST(ClassInterfaceTypedefSim, AProgramsAndAnInterfacesClassTakeTheType) {
  ExpectRuns(
      "interface i; typedef logic [4:0] t; endinterface\n"
      "program sub(i p); class K; typedef p.t t; t v; endclass\n"
      "  initial begin automatic K k = new; k.v = '1;\n"
      "    $display(\"%0d\", k.v); end\n"
      "endprogram\n"
      "module top; i n(); sub s(n); endmodule\n",
      "31\n");
  ExpectRuns(
      "interface i; typedef logic [4:0] t; endinterface\n"
      "interface sub(i p); class K; typedef p.t t; t v; endclass\n"
      "  K k = new;\n"
      "  initial begin k.v = '1; $display(\"%0d\", k.v); end\n"
      "endinterface\n"
      "module top; i n(); sub s(n); endmodule\n",
      "31\n");
}

TEST(ClassInterfaceTypedefSim, AGenericInterfacePortsTypeIsTaken) {
  ExpectRuns(
      "interface i; typedef logic [4:0] t; endinterface\n"
      "module sub(interface p); class K; typedef p.t t; t v; endclass\n"
      "  K k = new;\n"
      "  initial begin k.v = '1; $display(\"%0d\", k.v); end\n"
      "endmodule\n"
      "module top; i n(); sub s(n); endmodule\n",
      "31\n");
}

TEST(ClassInterfaceTypedefSim, AnArrayPropertyHasEveryElementOfTheType) {
  ExpectRuns(R"(interface i; typedef int t [4]; endinterface
module sub(i p);
  class K; typedef p.t t; t v; endclass
  initial begin automatic K k = new; k.v[1] = 7; k.v[2] = 9;
    $display("%0d %0d %0d", k.v[1], k.v[2], $size(k.v)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
             "7 9 4\n");
}

TEST(ClassInterfaceTypedefSim, NewMakesAnObjectOfTheInterfacesClass) {
  ExpectRuns(R"(interface i; class C; int x; endclass typedef C t; endinterface
module sub(i p);
  class K; typedef p.t t; t v; endclass
  initial begin automatic K k = new; k.v = new; k.v.x = 12;
    $display("%0d", k.v.x); end
endmodule
module top; i n(); sub s(n); endmodule
)",
             "12\n");
}

TEST(ClassInterfaceTypedefSim,
     DISABLED_EachInstanceTakesTheTypeOfItsOwnInterface) {
  ExpectRuns(R"(interface i; typedef logic [4:0] t; endinterface
interface j; typedef logic [8:0] t; endinterface
module sub #(int D = 0)(interface p);
  class K; typedef p.t w; w v; endclass
  initial #D begin automatic K k = new; k.v = '1;
    $display("%0d %0d", k.v, $bits(K::w)); end
endmodule
module top; i a(); j b(); sub #(1) s(.p(a)); sub #(2) u(.p(b)); endmodule
)",
             "31 5\n511 9\n");
}

TEST(ClassInterfaceTypedefSim, DISABLED_EachInterfacesParameterSizesTheType) {
  ExpectRuns(R"(interface i #(int W = 1); typedef logic [W-1:0] t; endinterface
module sub #(int D = 0)(interface p);
  class K; typedef p.t t; t v; endclass
  initial #D begin automatic K k = new; k.v = '1; $display("%0d", k.v); end
endmodule
module top; i #(3) a(); i #(6) b();
  sub #(1) s(.p(a)); sub #(2) u(.p(b)); endmodule
)",
             "7\n63\n");
}

}  // namespace
