#include <gtest/gtest.h>

#include <cstddef>
#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectTaken(std::string_view declared, std::string_view run,
                 std::string_view output) {
  for (std::string_view taking :
       {"typedef p.t w; w v;",
        "class K; typedef p.t w; w v; endclass K k = new;"}) {
    const bool kInClass = taking.starts_with("class");
    std::string source("interface i; ");
    source.append(declared).append(" endinterface\nmodule sub(i p); ");
    source.append(taking).append("\n  initial begin ");
    std::string statements(run);
    for (std::size_t at = statements.find('@'); at != std::string::npos;
         at = statements.find('@'))
      statements.replace(at, 1, kInClass ? "k.v" : "v");
    source.append(statements).append(" end\nendmodule\n");
    source.append("module top; i n(); sub s(n); endmodule\n");
    SCOPED_TRACE(source);
    SimFixture f;
    EXPECT_EQ(RunCapture(source, f), output);
    EXPECT_FALSE(f.has_errors);
  }
}

constexpr std::string_view kFill = "@ = '1; $display(\"%0d\", @);";

TEST(ForwardTypeThroughPortSim, TheDefinitionAfterItIsTaken) {
  ExpectTaken("typedef t; typedef logic [6:0] t;", kFill, "127\n");
  ExpectTaken("typedef t; typedef t; typedef logic [6:0] t;", kFill, "127\n");
  ExpectTaken("typedef struct t; typedef struct {logic [6:0] a; int k;} t;",
              "@.a = '1; @.k = 5; $display(\"%0d %0d\", @.a, @.k);", "127 5\n");
  ExpectTaken("typedef enum t; typedef enum logic [2:0] {A = 1, B = 6} t;",
              "@ = @.last(); $display(\"%s %0d\", @.name(), @);", "B 6\n");
}

TEST(ForwardTypeThroughPortSim, TheDefinitionBeforeItIsTaken) {
  ExpectTaken("typedef logic [6:0] t; typedef t;", kFill, "127\n");
  ExpectTaken("typedef t; typedef logic [6:0] t; typedef t;", kFill, "127\n");
}

struct VariableAboveItsType {
  std::string_view form;
  std::string_view source;
  std::string_view output;
};

void ExpectDefinedType(std::span<const VariableAboveItsType> variables) {
  for (const VariableAboveItsType& variable : variables) {
    SCOPED_TRACE(variable.form);
    const std::string kSource(variable.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), variable.output) << kSource;
    EXPECT_FALSE(f.has_errors) << kSource;
  }
}

constexpr VariableAboveItsType kInAModule[] = {
    {"a vector",
     "module t;\n"
     "  typedef V;\n"
     "  V v = 300;\n"
     "  typedef logic [7:0] V;\n"
     "  initial #1 $display(\"%0d %0d\", $bits(v), v);\n"
     "endmodule\n",
     "8 44\n"},
    {"an enumeration",
     "module t;\n"
     "  typedef enum E;\n"
     "  E e;\n"
     "  typedef enum { E0, E1, E2 } E;\n"
     "  initial begin e = E2; #1 $display(\"%s %0d\", e.name(), e); end\n"
     "endmodule\n",
     "E2 2\n"},
    {"a packed structure",
     "module t;\n"
     "  typedef struct K;\n"
     "  K s;\n"
     "  typedef struct packed { logic [3:0] a, b; } K;\n"
     "  initial begin\n"
     "    s = 8'hab;\n"
     "    #1 $display(\"%h %h %0d\", s.a, s.b, $bits(s));\n"
     "  end\n"
     "endmodule\n",
     "a b 8\n"},
    {"an unpacked union",
     "module t;\n"
     "  typedef union U;\n"
     "  U u;\n"
     "  typedef union { int i; byte b; } U;\n"
     "  initial begin u.i = 9; #1 $display(\"%0d\", u.i); end\n"
     "endmodule\n",
     "9\n"},
    {"an unpacked structure",
     "module t;\n"
     "  typedef struct R;\n"
     "  R y;\n"
     "  typedef struct { int q; } R;\n"
     "  initial begin y.q = 5; #1 $display(\"%0d\", y.q); end\n"
     "endmodule\n",
     "5\n"},
    {"a real",
     "module t;\n"
     "  typedef real_t;\n"
     "  real_t r = 1.5;\n"
     "  typedef real real_t;\n"
     "  initial #1 $display(\"%f\", r);\n"
     "endmodule\n",
     "1.500000\n"},
    {"an array written by element",
     "module t;\n"
     "  typedef A;\n"
     "  A a;\n"
     "  typedef int A [2];\n"
     "  initial begin a[1] = 6; #1 $display(\"%0d %0d\", a[1], $size(a)); end\n"
     "endmodule\n",
     "6 2\n"},
    {"an array with an initial value",
     "module t;\n"
     "  typedef A;\n"
     "  A a = '{5, 6};\n"
     "  typedef int A [2];\n"
     "  initial #1 $display(\"%0d %0d %0d\", a[0], a[1], $bits(a));\n"
     "endmodule\n",
     "5 6 64\n"},
};

TEST(VariableAboveItsTypesDefinitionSim, DISABLED_HasThatTypeInAModule) {
  ExpectDefinedType(kInAModule);
}

constexpr VariableAboveItsType kInABlock[] = {
    {"a generate block",
     "module t;\n"
     "  if (1) begin : g\n"
     "    typedef struct Q;\n"
     "    Q z;\n"
     "    typedef struct { int q; } Q;\n"
     "    initial begin z.q = 7; #1 $display(\"%0d\", z.q); end\n"
     "  end\n"
     "endmodule\n",
     "7\n"},
    {"a procedural block",
     "module t;\n"
     "  initial begin\n"
     "    typedef struct L;\n"
     "    L l;\n"
     "    typedef struct { int q; } L;\n"
     "    l.q = 8;\n"
     "    #1 $display(\"%0d\", l.q);\n"
     "  end\n"
     "endmodule\n",
     "8\n"},
};

TEST(VariableAboveItsTypesDefinitionSim, DISABLED_HasThatTypeInABlock) {
  ExpectDefinedType(kInABlock);
}

constexpr VariableAboveItsType kInAPackage[] = {
    {"a package, beside a variable below the definition in a module",
     "package p;\n"
     "  typedef struct P;\n"
     "  P k;\n"
     "  typedef struct { int q; } P;\n"
     "endpackage\n"
     "module t;\n"
     "  typedef struct N;\n"
     "  typedef struct { int q; } N;\n"
     "  N after;\n"
     "  initial begin\n"
     "    p::k.q = 3;\n"
     "    after.q = 4;\n"
     "    #1 $display(\"%0d %0d\", p::k.q, after.q);\n"
     "  end\n"
     "endmodule\n",
     "3 4\n"},
};

TEST(VariableAboveItsTypesDefinitionSim, HasThatTypeInAPackage) {
  ExpectDefinedType(kInAPackage);
}

}  // namespace
