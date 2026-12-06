#include <gtest/gtest.h>

#include <iostream>
#include <sstream>
#include <streambuf>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_array_return.h"

using namespace delta;

namespace {

constexpr ReturnedArrayKind kKinds[] = {
    {"q", "[$]", "'{5, 6, 7}",
     "{N}.push_back(5); {N}.push_back(6); {N}.push_back(7);",
     "{C}.size(), {C}[1]", "3 6 '{5, 6, 7}"},
    {"d", "[]", "'{5, 6, 7}",
     "{N} = new[3]; {N}[0] = 5; {N}[1] = 6; {N}[2] = 7;", "{C}.size(), {C}[1]",
     "3 6 '{5, 6, 7}"},
    {"f", "[3]", "'{5, 6, 7}", "{N}[0] = 5; {N}[1] = 6; {N}[2] = 7;",
     "{C}[1], {C}[2]", "6 7 '{5, 6, 7}"},
};

std::string Typedefs() { return ReturnTypedefs(kKinds); }

std::string Functions(std::string_view qualifier, std::string_view lifetime) {
  return ReturnFunctions(kKinds, qualifier, lifetime);
}

std::string Variables() { return ReturnVariables(kKinds); }

std::string Reads(std::string_view call_scope) {
  return ReturnReads(kKinds, call_scope);
}

void ExpectEveryArrayReturned(const std::string& src) {
  ExpectEveryKindReturned(kKinds, src);
}

TEST(ArrayReturnPlacesSim, APackageFunctionReturnsItsArray) {
  ExpectEveryArrayReturned(
      "package p;\n" + Typedefs() + Functions("", "automatic ") +
      "endpackage\n"
      "module m;\n" +
      Variables() + "  initial begin\n" + Reads("p::") + "  end\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, ACompilationUnitFunctionReturnsItsArray) {
  ExpectEveryArrayReturned(Typedefs() + Functions("", "automatic ") +
                           "module m;\n" + Variables() + "  initial begin\n" +
                           Reads("") + "  end\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, AnInterfaceFunctionReturnsItsArray) {
  ExpectEveryArrayReturned("interface ifc;\n" + Typedefs() +
                           Functions("", "automatic ") + Variables() +
                           "  initial begin\n" + Reads("") +
                           "  end\nendinterface\n"
                           "module m;\n  ifc u();\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, AProgramFunctionReturnsItsArray) {
  ExpectEveryArrayReturned("program prg;\n" + Typedefs() +
                           Functions("", "automatic ") + Variables() +
                           "  initial begin\n" + Reads("") +
                           "  end\nendprogram\n"
                           "module m;\n  prg r();\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, AStaticClassMethodReturnsItsArray) {
  ExpectEveryArrayReturned(
      "class C;\n" + Typedefs() + Functions("static ", "") +
      "endclass\n"
      "module m;\n" +
      Variables() + "  initial begin\n" + Reads("C::") + "  end\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, AClassMethodReturnsItsArray) {
  ExpectEveryArrayReturned("class C;\n" + Typedefs() + Functions("", "") +
                           "endclass\n"
                           "module m;\n  C c = new;\n" +
                           Variables() + "  initial begin\n" + Reads("c.") +
                           "  end\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, AClassInAPackageOrAModuleReturnsItsArray) {
  const std::string kClass =
      "class PC;\n" + Typedefs() + Functions("static ", "") + "endclass\n";
  const std::string kInstanceClass =
      "class PC;\n" + Typedefs() + Functions("", "") + "endclass\n";
  ExpectEveryArrayReturned("package p;\n" + kClass +
                           "endpackage\n"
                           "module m;\n" +
                           Variables() + "  initial begin\n" +
                           Reads("p::PC::") + "  end\nendmodule\n");
  ExpectEveryArrayReturned("package p;\n" + kInstanceClass +
                           "endpackage\n"
                           "module m;\n  p::PC c = new;\n" +
                           Variables() + "  initial begin\n" + Reads("c.") +
                           "  end\nendmodule\n");
  ExpectEveryArrayReturned("module m;\n" + kClass + Variables() +
                           "  initial begin\n" + Reads("PC::") +
                           "  end\nendmodule\n");
  ExpectEveryArrayReturned("module m;\n" + kInstanceClass + "  PC c = new;\n" +
                           Variables() + "  initial begin\n" + Reads("c.") +
                           "  end\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, ANestedOrDerivedClassReturnsItsArray) {
  ExpectEveryArrayReturned("class O;\n" + Typedefs() + "  class N;\n" +
                           Functions("static ", "") +
                           "  endclass\n"
                           "endclass\n"
                           "module m;\n" +
                           Variables() + "  initial begin\n" + Reads("O::N::") +
                           "  end\nendmodule\n");
  ExpectEveryArrayReturned("class B;\n" + Typedefs() +
                           "endclass\n"
                           "class D extends B;\n" +
                           Functions("", "") +
                           "endclass\n"
                           "module m;\n  D d = new;\n" +
                           Variables() + "  initial begin\n" + Reads("d.") +
                           "  end\nendmodule\n");
}

std::string OutOfBlockPrototype(std::string_view qualifier,
                                const ReturnedArrayKind& kind,
                                std::string_view way) {
  return "  extern " + std::string(qualifier) + "function t_" +
         std::string(kind.tag) + " " + std::string(kind.tag) +
         std::string(way) + "();\n";
}

std::string OutOfBlockBody(const ReturnedArrayKind& kind,
                           std::string_view way) {
  const std::string kName = std::string(kind.tag) + std::string(way);
  const std::string kType = "t_" + std::string(kind.tag);
  return "function X::" + kType + " X::" + kName + "(); " +
         ReturnBody(kind, way, kName) + " endfunction\n";
}

std::string OutOfBlockFunctions(std::string_view qualifier) {
  std::string prototypes;
  std::string bodies;
  for (const ReturnedArrayKind& kind : kKinds) {
    for (std::string_view way : kReturnWays) {
      prototypes += OutOfBlockPrototype(qualifier, kind, way);
      bodies += OutOfBlockBody(kind, way);
    }
  }
  return "class X;\n" + Typedefs() + prototypes + "endclass\n" + bodies;
}

TEST(ArrayReturnPlacesSim, AnOutOfBlockMethodReturnsItsArray) {
  ExpectEveryArrayReturned(OutOfBlockFunctions("static ") + "module m;\n" +
                           Variables() + "  initial begin\n" + Reads("X::") +
                           "  end\nendmodule\n");
  ExpectEveryArrayReturned(
      OutOfBlockFunctions("") + "module m;\n  X x = new;\n" + Variables() +
      "  initial begin\n" + Reads("x.") + "  end\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, AGenerateBlockFunctionReturnsItsArray) {
  ExpectEveryArrayReturned("module m;\n" + Typedefs() + "  if (1) begin : g\n" +
                           Functions("", "automatic ") + "  end\n" +
                           Variables() + "  initial begin\n" + Reads("g.") +
                           "  end\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, ACheckerFunctionReturnsItsArray) {
  std::string reads;
  std::string expected;
  for (const ReturnedArrayKind& kind : kKinds) {
    const std::string_view kPrinted =
        kind.printed.substr(0, kind.printed.find(" '"));
    for (std::string_view way : kReturnWays) {
      const std::string kCall = std::string(kind.tag) + std::string(way) + "()";
      reads += "    $display(\"%0d %0d\", " +
               ReplaceMarker(std::string(kind.reads), "{C}", kCall) + ");\n";
      expected += std::string(kPrinted) + "\n";
    }
  }
  SimFixture f;
  RunCapture("checker chk(input logic clk);\n" + Typedefs() +
                 Functions("", "automatic ") + "  final begin\n" + reads +
                 "  end\n"
                 "endchecker\n"
                 "module m;\n  logic clk;\n  chk c(clk);\n"
                 "endmodule\n",
             f);
  std::ostringstream finals;
  std::streambuf* old_buf = std::cout.rdbuf(finals.rdbuf());
  f.ctx.RunFinalBlocks();
  std::cout.rdbuf(old_buf);
  EXPECT_EQ(finals.str(), expected);
  EXPECT_FALSE(f.has_errors);
}

constexpr std::string_view kRows =
    "  typedef int t_m[2][3];\n"
    "  typedef int t_r[3];\n";

std::string RowFunctions(std::string_view qualifier,
                         std::string_view lifetime) {
  const std::string kHead =
      "  " + std::string(qualifier) + "function " + std::string(lifetime);
  return kHead + "t_m mp(); return '{'{1, 2, 3}, '{4, 5, 6}}; endfunction\n" +
         kHead +
         "t_m mn(); mn[0][0] = 1; mn[0][1] = 2; mn[0][2] = 3;\n"
         "    mn[1][0] = 4; mn[1][1] = 5; mn[1][2] = 6; endfunction\n" +
         kHead +
         "t_m ml(); t_m l; l[0][0] = 1; l[0][1] = 2; l[0][2] = 3;\n"
         "    l[1][0] = 4; l[1][1] = 5; l[1][2] = 6; return l; endfunction\n";
}

std::string RowRead(const std::string& call) {
  return "    vm = " + call + "; vr = " + call +
         "[1]; $display(\"%p %p\", vm, vr);\n";
}

std::string RowReads(std::string_view call_scope) {
  std::string text;
  for (std::string_view name : {"mp", "mn", "ml"}) {
    text += RowRead(std::string(call_scope) + std::string(name) + "()");
  }
  return text;
}

constexpr std::string_view kRowsPrinted =
    "'{'{1, 2, 3}, '{4, 5, 6}} '{4, 5, 6}\n"
    "'{'{1, 2, 3}, '{4, 5, 6}} '{4, 5, 6}\n"
    "'{'{1, 2, 3}, '{4, 5, 6}} '{4, 5, 6}\n";

void ExpectEveryRowReturned(const std::string& src) {
  SimFixture f;
  EXPECT_EQ(RunCapture(src, f), kRowsPrinted) << src;
  EXPECT_FALSE(f.has_errors);
}

TEST(ArrayReturnPlacesSim, AMultidimensionalReturnIsCopiedFromEveryPlace) {
  const std::string kRowVars(
      "  int vm[2][3];\n"
      "  int vr[3];\n");
  ExpectEveryRowReturned(
      "package p;\n" + std::string(kRows) + RowFunctions("", "automatic ") +
      "endpackage\n"
      "module m;\n  import p::*;\n" +
      kRowVars + "  initial begin\n" + RowReads("p::") + "  end\nendmodule\n");
  ExpectEveryRowReturned(std::string(kRows) + RowFunctions("", "automatic ") +
                         "module m;\n" + kRowVars + "  initial begin\n" +
                         RowReads("") + "  end\nendmodule\n");
  ExpectEveryRowReturned("interface ifc;\n" + std::string(kRows) +
                         RowFunctions("", "automatic ") + kRowVars +
                         "  initial begin\n" + RowReads("") +
                         "  end\nendinterface\n"
                         "module m;\n  ifc u();\nendmodule\n");
  ExpectEveryRowReturned("program prg;\n" + std::string(kRows) +
                         RowFunctions("", "automatic ") + kRowVars +
                         "  initial begin\n" + RowReads("") +
                         "  end\nendprogram\n"
                         "module m;\n  prg r();\nendmodule\n");
  ExpectEveryRowReturned("class C;\n" + std::string(kRows) +
                         RowFunctions("static ", "") +
                         "endclass\n"
                         "module m;\n  int vm[2][3];\n  int vr[3];\n"
                         "  initial begin\n" +
                         RowReads("C::") + "  end\nendmodule\n");
  ExpectEveryRowReturned(
      "class C;\n" + std::string(kRows) + RowFunctions("", "") +
      "endclass\n"
      "module m;\n  C c = new;\n  int vm[2][3];\n  int vr[3];\n"
      "  initial begin\n" +
      RowReads("c.") + "  end\nendmodule\n");
}

TEST(ArrayReturnPlacesSim, AReturnTypeNamedThroughAnyScopeShapesTheArray) {
  SimFixture f;
  const std::string kSrc =
      "package p;\n"
      "  typedef int iq_t[$];\n"
      "endpackage\n"
      "typedef int uq_t[$];\n"
      "class C;\n"
      "  typedef int q_t[$];\n"
      "  function q_t own(); return '{5, 6, 7}; endfunction\n"
      "  function q_t ownn(); ownn.push_back(5); ownn.push_back(6); "
      "endfunction\n"
      "  function uq_t unit(); return '{5, 6, 7}; endfunction\n"
      "  function uq_t unitn(); unitn.push_back(5); unitn.push_back(6); "
      "endfunction\n"
      "  static function p::iq_t pkg(); return '{5, 6, 7}; endfunction\n"
      "endclass\n"
      "function automatic p::iq_t up(); return '{5, 6, 7}; endfunction\n"
      "function automatic p::iq_t upn(); upn.push_back(5); upn.push_back(6); "
      "endfunction\n"
      "function automatic C::q_t uc(); return '{5, 6, 7}; endfunction\n"
      "function automatic uq_t uu(); return '{5, 6, 7}; endfunction\n"
      "interface ifc;\n"
      "  function automatic uq_t iu(); return '{5, 6, 7}; endfunction\n"
      "  function automatic p::iq_t ip(); ip.push_back(5); ip.push_back(6); "
      "endfunction\n"
      "endinterface\n"
      "module m;\n"
      "  ifc u();\n"
      "  C c = new;\n"
      "  int a[$];\n"
      "  initial begin\n"
      "    a = up(); $display(\"%0d %0d %p\", up().size(), up()[1], a);\n"
      "    a = upn(); $display(\"%0d %0d %p\", upn().size(), upn()[1], a);\n"
      "    a = uc(); $display(\"%0d %0d %p\", uc().size(), uc()[1], a);\n"
      "    a = uu(); $display(\"%0d %0d %p\", uu().size(), uu()[1], a);\n"
      "    a = c.own(); $display(\"%0d %0d %p\", c.own().size(), c.own()[1], "
      "a);\n"
      "    a = c.ownn(); $display(\"%0d %0d %p\", c.ownn().size(), "
      "c.ownn()[1], a);\n"
      "    a = c.unit(); $display(\"%0d %0d %p\", c.unit().size(), "
      "c.unit()[1], a);\n"
      "    a = c.unitn(); $display(\"%0d %0d %p\", c.unitn().size(), "
      "c.unitn()[1], a);\n"
      "    a = C::pkg(); $display(\"%0d %0d %p\", C::pkg().size(), "
      "C::pkg()[1], a);\n"
      "    a = u.iu(); $display(\"%0d %0d %p\", u.iu().size(), u.iu()[1], a);\n"
      "    a = u.ip(); $display(\"%0d %0d %p\", u.ip().size(), u.ip()[1], a);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f),
            "3 6 '{5, 6, 7}\n"
            "2 6 '{5, 6}\n"
            "3 6 '{5, 6, 7}\n"
            "3 6 '{5, 6, 7}\n"
            "3 6 '{5, 6, 7}\n"
            "2 6 '{5, 6}\n"
            "3 6 '{5, 6, 7}\n"
            "2 6 '{5, 6}\n"
            "3 6 '{5, 6, 7}\n"
            "3 6 '{5, 6, 7}\n"
            "2 6 '{5, 6}\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
