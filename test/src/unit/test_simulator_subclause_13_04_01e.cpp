#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_array_return.h"

namespace {

constexpr ReturnedArrayKind kAssocKinds[] = {
    {"ai", "[int]", "'{0:5, 1:6}", "{N}[0] = 5; {N}[1] = 6;",
     "{C}.size(), {C}.num(), {C}[1]", "2 2 6 '{0:5, 1:6}"},
    {"as", "[string]", "'{\"a\":5, \"b\":6}", "{N}[\"a\"] = 5; {N}[\"b\"] = 6;",
     "{C}.size(), {C}.num(), {C}[\"b\"]", "2 2 6 '{\"a\":5, \"b\":6}"},
};

std::string Within(std::string_view open, std::string_view qualifier,
                   std::string_view lifetime, std::string_view close) {
  return std::string(open) + ReturnTypedefs(kAssocKinds) +
         ReturnFunctions(kAssocKinds, qualifier, lifetime) + std::string(close);
}

std::string Caller(std::string_view head, std::string_view call_scope) {
  return std::string(head) + ReturnVariables(kAssocKinds) +
         "  initial begin\n" + ReturnReads(kAssocKinds, call_scope) + "  end\n";
}

TEST(AssocArrayReturnSim, AModuleFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          Within("module m;\n", "", "automatic ", "") +
                              Caller("", "") + "endmodule\n");
}

TEST(AssocArrayReturnSim, AnInterfaceFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(
      kAssocKinds, Within("interface ifc;\n", "", "automatic ", "") +
                       Caller("", "") +
                       "endinterface\nmodule m;\n  ifc u();\nendmodule\n");
}

TEST(AssocArrayReturnSim, AProgramFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          Within("program prg;\n", "", "automatic ", "") +
                              Caller("", "") +
                              "endprogram\nmodule m;\n  prg r();\nendmodule\n");
}

TEST(AssocArrayReturnSim, APackageFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(
      kAssocKinds, Within("package p;\n", "", "automatic ", "endpackage\n") +
                       Caller("module m;\n", "p::") + "endmodule\n");
}

TEST(AssocArrayReturnSim, ACompilationUnitFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds, Within("", "", "automatic ", "") +
                                           Caller("module m;\n", "") +
                                           "endmodule\n");
}

TEST(AssocArrayReturnSim, AStaticClassMethodReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          Within("class C;\n", "static ", "", "endclass\n") +
                              Caller("module m;\n", "C::") + "endmodule\n");
}

TEST(AssocArrayReturnSim, AClassMethodReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          Within("class C;\n", "", "", "endclass\n") +
                              Caller("module m;\n  C c = new;\n", "c.") +
                              "endmodule\n");
}

TEST(AssocArrayReturnSim, AGenerateBlockFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturned(kAssocKinds,
                          "module m;\n" + ReturnTypedefs(kAssocKinds) +
                              "  if (1) begin : g\n" +
                              ReturnFunctions(kAssocKinds, "", "automatic ") +
                              "  end\n" + Caller("", "g.") + "endmodule\n");
}

TEST(AssocArrayReturnSim, ACheckerFunctionReturnsItsAssociativeArray) {
  ExpectEveryKindReturnedInAChecker(kAssocKinds);
}

TEST(AssocArrayReturnSim, AReturnTypeNamedThroughAnyScopeShapesTheArray) {
  SimFixture f;
  const std::string kSrc =
      "package p;\n"
      "  typedef int pa_t[int];\n"
      "endpackage\n"
      "typedef int ua_t[string];\n"
      "class C;\n"
      "  typedef int ca_t[int];\n"
      "  function ca_t own(); own[0] = 5; own[1] = 6; endfunction\n"
      "  function ua_t unit(); return '{\"a\":5, \"b\":6}; endfunction\n"
      "  static function p::pa_t pkg(); pkg[0] = 5; pkg[1] = 6; endfunction\n"
      "endclass\n"
      "function automatic p::pa_t up(); return '{0:5, 1:6}; endfunction\n"
      "function automatic p::pa_t upn(); upn[0] = 5; upn[1] = 6; endfunction\n"
      "function automatic C::ca_t uc(); return '{0:5, 1:6}; endfunction\n"
      "function automatic C::ca_t ucn(); ucn[0] = 5; ucn[1] = 6; endfunction\n"
      "interface ifc;\n"
      "  function automatic ua_t iu(); iu[\"a\"] = 5; iu[\"b\"] = 6; "
      "endfunction\n"
      "  function automatic p::pa_t ip(); return '{0:5, 1:6}; endfunction\n"
      "endinterface\n"
      "module m;\n"
      "  ifc u();\n"
      "  C c = new;\n"
      "  int ai[int];\n"
      "  int as[string];\n"
      "  initial begin\n"
      "    ai = up(); $display(\"%0d %0d %p\", up().num(), up()[1], ai);\n"
      "    ai = upn(); $display(\"%0d %0d %p\", upn().num(), upn()[1], ai);\n"
      "    ai = uc(); $display(\"%0d %0d %p\", uc().num(), uc()[1], ai);\n"
      "    ai = ucn(); $display(\"%0d %0d %p\", ucn().num(), ucn()[1], ai);\n"
      "    ai = c.own(); $display(\"%0d %0d %p\", c.own().num(), c.own()[1], "
      "ai);\n"
      "    ai = C::pkg(); $display(\"%0d %0d %p\", C::pkg().num(), "
      "C::pkg()[1], ai);\n"
      "    ai = u.ip(); $display(\"%0d %0d %p\", u.ip().num(), u.ip()[1], "
      "ai);\n"
      "    as = c.unit(); $display(\"%0d %0d %p\", c.unit().num(), "
      "c.unit()[\"b\"], as);\n"
      "    as = u.iu(); $display(\"%0d %0d %p\", u.iu().num(), u.iu()[\"b\"], "
      "as);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f),
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{0:5, 1:6}\n"
            "2 6 '{\"a\":5, \"b\":6}\n"
            "2 6 '{\"a\":5, \"b\":6}\n")
      << kSrc;
  EXPECT_FALSE(f.has_errors);
}

TEST(AssocArrayReturnSim,
     AResultReturnedThroughAnyNameOrNeverWrittenIsAssignedWhole) {
  SimFixture f;
  const std::string kSrc =
      "package p;\n"
      "  int pv[int];\n"
      "endpackage\n"
      "typedef int ai_t[int];\n"
      "class C;\n"
      "  int cp[int];\n"
      "  function ai_t own_prop(); return cp; endfunction\n"
      "endclass\n"
      "module m;\n"
      "  struct { int a[int]; int y; } hs;\n"
      "  C c = new;\n"
      "  int ai[int];\n"
      "  function automatic ai_t member(); return hs.a; endfunction\n"
      "  function automatic ai_t handle(); return c.cp; endfunction\n"
      "  function automatic ai_t pkg(); return p::pv; endfunction\n"
      "  function automatic ai_t none(); endfunction\n"
      "  initial begin\n"
      "    hs.a[1] = 11; c.cp[2] = 22; p::pv[3] = 33;\n"
      "    ai = member(); $write(\"%p \", ai);\n"
      "    ai = handle(); $write(\"%p \", ai);\n"
      "    ai = c.own_prop(); $write(\"%p \", ai);\n"
      "    ai = pkg(); $write(\"%p \", ai);\n"
      "    ai = none(); $display(\"%0d\", ai.num());\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f), "'{1:11} '{2:22} '{2:22} '{3:33} 0\n") << kSrc;
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
