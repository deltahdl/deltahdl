#include <gtest/gtest.h>

#include <string>
#include <string_view>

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

}  // namespace
