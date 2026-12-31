#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_std_object_paths.h"

namespace {

std::string HeldBy(const std::string& classes, const std::string& type) {
  return "class C;\nendclass\nC c = new;\n"
         "class W #(type X = int);\n  X x;\nendclass\n"
         "interface ifc #(type X = int);\n  X x;\nendinterface\n" +
         classes + "module top;\n  " + type +
         " held;\n  weak_reference #(C) last = new;\nendmodule\n";
}

void ExpectElaboratedToTheEnd(const std::string& source) {
  ElabFixture f;
  ElaborateSrc(source, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kWeakReferenceGivenNothing,
                            LineHolding(source, "last = new"), "G.7"))
      << source;
}

TEST(ClassNamedInItsOwnParameterList, ADefaultThatLeadsBackToItsClassEnds) {
  for (const std::string kList :
       {"type Q = K #()", "type Q = K", "type T = int, type Q = K #(T)",
        "type T = int, type Q = K #(byte)",
        "type T = int, type Q = K #(K #(T))",
        "type T = int, type Q = K #(W #(T))",
        "type T = logic, type Q = K #(T [1:0])",
        "type T = int, type Q = K #(virtual ifc #(T))",
        "type T = int, type U = int, type Q = K #(W #(T), W #(W #(U)))",
        "type Q = K::Q", "type Q = K::N", "type Q = type(K::m)",
        "int P = 3, type Q = type(K::P)",
        "type T = int, T P = 3, type Q = type(K::P)"}) {
    ExpectElaboratedToTheEnd(HeldBy("class K #(" + kList +
                                        ");\n  class N;\n  endclass\n"
                                        "  static int m;\n  Q v;\nendclass\n",
                                    "K #()"));
  }
}

TEST(ClassNamedInItsOwnParameterList,
     ADefaultThatLeadsBackThroughAnotherClassEnds) {
  ExpectElaboratedToTheEnd(
      HeldBy("typedef class J;\n"
             "class K #(type T = int, type Q = J #(T));\n  Q v;\nendclass\n"
             "class J #(type T = int, type Q = K #(T));\n  Q v;\nendclass\n",
             "K #()"));
  ExpectElaboratedToTheEnd(
      HeldBy("class O #(type T = int);\n"
             "  class K #(type Q = O #(byte)::K #());\n    Q v;\n  endclass\n"
             "  K #() k;\nendclass\n",
             "O #()"));
}

TEST(ClassNamedInItsOwnParameterList, AClassOfEverWiderSpecializationsEnds) {
  for (const std::string kNext :
       {"N #(W #(T))", "N #(T [1:0])", "N #(virtual ifc #(T))"}) {
    ExpectElaboratedToTheEnd(
        HeldBy("class N #(type T = logic);\n  " + kNext + " next;\nendclass\n",
               "N #()"));
  }
}

struct Named {
  std::string parameters;
  std::string held;
};

std::string Constructing(const Named& named, const std::string& call) {
  return "class C;\nendclass\nC c = new;\nclass K #(" + named.parameters +
         ");\n  Q w;\n  function void act();\n    " + call +
         "\n  endfunction\nendclass\nmodule top;\n  " + named.held +
         " k;\nendmodule\n";
}

TEST(ClassNamedInItsOwnParameterList,
     ItsNameBeforeTheScopeOperatorIsTheSpecializationAtHand) {
  const std::string kReference = "weak_reference #(C)";
  for (const Named& named : std::vector<Named>{
           {.parameters = "type T = " + kReference + ", type Q = K::T",
            .held = "K #()"},
           {.parameters = "type T = C, type Q = K::T",
            .held = "K #(" + kReference + ")"},
           {.parameters = "type T = C, type Q = type(K::T)",
            .held = "K #(" + kReference + ")"},
           {.parameters = "type T = C, T P = null, type Q = type(P)",
            .held = "K #(" + kReference + ")"}}) {
    const std::string kSource = Constructing(named, "w = new;");
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kWeakReferenceGivenNothing,
                              LineHolding(kSource, "w = new"), "G.7"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
    EXPECT_TRUE(ElabOk(Constructing(named, "w = new(c);"))) << kSource;
  }
  EXPECT_TRUE(ElabOk(
      Constructing({.parameters = "type T = " + kReference + ", type Q = K::T",
                    .held = "K #(C)"},
                   "w = new;")));
}

TEST(ParameterizedScopeResolutionElaboration,
     ATypeParameterIsReachedThroughTheDefaultSpecialization) {
  EXPECT_TRUE(
      ElabOk("class E #(type T = int); endclass\n"
             "module m;\n"
             "  E#()::T v;\n"
             "endmodule\n"));
}

}  // namespace
