#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_filled_source.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"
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

TEST(ClassNamedInItsOwnParameterList, AClassThatExtendsItselfThroughItEnds) {
  for (const std::string kBase : {"E #(F)", "E #(F #(W #(T)))"}) {
    ExpectElaboratedToTheEnd(Filled(R"(class C;
endclass
class W #(type X = int);
  X x;
endclass
class E #(type P = C) extends P;
endclass
class :final F #(type T = int) extends @;
endclass
module top;
  F #() held = new;
  weak_reference #(C) last = new;
endmodule
)",
                                    {kBase}));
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

TEST(ParameterizedScopeResolutionElaboration,
     ATypedefIsReachedWhateverKindOfTypeIsGiven) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class K;\n"
      "  typedef byte u;\n"
      "endclass\n"
      "class E #(int A = 1, localparam int B = 2, parameter type T = int);\n"
      "  typedef logic [3:0] t;\n"
      "endclass\n"
      "module m;\n"
      "  typedef shortint my_t;\n"
      "  E#(5, byte)::t a;\n"
      "  E#(5, my_t)::t b;\n"
      "  E#(5, K::u)::t c;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  for (const char* name : {"a", "b", "c"}) {
    const auto* v = FindVar(design, "m", name);
    ASSERT_NE(v, nullptr) << name;
    EXPECT_EQ(v->width, 4U) << name;
  }
}

TEST(ParameterizedScopeResolutionElaboration,
     AnAssociativeTypedefKeepsItsIndexType) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class K;\n"
      "  typedef byte u;\n"
      "endclass\n"
      "class C #(int N = 2);\n"
      "  typedef int c [K::u];\n"
      "endclass\n"
      "module m;\n"
      "  C#(5)::c x;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  const auto* x = FindVar(design, "m", "x");
  ASSERT_NE(x, nullptr);
  EXPECT_TRUE(x->is_assoc);
  EXPECT_EQ(x->assoc_index_width, 8U);
}

TEST(ParameterizedScopeResolutionElaboration,
     ATypedefMayBeSizedByAConstantOfTheClassBody) {
  EXPECT_TRUE(
      ElabOk("class C #(int N = 2);\n"
             "  localparam int K = 3;\n"
             "  typedef int a [0:K];\n"
             "  typedef int b [K + 1];\n"
             "endclass\n"
             "module m;\n"
             "  C#(5)::a x;\n"
             "  C#(5)::b y;\n"
             "endmodule\n"));
}

TEST(ParameterizedScopeResolutionElaboration,
     AStructuresNestedTypesTakeTheSpecializationsValues) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C #(int N = 2);\n"
      "  typedef struct packed {\n"
      "    union packed { logic [N-1:0] a; logic [N-1:0] b; } u;\n"
      "    enum logic [1:0] {R, G} e;\n"
      "  } s;\n"
      "endclass\n"
      "module m;\n"
      "  C#(5)::s v;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  const auto* v = FindVar(design, "m", "v");
  ASSERT_NE(v, nullptr);
  EXPECT_EQ(v->width, 7U);
}

TEST(ParameterizedScopeResolutionElaboration,
     AVariableMayAddADimensionToAnArrayTypedef) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C #(int N = 2);\n"
      "  typedef int r [N];\n"
      "endclass\n"
      "module m;\n"
      "  C#(5)::r x [3];\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
  const auto* x = FindVar(design, "m", "x");
  ASSERT_NE(x, nullptr);
  EXPECT_EQ(x->unpacked_size, 3U);
}

TEST(ParameterizedScopeResolutionElaboration,
     AStaticPropertyIsDrivenThroughAnySpecialization) {
  for (const char* source : {"class R #(real V = 1.0);\n"
                             "  static int x;\n"
                             "endclass\n"
                             "module m;\n"
                             "  assign R#(2)::x = 1;\n"
                             "  assign R#(1.5)::x = 2;\n"
                             "  assign R#(3)::x = 3;\n"
                             "endmodule\n",
                             "class B #(real R = 1.0);\n"
                             "  static int x;\n"
                             "endclass\n"
                             "class D #(int N = 1) extends B #(1.5);\n"
                             "endclass\n"
                             "module m;\n"
                             "  assign D#(2)::x = 1;\n"
                             "endmodule\n",
                             "class B #(type U = int);\n"
                             "  static int x;\n"
                             "endclass\n"
                             "class D #(type T = logic) extends B #(T [3:0]);\n"
                             "endclass\n"
                             "module m;\n"
                             "  assign D#(logic)::x = 1;\n"
                             "endmodule\n"}) {
    EXPECT_TRUE(ElabOk(source)) << source;
  }
}

}  // namespace
