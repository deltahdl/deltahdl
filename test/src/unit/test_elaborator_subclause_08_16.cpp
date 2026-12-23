#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/class_ancestry.h"
#include "fixture_elaborator.h"
#include "fixture_parser.h"
#include "helpers_reported_error.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

TEST(ClassCastElaboration, SubclassToSuperclassAssignOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  int i;\n"
             "endclass\n"
             "class LinkedPacket extends Packet;\n"
             "  int j;\n"
             "endclass\n"
             "module m;\n"
             "  initial begin\n"
             "    Packet p;\n"
             "    LinkedPacket lp;\n"
             "    lp = new;\n"
             "    p = lp;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ClassCastElaboration, CastAsFunctionOk) {
  EXPECT_TRUE(
      ElabOk("class Base; int x; endclass\n"
             "class Derived extends Base; int y; endclass\n"
             "module m;\n"
             "  initial begin\n"
             "    Base b;\n"
             "    Derived d;\n"
             "    int ok;\n"
             "    d = new;\n"
             "    b = d;\n"
             "    ok = $cast(d, b);\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ClassCastElaboration, CastWithNullOk) {
  EXPECT_TRUE(
      ElabOk("class Base; endclass\n"
             "class Derived extends Base; endclass\n"
             "module m;\n"
             "  initial begin\n"
             "    Derived d;\n"
             "    $cast(d, null);\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ClassCastElaboration, DirectSuperclassToSubclassAssignError) {
  ElabFixture f;
  ElaborateSrc(
      "class Base; endclass\n"
      "class Derived extends Base; endclass\n"
      "module m;\n"
      "  initial begin\n"
      "    Base b;\n"
      "    Derived d;\n"
      "    b = new;\n"
      "    d = b;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "class handle assignment requires assignment compatible "
                    "types",
                    8, "8.4"));
}

TEST(ClassCastElaboration, UnrelatedClassTypesAssignError) {
  ElabFixture f;
  ElaborateSrc(
      "class A; endclass\n"
      "class B; endclass\n"
      "module m;\n"
      "  initial begin\n"
      "    A a;\n"
      "    B b;\n"
      "    a = new;\n"
      "    b = a;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "class handle assignment requires assignment compatible "
                    "types",
                    8, "8.4"));
}

TEST(ClassCastElaboration, DeepHierarchyUpcastOk) {
  EXPECT_TRUE(
      ElabOk("class Grand; endclass\n"
             "class Mid extends Grand; endclass\n"
             "class Leaf extends Mid; endclass\n"
             "module m;\n"
             "  initial begin\n"
             "    Grand g;\n"
             "    Leaf l;\n"
             "    l = new;\n"
             "    g = l;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ClassCastElaboration, CastDeepHierarchyDowncastOk) {
  EXPECT_TRUE(
      ElabOk("class Grand; endclass\n"
             "class Mid extends Grand; endclass\n"
             "class Leaf extends Mid; endclass\n"
             "module m;\n"
             "  initial begin\n"
             "    Grand g;\n"
             "    Leaf l;\n"
             "    l = new;\n"
             "    g = l;\n"
             "    $cast(l, g);\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ClassCastElaboration,
     SuperclassHandleAssignedToSubclassIsReportedInEveryPlace) {
  ElabFixture f;
  ElaborateSrc(
      "class B; endclass\n"
      "class D extends B; endclass\n"
      "class L extends D; endclass\n"
      "function automatic D ret_d(B b);\n"
      "  return b;\n"
      "endfunction\n"
      "function automatic B ret_b(D d);\n"
      "  return d;\n"
      "endfunction\n"
      "class H;\n"
      "  B b; D d;\n"
      "  function void m();\n"
      "    d = b;\n"
      "    b = d;\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  B b; D d; L l;\n"
      "  p pi();\n"
      "  ifc i();\n"
      "  initial begin\n"
      "    l = b;\n"
      "    l = d;\n"
      "    d <= b;\n"
      "    d = l;\n"
      "    b = l;\n"
      "    b <= d;\n"
      "  end\n"
      "endmodule\n"
      "program p;\n"
      "  B b; D d;\n"
      "  initial d = b;\n"
      "  initial b = d;\n"
      "endprogram\n"
      "interface ifc;\n"
      "  B b; D d;\n"
      "  initial d = b;\n"
      "  initial b = d;\n"
      "endinterface\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags,
                            "return expression in function 'ret_d' is not "
                            "assignment-compatible with the function's return "
                            "type",
                            5, "12.8"));
  for (const int kLine : {13, 22, 23, 24, 32, 37}) {
    EXPECT_TRUE(ReportedError(
        diags, "class handle assignment requires assignment compatible types",
        kLine, "8.4"))
        << kLine;
  }
  for (const int kLine : {8, 14, 25, 26, 27, 33, 38}) {
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
  }
}

TEST(ClassCastElaboration,
     DISABLED_DowncastInAPackageInitializerOrCallIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class B; endclass\n"
      "class D extends B; endclass\n"
      "package pk;\n"
      "  B pb; D pd;\n"
      "  D pi = pb;\n"
      "  B pj = pd;\n"
      "  function automatic void f(); pd = pb; endfunction\n"
      "  function automatic void g(); pb = pd; endfunction\n"
      "endpackage\n"
      "class H;\n"
      "  B b; D d;\n"
      "  D d2 = b;\n"
      "  B b2 = d;\n"
      "endclass\n"
      "function automatic void take_d(D d); endfunction\n"
      "function automatic void take_b(B b); endfunction\n"
      "function automatic void out_b(output B o); endfunction\n"
      "function automatic void out_d(output D o); endfunction\n"
      "function automatic B ret_b(); return null; endfunction\n"
      "function automatic D ret_d(); return null; endfunction\n"
      "module m;\n"
      "  B b; D d;\n"
      "  D md = b;\n"
      "  B mb = d;\n"
      "  initial begin\n"
      "    automatic D ld = b;\n"
      "    automatic B lb = d;\n"
      "    take_d(b);\n"
      "    take_b(d);\n"
      "    out_b(d);\n"
      "    out_d(b);\n"
      "    d = ret_b();\n"
      "    b = ret_d();\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {5, 7, 12, 23, 26, 28, 30, 32}) {
    EXPECT_TRUE(ReportedError(
        diags, "class handle assignment requires assignment compatible types",
        kLine, "8.4"))
        << kLine;
  }
  for (const int kLine : {6, 8, 13, 24, 27, 29, 31, 33}) {
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
  }
}

const char* const kClassesWithGivenBases =
    "package pk;\n"
    "  class PA; endclass\n"
    "endpackage\n"
    "class B0; endclass\n"
    "class A; endclass\n"
    "class E #(type P = B0) extends P; endclass\n"
    "class D #(type P = B0, type Q = P) extends Q; endclass\n"
    "class W #(type R = B0) extends R; endclass\n"
    "class N #(type P = B0) extends W #(P); endclass\n"
    "class L #(type P = B0, localparam type Z = P, parameter type Q = B0)\n"
    "  extends Q;\n"
    "endclass\n"
    "class G #(int N = 1, type P = B0) extends P; endclass\n"
    "class K extends E #(A); endclass\n"
    "typedef E #(A) EA;\n"
    "typedef EA EB;\n"
    "class T extends EB; endclass\n"
    "class O;\n"
    "  class I extends A; endclass\n"
    "endclass\n"
    "class S extends O::I; endclass\n"
    "class X #(type P = O) extends P::I; endclass\n"
    "class M extends mailbox #(int); endclass\n"
    "class U extends B0; endclass\n";

void ExpectJudged(const std::string& body, std::string_view message,
                  std::string_view subclause) {
  ElabFixture f;
  const std::string kSource = std::string(kClassesWithGivenBases) + body;
  ElaborateSrc(kSource, f);
  const MarkedLines kLines = LinesMarked(kSource, "// illegal", "// legal");
  for (const uint32_t kLine : kLines.reported) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, kLine, subclause));
  }
  for (const uint32_t kLine : kLines.accepted) {
    EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), kLine)) << kLine;
  }
}

TEST(ClassCastElaboration, AHandleFitsTheBaseItsSpecializationTakes) {
  ExpectJudged(
      "module m;\n"
      "  import pk::PA;\n"
      "  typedef A TA;\n"
      "  A a; B0 b; PA pa;\n"
      "  E e; E #(A) ea; E #(.P(A)) en; E #(TA) et; E #(pk::PA) ep;\n"
      "  E #(W #(A)) ew; W #(W #(A)) ww;\n"
      "  D #(A) da; D #(B0, A) dq; N #(A) na; L #(B0, A) la; G #(2) g; G #(2, "
      "A) ga;\n"
      "  initial begin\n"
      "    b = e;    // legal\n"
      "    a = e;    // illegal\n"
      "    a = ea;   // legal\n"
      "    b = ea;   // illegal\n"
      "    ea = a;   // illegal\n"
      "    a = en;   // legal\n"
      "    b = en;   // illegal\n"
      "    a = et;   // legal\n"
      "    b = et;   // illegal\n"
      "    pa = ep;  // legal\n"
      "    a = ep;   // illegal\n"
      "    a = ew;   // legal\n"
      "    b = ew;   // illegal\n"
      "    a = ww;   // legal\n"
      "    b = ww;   // illegal\n"
      "    a = da;   // legal\n"
      "    b = da;   // illegal\n"
      "    a = dq;   // legal\n"
      "    b = dq;   // illegal\n"
      "    a = na;   // legal\n"
      "    b = na;   // illegal\n"
      "    a = la;   // legal\n"
      "    b = la;   // illegal\n"
      "    b = g;    // legal\n"
      "    a = g;    // illegal\n"
      "    a = ga;   // legal\n"
      "    b = ga;   // illegal\n"
      "  end\n"
      "endmodule\n",
      "class handle assignment requires assignment compatible types", "8.4");
}

TEST(ClassCastElaboration, AHandleFitsTheClassesAboveItsBase) {
  ExpectJudged(
      "module m #(type MT = A);\n"
      "  class V extends MT; endclass\n"
      "  A a; B0 b; mailbox #(int) mbx;\n"
      "  K k; T th; S s; X x; V v; M mb;\n"
      "  initial begin\n"
      "    a = k;     // legal\n"
      "    b = k;     // illegal\n"
      "    a = th;    // legal\n"
      "    b = th;    // illegal\n"
      "    a = s;     // legal\n"
      "    b = s;     // illegal\n"
      "    a = x;     // legal\n"
      "    b = x;     // illegal\n"
      "    a = v;     // legal\n"
      "    b = v;     // illegal\n"
      "    mbx = mb;  // legal\n"
      "    a = mb;    // illegal\n"
      "  end\n"
      "endmodule\n",
      "class handle assignment requires assignment compatible types", "8.4");
}

TEST(ClassCastElaboration, ASubroutinesHandlesKeepTheirArguments) {
  ExpectJudged(
      "module m;\n"
      "  function void f(A a, B0 b, E #(A) ea);\n"
      "    a = ea;    // legal\n"
      "    b = ea;    // illegal\n"
      "    begin\n"
      "      E #(B0) ea;\n"
      "      b = ea;  // legal\n"
      "      a = ea;  // illegal\n"
      "    end\n"
      "    a = ea;    // legal\n"
      "  endfunction\n"
      "endmodule\n",
      "class handle assignment requires assignment compatible types", "8.4");
}

TEST(ClassCastElaboration, ComparedHandlesShareTheBaseASpecializationTakes) {
  ExpectJudged(
      "module m;\n"
      "  A a; B0 b; E #(A) ea; E e; bit r;\n"
      "  initial begin\n"
      "    r = ea == a;   // legal\n"
      "    r = b != e;    // legal\n"
      "    r = ea === b;  // illegal\n"
      "    r = a !== e;   // illegal\n"
      "  end\n"
      "endmodule\n",
      "class handle comparison requires assignment compatible types", "11.4.5");
}

TEST(ClassCastElaboration, ConditionalHandlesShareTheBaseASpecializationTakes) {
  ExpectJudged(
      "module m;\n"
      "  A a; B0 b; E #(A) ea; E e; S s; U u; bit r;\n"
      "  initial begin\n"
      "    a = r ? ea : a;  // legal\n"
      "    a = r ? a : ea;  // legal\n"
      "    a = r ? ea : s;  // legal\n"
      "    b = r ? e : u;   // legal\n"
      "    a = r ? ea : b;  // illegal\n"
      "    a = r ? u : ea;  // illegal\n"
      "    b = r ? e : s;   // illegal\n"
      "  end\n"
      "endmodule\n",
      "share no base class and neither is assignment compatible", "11.4.11");
}

TEST(ClassCastElaboration, ATypedConstructorFitsTheBaseItsArgumentsGive) {
  ExpectJudged(
      "class Q #(type P = B0) extends P;\n"
      "  static function void make(A a);\n"
      "    a = Q::new;          // legal\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  A a = E #(A)::new;     // legal\n"
      "  B0 b = E #(A)::new;    // illegal\n"
      "  initial begin\n"
      "    automatic A c = E #(A)::new;   // legal\n"
      "    automatic B0 d = E #(A)::new;  // illegal\n"
      "    a = E #(A)::new;     // legal\n"
      "    b = E #(A)::new;     // illegal\n"
      "    b = E #()::new;      // legal\n"
      "    a = E #()::new;      // illegal\n"
      "    b = U::new;          // legal\n"
      "    a = U::new;          // illegal\n"
      "  end\n"
      "endmodule\n",
      "typed constructor call type is not assignment compatible", "8.8");
}

TEST(ClassCastElaboration, AReturnedHandleFitsTheBaseItsArgumentsGive) {
  ExpectJudged(
      "module m #(type MT = A);\n"
      "  class V extends MT; endclass\n"
      "  function automatic A fa(int n);\n"
      "    E #(A) ea; E e; V v;\n"
      "    if (n == 0)\n"
      "      return ea;  // legal\n"
      "    if (n == 1)\n"
      "      return v;   // legal\n"
      "    return e;     // illegal\n"
      "  endfunction\n"
      "  function automatic B0 fb(int n);\n"
      "    E #(A) ea; E e; V v;\n"
      "    if (n == 0)\n"
      "      return e;   // legal\n"
      "    if (n == 1)\n"
      "      return v;   // illegal\n"
      "    return ea;    // illegal\n"
      "  endfunction\n"
      "endmodule\n",
      "is not assignment-compatible with the function's return type", "12.8");
}

TEST(ClassCastElaboration, ALetActualFitsTheBaseItsArgumentsGive) {
  ExpectJudged(
      "module m;\n"
      "  A a; B0 b; E #(A) ea; E e; bit r;\n"
      "  let none(A h) = h == null;\n"
      "  let made(E #(A) h) = h == null;\n"
      "  initial begin\n"
      "    r = none(ea);  // legal\n"
      "    r = none(e);   // illegal\n"
      "    r = made(a);   // legal\n"
      "    r = made(b);   // illegal\n"
      "  end\n"
      "endmodule\n",
      "is not cast compatible with the type of formal", "11.12");
}

TEST(ClassCastElaboration, ATraversalArgumentTakesASpecializationsBase) {
  ExpectJudged(
      "module m;\n"
      "  A a; B0 b; int by_ea [E #(A)]; int by_e [E]; int r;\n"
      "  initial begin\n"
      "    r = by_ea.first(a);  // legal\n"
      "    r = by_ea.first(b);  // illegal\n"
      "    r = by_e.first(b);   // legal\n"
      "    r = by_e.first(a);   // illegal\n"
      "  end\n"
      "endmodule\n",
      "argument is not assignment compatible with the index type", "7.9.8");
}

TEST(ClassCastElaboration, AnOverrideReturnsAClassDerivedThroughItsArguments) {
  ExpectJudged(
      "class R0;\n"
      "  virtual function A get(); return null; endfunction\n"
      "endclass\n"
      "class R1 extends R0;\n"
      "  virtual function E #(A) get(); return null; endfunction   // legal\n"
      "endclass\n"
      "class R2 extends R0;\n"
      "  virtual function E #(B0) get(); return null; endfunction  // illegal\n"
      "endclass\n"
      "module m; endmodule\n",
      "virtual method override has mismatched return type", "8.20");
}

TEST(ClassCastElaboration, AGenericClassReachesAProtectedMemberOfItsBase) {
  ExpectJudged(
      "class H; protected int p; endclass\n"
      "class Y #(type P = H) extends P;\n"
      "  function int get(H o); return o.p; endfunction  // legal\n"
      "endclass\n"
      "class Z extends B0;\n"
      "  function int get(H o); return o.p; endfunction  // illegal\n"
      "endclass\n"
      "module m; endmodule\n",
      "cannot access protected member from outside", "8.18");
}

TEST(ClassCastElaboration, ABaseThatIsNoClassLeavesTheHandleUnjudged) {
  ElabFixture f;
  const std::string kSource = std::string(kClassesWithGivenBases) +
                              "class F #(type P = int) extends P::I; endclass\n"
                              "module m;\n"
                              "  A a; B0 b; F fi; bit r;\n"
                              "  E #(int) ei;\n"
                              "  initial begin\n"
                              "    a = ei;\n"
                              "    b = fi;\n"
                              "    a = r ? ei : b;\n"
                              "  end\n"
                              "endmodule\n";
  ElaborateSrc(kSource, f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags,
                            "this specialization of 'E' gives its type "
                            "parameter 'P', the class it extends, a type that "
                            "is no class",
                            LineHolding(kSource, "E #(int) ei"), "8.25"));
  for (const char* const kStatement : {"a = ei;", "b = fi;", "a = r ?"}) {
    EXPECT_FALSE(ErrorOnLine(diags, LineHolding(kSource, kStatement)))
        << kStatement;
  }
}

TEST(ClassCastElaboration, AClassAboveItselfEndsTheChainOfItsBases) {
  const ParseResult kParsed = Parse(
      "typedef class C;\n"
      "class R extends R; endclass\n"
      "class C #(type P = C) extends P; endclass\n");
  const std::vector<DataType> kDefaults;
  for (const ClassDecl* cls : kParsed.cu->classes) {
    const ClassChain kChain = ChainOf(cls, &kDefaults, {kParsed.cu, nullptr});
    EXPECT_EQ(kChain.classes, std::vector<const ClassDecl*>{cls}) << cls->name;
    EXPECT_FALSE(kChain.complete) << cls->name;
  }
}

}  // namespace
