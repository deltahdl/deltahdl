#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(EnumMethodReceivers, PropertyThroughAHandle) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum {red, green, blue} Colors;\n"
                       "  class C; Colors e = green; endclass\n"
                       "  C h;\n"
                       "  initial begin\n"
                       "    h = new;\n"
                       "    $display(\"n=%s v=%0d nn=%s\", h.e.name(), h.e,\n"
                       "             h.e.next().name());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "n=green v=1 nn=blue\n");
}

TEST(EnumMethodReceivers, ThisChainedHandlesAndStaticProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef enum {red, green, blue, yellow} Colors;\n"
          "  class C;\n"
          "    Colors e;\n"
          "    static Colors se;\n"
          "    function Colors nxt(); return this.e.next(); endfunction\n"
          "  endclass\n"
          "  class D; C c; endclass\n"
          "  C h; D d;\n"
          "  initial begin\n"
          "    h = new; h.e = green; d = new; d.c = h;\n"
          "    $display(\"this=%s hn=%s hnn=%s chain=%s\", h.e.name(),\n"
          "             h.nxt().name(), h.e.next().next().name(),\n"
          "             d.c.e.next().next().next().name());\n"
          "    C::se = yellow;\n"
          "    $display(\"static=%s sn=%s cnt=%0d last=%s\", C::se.name(),\n"
          "             C::se.next().name(), h.e.num(), d.c.e.last().name());\n"
          "  end\n"
          "endmodule\n",
          f),
      "this=green hn=blue hnn=yellow chain=red\n"
      "static=yellow sn=red cnt=4 last=yellow\n");
}

TEST(EnumMethodReceivers, LoopOverABarePropertyInsideAMethod) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum {red, green, blue, yellow} Colors;\n"
                       "  class C;\n"
                       "    Colors e;\n"
                       "    function string walk();\n"
                       "      string s = \"loop:\"; Colors k;\n"
                       "      k = e.first();\n"
                       "      forever begin\n"
                       "        s = {s, \" \", k.name()};\n"
                       "        if (k == k.last()) break;\n"
                       "        k = k.next();\n"
                       "      end\n"
                       "      return s;\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  C h;\n"
                       "  initial begin\n"
                       "    h = new; h.e = green;\n"
                       "    $display(\"%s\", h.walk());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "loop: red green blue yellow\n");
}

TEST(EnumMethodReceivers, PackageVariableLiteralAndFunctionResult) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package P;\n"
          "  typedef enum {RED, GREEN, BLUE} color_t;\n"
          "  color_t pc = GREEN;\n"
          "  function automatic color_t after(color_t c); return c.next();\n"
          "  endfunction\n"
          "endpackage\n"
          "module t;\n"
          "  import P::*;\n"
          "  color_t v = GREEN;\n"
          "  initial begin\n"
          "    $display(\"v=%s n=%s q=%s f=%s l=%s\", v.name(),\n"
          "             after(v).name(), P::RED.name(), v.first().name(),\n"
          "             v.last().name());\n"
          "    P::pc = P::pc.next();\n"
          "    $display(\"pk=%s pkn=%s num=%0d cmp=%0d\", P::pc.name(),\n"
          "             P::pc.next().name(), pc.num(), pc == BLUE);\n"
          "  end\n"
          "endmodule\n",
          f),
      "v=GREEN n=BLUE q=RED f=RED l=BLUE\n"
      "pk=BLUE pkn=RED num=3 cmp=1\n");
}

TEST(EnumMethodReceivers, PropertyOfAPackageEnumType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package P;\n"
                       "  typedef enum {RED, GREEN, BLUE} color_t;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  import P::*;\n"
                       "  class C; color_t e; endclass\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    c = new; c.e = GREEN;\n"
                       "    $display(\"e=%s n=%0d\", c.e.name(), c.e);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "e=GREEN n=1\n");
}

TEST(EnumMethodReceivers, SubroutineFormalsAndResult) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  typedef enum {red, green, blue, yellow} Colors;\n"
          "  function automatic string fin(input Colors c);\n"
          "    return c.next().name();\n"
          "  endfunction\n"
          "  task automatic tref(ref Colors c); c = c.next(); endtask\n"
          "  function automatic void fout(output Colors c);\n"
          "    c = red; c = c.next();\n"
          "  endfunction\n"
          "  function automatic Colors fret();\n"
          "    Colors l; l = yellow; return l.next();\n"
          "  endfunction\n"
          "  function automatic string floc();\n"
          "    Colors l; l = green; l = l.next(); return l.name();\n"
          "  endfunction\n"
          "  Colors a = green, b = blue, o;\n"
          "  initial begin\n"
          "    tref(b); fout(o);\n"
          "    $display(\"in=%s ref=%s out=%s ret=%s local=%s\", fin(a),\n"
          "             b.name(), o.name(), fret().name(), floc());\n"
          "  end\n"
          "endmodule\n",
          f),
      "in=blue ref=yellow out=green ret=red local=blue\n");
}

TEST(EnumMethodReceivers, ClassLocalparamThroughASpecialization) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum {red, green, blue} Colors;\n"
                       "  class X; endclass\n"
                       "  class P #(type C = X);\n"
                       "    localparam Colors LC = green;\n"
                       "  endclass\n"
                       "  initial $display(\"c=%s\", P#(X)::LC.name());\n"
                       "endmodule\n",
                       f),
            "c=green\n");
}

TEST(EnumMethodReceivers, PropertyWrittenByDynamicCast) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef enum {red, green, blue} Colors;\n"
                 "  class C;\n"
                 "    Colors c;\n"
                 "    function bit try(int v); return $cast(c, v);\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  C h;\n"
                 "  initial begin\n"
                 "    h = new;\n"
                 "    $display(\"prop=%0d pcol=%s\", h.try(1), h.c.name());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "prop=1 pcol=green\n");
}

TEST(EnumMethodReceivers, ScopedPackageFunctionResult) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package P;\n"
                 "  typedef enum {red, green, blue} Colors;\n"
                 "  function automatic Colors toc(int v); return Colors'(v);\n"
                 "  endfunction\n"
                 "endpackage\n"
                 "module t;\n"
                 "  import P::*;\n"
                 "  initial $display(\"pe=%s\", P::toc(2).name());\n"
                 "endmodule\n",
                 f),
      "pe=blue\n");
}

TEST(EnumMethodReceivers, NestedClassAndSuper) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  class Outer;\n"
          "    typedef enum {B0, B1, B2} b_t;\n"
          "    b_t b = B1;\n"
          "    class Nested;\n"
          "      typedef enum {N0, N1} n_t;\n"
          "      n_t n = N1;\n"
          "      function string prevname(); return n.prev().name();\n"
          "      endfunction\n"
          "    endclass\n"
          "  endclass\n"
          "  class Derived extends Outer;\n"
          "    function string supname(); return super.b.next().name();\n"
          "    endfunction\n"
          "  endclass\n"
          "  Derived d; Outer::Nested nn;\n"
          "  initial begin\n"
          "    d = new; nn = new;\n"
          "    $display(\"base=%s sup=%s nested=%s nn=%s cnt=%0d\", "
          "d.b.name(),\n"
          "             d.supname(), nn.n.name(), nn.prevname(), nn.n.num());\n"
          "  end\n"
          "endmodule\n",
          f),
      "base=B1 sup=B2 nested=N1 nn=N0 cnt=2\n");
}

TEST(EnumMethodReceivers, VariableOfAClassScopedEnumTypedef) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    typedef enum {ZERO, ONE, TWO} e_t;\n"
                       "  endclass\n"
                       "  C::e_t en;\n"
                       "  initial begin\n"
                       "    en = C::e_t'(2);\n"
                       "    $display(\"en=%s\", en.name());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "en=TWO\n");
}

TEST(EnumMethodReceivers, PackageParameter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package P;\n"
                       "  typedef enum {RED, GREEN} color_t;\n"
                       "  parameter color_t EC = GREEN;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  import P::*;\n"
                       "  initial $display(\"EC=%s\", EC.name());\n"
                       "endmodule\n",
                       f),
            "EC=GREEN\n");
}

TEST(EnumMethodReceivers, MemberLiteral) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  enum integer {IDLE, S1, S2} state;\n"
                       "  initial $display(\"n=%s\", IDLE.next().name());\n"
                       "endmodule\n",
                       f),
            "n=S1\n");
}

TEST(EnumMethodReceivers, PropertyAfterADelayInATask) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum {red, green, blue, yellow} Colors;\n"
                       "  class C;\n"
                       "    Colors e = green;\n"
                       "    task run();\n"
                       "      $display(\"t=%0t e=%s\", $time, e.name());\n"
                       "      #5 e = e.next();\n"
                       "      $display(\"t=%0t e=%s\", $time, e.name());\n"
                       "      #5 e = e.next();\n"
                       "      $display(\"t=%0t e=%s\", $time, e.name());\n"
                       "    endtask\n"
                       "  endclass\n"
                       "  C h;\n"
                       "  initial begin h = new; h.run(); end\n"
                       "endmodule\n",
                       f),
            "t=0 e=green\nt=5 e=blue\nt=10 e=yellow\n");
}

TEST(EnumMethodReceivers, StaticCastResult) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef enum {Red, Green, Blue} Cols;\n"
                 "  typedef enum {Mo, Tu, We, Th, Fr, Sa, Su} Week;\n"
                 "  initial begin\n"
                 "    $display(\"name=[%s] n2=%s nn=%s\", Cols'(Su).name(),\n"
                 "             Cols'(2).name(), Cols'(1).next.name);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "name=[] n2=Blue nn=Blue\n");
}

TEST(EnumMethodWithoutArgumentList, EveryMethodOnAVariable) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef enum {red, green, blue, yellow} Colors;\n"
                 "  Colors c;\n"
                 "  initial begin\n"
                 "    c = blue;\n"
                 "    $display(\"name=%s next=%0d prev=%0d first=%0d last=%0d "
                 "num=%0d val=%0d\",\n"
                 "             c.name, c.next, c.prev, c.first, c.last, c.num,"
                 " c);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "name=blue next=3 prev=1 first=0 last=3 num=4 val=2\n");
}

TEST(EnumMethodWithoutArgumentList, TheSubclausesOwnLoop) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum {red, green, blue, yellow} Colors;\n"
                       "  Colors c = c.first;\n"
                       "  initial begin\n"
                       "    forever begin\n"
                       "      $display(\"%s : %0d\", c.name, c);\n"
                       "      if (c == c.last) break;\n"
                       "      c = c.next;\n"
                       "    end\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "red : 0\ngreen : 1\nblue : 2\nyellow : 3\n");
}

TEST(EnumMethodWithoutArgumentList, OnAPropertyAndChained) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  typedef enum {red, green, blue, yellow} Colors;\n"
                 "  class C;\n"
                 "    Colors e = green;\n"
                 "    function string nn(); return e.next().name; endfunction\n"
                 "  endclass\n"
                 "  C h; Colors c = yellow;\n"
                 "  initial begin\n"
                 "    h = new;\n"
                 "    $display(\"p=%s pn=%s cn=%s hnn=%s\", h.e.name, h.nn(),\n"
                 "             c.next().name, h.e.next().next().name);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "p=green pn=blue cn=red hnn=yellow\n");
}

TEST(EnumMethodOnAnArrayElement, OnPackedAndUnpackedElements) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module t;\n"
          "  enum bit [1:0] {A, B, C} [3:0] v;\n"
          "  typedef enum {P, Q, R} e_t;\n"
          "  e_t arr [3];\n"
          "  initial begin\n"
          "    v[1] = B; v[2] = C; arr[1] = R;\n"
          "    $display(\"%s %s %s %s\", v[1].name(), v[2].next().name(),\n"
          "             arr[1].name(), arr[1].prev().name());\n"
          "  end\n"
          "endmodule\n",
          f),
      "B A R Q\n");
}

TEST(EnumMethodOnAnArrayElement, ElementIsOfTheEnumWhereverItsTypeIsAsked) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  enum bit [1:0] {A, B, C} [1:0] v;\n"
          "  enum bit [1:0] {X, Y, Z} c;\n"
          "  int ia [2];\n"
          "  int ok1, ok2, ok3, n1, t1, n2, t2;\n"
          "  covergroup ge; coverpoint v[0]; endgroup\n"
          "  covergroup gb; coverpoint c[0]; endgroup\n"
          "  ge e = new;\n"
          "  gb b = new;\n"
          "  initial begin\n"
          "    ok1 = $cast(v[1], 2);\n"
          "    ok2 = $cast(v[0], 3);\n"
          "    ok3 = $cast(ia[0], 5);\n"
          "    c = Y;\n"
          "    e.sample(); b.sample();\n"
          "    void'(e.get_inst_coverage(n1, t1));\n"
          "    void'(b.get_inst_coverage(n2, t2));\n"
          "    $display(\"%0d %0d %0d %h %0d %0d/%0d %0d/%0d\", ok1, ok2,\n"
          "             ok3, v, ia[0], n1, t1, n2, t2);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 0 1 8 5 1/3 1/2\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(EnumMethodReceivers, MethodsWorkInEveryDesignElementAndSubroutine) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef enum {A, B, C, D} e4;\n"
          "typedef enum {X, Y, Z} e3;\n"
          "function automatic string cuf(e4 v);\n"
          "  return v.next(2).name();\n"
          "endfunction\n"
          "interface ifc;\n"
          "  e4 v = B;\n"
          "  function string nm(); return v.prev().name(); endfunction\n"
          "endinterface\n"
          "program pg;\n"
          "  e3 w = Z;\n"
          "  initial #5 $display(\"pg %s %0d\", w.first().name(), w.num());\n"
          "endprogram\n"
          "checker ck;\n"
          "  e4 cv = D;\n"
          "  function automatic string nx(); return cv.next().name();\n"
          "  endfunction\n"
          "endchecker\n"
          "module t;\n"
          "  ifc i();\n"
          "  pg p();\n"
          "  ck k();\n"
          "  initial $display(\"%s %s %s\", cuf(D), i.nm(), k.nx());\n"
          "endmodule\n",
          f),
      "B A A\npg X 3\n");
}

TEST(EnumMethodReceivers, CountIsAnUnsignedIntOfThePrototype) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum {A, B, C, D} e4;\n"
                       "  typedef enum {X, Y, Z} e3;\n"
                       "  e4 a = B;\n"
                       "  e3 b = Y;\n"
                       "  initial begin\n"
                       "    $display(\"%s %s %s %s\", a.next(-1).name(),\n"
                       "      b.next(-1).name(), a.prev(-1).name(),\n"
                       "      a.next(64'h1_0000_0001).name());\n"
                       "    $display(\"%0d %0d %0d %0d\",\n"
                       "      type(a.first()) == type(e4),\n"
                       "      type(a.name()) == type(string),\n"
                       "      type(a.num()) == type(int),\n"
                       "      type(a.next()) == type(e4));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "A Y C C\n1 1 1 1\n");
}

TEST(EnumMethodReceivers, DISABLED_RealCountIsRoundedToAnInteger) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  typedef enum {A, B, C, D} e4;\n"
                       "  e4 a = B;\n"
                       "  real r = 2.5;\n"
                       "  initial\n"
                       "    $display(\"%s %s %s %s %s\", a.prev(2.0).name(),\n"
                       "      a.prev(2.5).name(), a.next(2.5).name(),\n"
                       "      a.prev(r).name(), a.next(1.4).name());\n"
                       "endmodule\n",
                       f),
            "D C A C C\n");
}

TEST(EnumMethodReceivers, DISABLED_MethodsOfAVariableDeclaredInAGenerateBlock) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef enum {X, Y, Z} e3;\n"
                 "module t;\n"
                 "  if (1) begin : g\n"
                 "    e3 gv = Y;\n"
                 "    initial #1 $display(\"%0d %0d %s %s\", gv, gv.num(),\n"
                 "                        gv.first().name(), gv.name());\n"
                 "  end\n"
                 "  for (genvar k = 0; k < 1; k++) begin : lp\n"
                 "    e3 lv = Z;\n"
                 "    initial #2 $display(\"%s %0d\", lv.prev().name(),\n"
                 "                        lv.num());\n"
                 "  end\n"
                 "  initial #3 $display(\"%s %0d\", g.gv.next().name(),\n"
                 "                      g.gv.num());\n"
                 "endmodule\n",
                 f),
      "1 3 X Y\nY 3\nZ 3\n");
}

struct ReferencedEnumeration {
  std::string_view ahead;
  std::string_view inside;
  std::string_view object;
};

constexpr std::string_view kUnitEnumeration =
    "parameter W = 3;\nenum { A = W, B = A + 4 } e;\n";
constexpr std::string_view kPackageEnumeration =
    "package p;\nparameter W = 3;\nenum { A = W, B = A + 4 } e;\n"
    "typedef type(e) t;\nendpackage\n";
constexpr std::string_view kModuleEnumeration = "enum { A = 3, B = 7 } e;\n";

constexpr ReferencedEnumeration kEnumerationReferences[] = {
    {"", "var type(e) x;\n", "x"},
    {"", "var type(A) x;\n", "x"},
    {"", "var type(e) x [2];\n", "x[1]"},
    {"", "typedef type(e) t;\nt x;\n", "x"},
    {"", "localparam type T = type(e);\nT x;\n", "x"},
    {"", "class K;\nvar type(e) f;\nendclass\nK x = new;\n", "x.f"},
    {kUnitEnumeration, "var type($unit::e) x;\n", "x"},
    {kUnitEnumeration, "var type($unit::A) x;\n", "x"},
    {kUnitEnumeration, "var type(e) x;\n", "x"},
    {kUnitEnumeration, "typedef type($unit::e) t;\nt x;\n", "x"},
    {kUnitEnumeration, "var type($unit::e) x;\nenum { C, A } e;\n", "x"},
    {kUnitEnumeration,
     "parameter W = 9;\nenum { C, A } e;\nvar type($unit::e) x;\n", "x"},
    {kPackageEnumeration, "parameter W = 9;\nvar type(p::e) x;\n", "x"},
    {kPackageEnumeration, "typedef type(p::e) t;\nt x;\n", "x"},
    {kPackageEnumeration, "parameter W = 9;\np::t x;\n", "x"},
    {kPackageEnumeration, "import p::*;\nvar type(e) x;\n", "x"},
    {kPackageEnumeration, "import p::*;\nt x;\n", "x"},
    {kPackageEnumeration, "import p::e;\nvar type(e) x;\n", "x"},
    {"class C #(int P = 1);\nstatic enum { A = P, B = P + 4 } sp;\n"
     "endclass\n",
     "var type(C#(3)::sp) x;\n", "x"},
};

std::string MethodsOf(std::string_view object) {
  return std::format(
      "{0} = {0}.first();\n"
      "$display(\"%s %0d %0d %s\", {0}.name(), {0}.next(), {0}.num(),\n"
      "         {0}.last().name());\n",
      object);
}

TEST(EnumMethodOnAReferencedType, EveryObjectHoldsTheEnumerationsConstants) {
  for (const ReferencedEnumeration& from : kEnumerationReferences) {
    const std::string kSource =
        std::format("{}module m;\n{}{}initial begin\n{}end\nendmodule\n",
                    from.ahead, from.ahead.empty() ? kModuleEnumeration : "",
                    from.inside, MethodsOf(from.object));
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "A 7 2 B\n");
  }
}

TEST(EnumMethodOnAReferencedType, VariableOfABlock) {
  for (std::string_view declared :
       {"var type(e) x;\n", "typedef type(e) t;\nt x;\n",
        "var type($unit::u) x;\n"}) {
    const std::string kSource = std::format(
        "enum {{ A = 3, B = 7 }} u;\nmodule m;\nenum {{ A = 3, B = 7 }} e;\n"
        "initial begin\n{}{}end\nendmodule\n",
        declared, MethodsOf("x"));
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "A 7 2 B\n");
  }
}

TEST(EnumMethodOnAReferencedType, PortOfTheUnitsEnumeration) {
  SimFixture f;
  EXPECT_EQ(RunCapture("enum { A = 3, B = 7 } e;\n"
                       "module sub(input var type($unit::e) p);\n"
                       "  initial #1 $display(\"%s %0d %0d %s\", p.name(),\n"
                       "                      p.next(), p.num(),\n"
                       "                      p.first().name());\n"
                       "endmodule\n"
                       "module top;\n"
                       "  var type($unit::e) x = B;\n"
                       "  sub u(x);\n"
                       "endmodule\n",
                       f),
            "B 3 2 A\n");
}

TEST(EnumMethodOnAReferencedType, GivesAClassNoConstantOfItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  enum { A = 3, B = 7 } e;\n"
                       "  class K;\n"
                       "    var type(e) f;\n"
                       "    int A = 9;\n"
                       "  endclass\n"
                       "  K h = new;\n"
                       "  initial begin\n"
                       "    h.f = h.f.last();\n"
                       "    $display(\"%s %0d\", h.f.name(), h.A);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "B 9\n");
}

TEST(EnumMethodOnAReferencedType, LeavesTheModulesConstantsToTheirOwnType) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  enum { A = 3, B = 7 } e;\n"
                 "endpackage\n"
                 "module top;\n"
                 "  var type(p::e) x;\n"
                 "  typedef type(p::e) t;\n"
                 "  enum { C = 1, A = 5, D = 6 } own;\n"
                 "  initial begin\n"
                 "    own = A;\n"
                 "    $display(\"%0d %s %0d %0d\", A, own.next().name(),\n"
                 "             own.num(), A.num());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5 D 3 3\n");
}

struct SubroutinePlace {
  std::string_view before;
  std::string_view after;
  std::string_view in_module;
  std::string_view call;
};

constexpr SubroutinePlace kSubroutinePlaces[] = {
    {"", "", "function automatic void show", "show(x)"},
    {"", "", "task automatic show", "show(x)"},
    {"function automatic void show", "endfunction\n", "", "show(x)"},
    {"package p;\nfunction automatic void show", "endfunction\nendpackage\n",
     "", "p::show(x)"},
    {"class C;\nstatic function void show", "endfunction\nendclass\n", "",
     "C::show(x)"},
    {"class O;\nclass C;\nstatic function void show",
     "endfunction\nendclass\nendclass\n", "", "O::C::show(x)"},
};

constexpr std::string_view kShowsItsFormal =
    "(output enum { A = 3, B = 7 } a);\n"
    "  a = B;\n"
    "  $display(\"%s %0d %0d %s %0d\", a.name(), a.next(), a.num(),\n"
    "           B.name(), a == B);\n"
    "  a = A;\n"
    "  $display(\"%s %0d\", a.name(), a);\n";

TEST(EnumMethodOnAnUnnamedFormal, WrittenInPlaceInEveryScope) {
  for (const SubroutinePlace& place : kSubroutinePlaces) {
    std::string source;
    if (!place.before.empty())
      source +=
          std::format("{}{}{}", place.before, kShowsItsFormal, place.after);
    source += "module m;\nint x;\n";
    if (!place.in_module.empty())
      source += std::format(
          "{}{}{}\n", place.in_module, kShowsItsFormal,
          place.in_module.starts_with("task") ? "endtask" : "endfunction");
    source += std::format(
        "initial begin\n  {};\n  $display(\"%0d\", x);\nend\nendmodule\n",
        place.call);
    SCOPED_TRACE(source);
    SimFixture f;
    EXPECT_EQ(RunCapture(source, f), "B 3 2 B 1\nA 3\n3\n");
  }
}

TEST(EnumMethodOnAnUnnamedFormal, ADefaultReadsTheScopeAroundTheSubroutine) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  localparam int B = 5;\n"
          "  int x;\n"
          "  function automatic void show(output enum { A = 3, B = 7 } a,\n"
          "                               input int n = B);\n"
          "    a = B;\n"
          "    $display(\"%0d %0d\", n, a);\n"
          "  endfunction\n"
          "  initial show(x);\n"
          "endmodule\n",
          f),
      "5 7\n");
}

TEST(EnumMethodOnAnUnnamedFormal, TakenThroughATypeReferenceInEachDirection) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  enum { A = 3, B = 7 } e = B;\n"
                 "  var type(e) x;\n"
                 "  function automatic void show(input var type(e) a);\n"
                 "    $display(\"%s %0d %0d\", a.name(), a.next(), a.num());\n"
                 "  endfunction\n"
                 "  function automatic void turn(ref var type(e) r, output var "
                 "type(e) o,\n"
                 "                               inout var type(e) io);\n"
                 "    r = r.next();\n"
                 "    o = r.last();\n"
                 "    io = io.prev();\n"
                 "    $display(\"%s %s %s\", r.name(), o.name(), io.name());\n"
                 "  endfunction\n"
                 "  initial begin\n"
                 "    var automatic type(e) y = A;\n"
                 "    show(e);\n"
                 "    turn(e, x, y);\n"
                 "    $display(\"%0d %0d %0d\", e, x, y);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "B 3 2\nA B B\n3 7 7\n");
}

TEST(EnumMethodOnAnUnnamedFormal, AFunctionsResultHasItsMethods) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module m;\n"
          "  enum { A = 3, B = 7 } e = B;\n"
          "  function automatic type(e) other(input var type(e) a);\n"
          "    return a.next();\n"
          "  endfunction\n"
          "  initial $display(\"%s %0d\", other(e).name(), other(e).num());\n"
          "endmodule\n",
          f),
      "A 2\n");
}

TEST(EnumMethodOnAnUnnamedFormal, AValueParameterHasItsMethods) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  enum { A = 3, B = 7 } e;\n"
                 "  parameter type(e) P = B;\n"
                 "  parameter enum { C = 2, D = 9 } Q = D;\n"
                 "  initial begin\n"
                 "    $display(\"%s %0d %0d\", P.name(), P.next(), P.num());\n"
                 "    $display(\"%s %0d\", Q.name(), Q.next());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "B 3 2\nD 2\n");
}

TEST(EnumMethodOnANet, ANetOfATypedefHasEveryMethod) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  typedef enum logic [2:0] { A = 1, B = 3, C = 6 } t;\n"
                 "  t v = B;\n"
                 "  wire t w;\n"
                 "  assign w = v;\n"
                 "  initial begin\n"
                 "    #1 $display(\"%s %0d %0d %0d %0d %0d\", w.name(),\n"
                 "                w.next(), w.prev(), w.first(), w.last(),\n"
                 "                w.num());\n"
                 "    v = C;\n"
                 "    #1 $display(\"%s %0d %0d\", w.name(), w.next(),\n"
                 "                w.prev(2));\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "B 6 1 1 6 3\nC 1 1\n");
}

TEST(EnumMethodOnANet, ANetWhoseTypeHasNoNameHasItsMethods) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  wire enum logic [2:0] { A = 1, B = 3, C = 6 } w, x;\n"
                 "  enum logic [3:0] { D = 2, E = 9 } v = E;\n"
                 "  wire type(v) y;\n"
                 "  assign w = B;\n"
                 "  assign x = w == B ? w.next() : A;\n"
                 "  assign y = v;\n"
                 "  initial #1 $display(\"%s %s %0d %s %0d %0d\", w.name(),\n"
                 "                      x.name(), x.num(), y.name(),\n"
                 "                      y.next(), y.num());\n"
                 "endmodule\n",
                 f),
      "B C 3 E 2 2\n");
}

TEST(EnumMethodOnANet, AnArraysElementAndAChildsNetHaveTheirMethods) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef enum logic [2:0] { A = 1, B = 3, C = 6 } t;\n"
                 "module c;\n"
                 "  wire t w;\n"
                 "  assign w = C;\n"
                 "  initial #1 $display(\"%s %0d\", w.name(), w.next());\n"
                 "endmodule\n"
                 "module m;\n"
                 "  wire t a [2];\n"
                 "  c u();\n"
                 "  assign a[0] = A;\n"
                 "  assign a[1] = B;\n"
                 "  initial #2 $display(\"%s %s %0d %s\", a[0].name(),\n"
                 "                      a[1].name(), a[1].next(),\n"
                 "                      u.w.name());\n"
                 "endmodule\n",
                 f),
      "C 1\nA B 6 C\n");
}

TEST(EnumMethodOnANet, APortExpressionsObjectHasItsMethods) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef enum logic [2:0] { A = 1, B = 3, C = 6 } t;\n"
                 "module c(.p(i), .q(o));\n"
                 "  input t i;\n"
                 "  output var t o;\n"
                 "  initial begin\n"
                 "    o = C;\n"
                 "    #1 $display(\"%s %0d %s %0d\", i.name(), i.next(),\n"
                 "                o.name(), o.prev());\n"
                 "  end\n"
                 "endmodule\n"
                 "module m;\n"
                 "  t v = A;\n"
                 "  wire t w;\n"
                 "  c u(.p(v), .q(w));\n"
                 "  initial #2 $display(\"%s\", w.name());\n"
                 "endmodule\n",
                 f),
      "A 3 C 3\nC\n");
}

TEST(EnumMethodOnANet, ACompilationUnitsNetHasItsMethods) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("typedef enum logic [2:0] { A = 1, B = 3, C = 6 } t;\n"
                 "wire t w;\n"
                 "module m;\n"
                 "  assign w = B;\n"
                 "  initial #1 $display(\"%s %0d %0d\", w.name(), w.next(),\n"
                 "                      w.num());\n"
                 "endmodule\n",
                 f),
      "B 6 3\n");
}

TEST(EnumMethodOnANet, ACompilationUnitsNetHasThemHoweverItsTypeIsWritten) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  typedef enum logic [2:0] { X = 2, Y = 5 } pt;\n"
                 "endpackage\n"
                 "import p::*;\n"
                 "typedef enum logic [2:0] { A = 1, B = 3, C = 6 } t;\n"
                 "wire $unit::t a;\n"
                 "wire pt b;\n"
                 "wire p::pt c;\n"
                 "wire enum logic [2:0] { E = 4, F = 7 } d;\n"
                 "module m;\n"
                 "  assign a = C;\n"
                 "  assign b = X;\n"
                 "  assign c = Y;\n"
                 "  assign d = E;\n"
                 "  initial #1 $display(\"%s %0d %s %0d %s %0d %s %0d\",\n"
                 "                      a.name(), a.prev(), b.name(),\n"
                 "                      b.next(), c.name(), c.prev(),\n"
                 "                      d.name(), d.next());\n"
                 "endmodule\n",
                 f),
      "C 3 X 5 Y 2 E 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(EnumMethodOnAConstant, AnswersForItsOwnModulesEnumeration) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module c;\n"
                 "  typedef enum {A = 1, B = 2} t;\n"
                 "  initial #1 $display(\"%0d %0d\", A.num(), A.next());\n"
                 "endmodule\n"
                 "module m;\n"
                 "  typedef enum {Z, A = 5, B = 7} t;\n"
                 "  c u();\n"
                 "  initial $display(\"%0d %0d\", A.num(), A.next());\n"
                 "endmodule\n",
                 f),
      "3 7\n2 2\n");
}

TEST(EnumMethodOnAConstant,
     AnswersForTheUnitsThePackagesOrTheSpecializationsEnumeration) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "typedef enum {A = 1, B = 2} ut;\n"
          "package p;\n"
          "  typedef enum {F = 1, T = 2} t;\n"
          "endpackage\n"
          "package q;\n"
          "  typedef enum {N, F = 4, T = 9} t;\n"
          "endpackage\n"
          "module c #(int W = 3);\n"
          "  import p::*;\n"
          "  enum {X = W, Y = W * 2} e;\n"
          "  initial #W $display(\"%0d %0d %0d %0d\", F.num(), F.next(), "
          "X.next(), A.num());\n"
          "endmodule\n"
          "module m;\n"
          "  import q::*;\n"
          "  enum {Q, A = 6, C} mine;\n"
          "  c #(5) u();\n"
          "  c #(7) v();\n"
          "  initial $display(\"%0d %0d %0d\", F.num(), F.next(), A.num());\n"
          "endmodule\n",
          f),
      "3 9 3\n2 2 10 2\n2 2 14 2\n");
}

TEST(EnumMethodOnAConstant, AnswersForItsBlocksEnumeration) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "module m;\n"
                "  typedef enum {A = 1, B = 2, C = 3} t;\n"
                "  initial begin\n"
                "    begin\n"
                "      typedef enum {A = 4, B = 9} t;\n"
                "      $display(\"%0d %0d %s\", A.num(), A.next(), B.name());\n"
                "    end\n"
                "    $display(\"%0d %0d %s\", A.num(), A.next(), B.name());\n"
                "  end\n"
                "  if (1) begin : g\n"
                "    enum {A = 8, D = 6} x;\n"
                "    initial #1 $display(\"%0d %0d\", A.num(), A.next());\n"
                "  end\n"
                "endmodule\n",
                f),
            "2 9 B\n3 2 B\n2 6\n");
}

TEST(EnumMethodOnAnUnnamedEnumeration, OfAPackagesOrTheUnitsObject) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "enum {U = 2, V = 5, W = 6} ue = V;\n"
          "wire enum logic [1:0] {M, N} un;\n"
          "package p;\n"
          "  enum {A = 3, B = 7} e = A, f = B;\n"
          "endpackage\n"
          "module m;\n"
          "  import p::*;\n"
          "  assign un = N;\n"
          "  initial begin\n"
          "    #1 $display(\"%s %0d %0d\", p::e.name(), p::e.next(), "
          "p::e.num());\n"
          "    $display(\"%s %0d %s\", f.name(), f.prev(), p::B.name());\n"
          "    $display(\"%s %0d %0d\", ue.name(), ue.next(), "
          "$unit::ue.prev());\n"
          "    $display(\"%s %0d\", un.name(), un.num());\n"
          "  end\n"
          "endmodule\n",
          f),
      "A 7 2\nB 3 B\nV 6 2\nN 2\n");
}

}  // namespace
