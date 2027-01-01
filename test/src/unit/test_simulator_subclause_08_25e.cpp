#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(ClassParamsSim, ABaseArgumentNamingAParameterLeftOutTakesItsDefault) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "class B #(type T = int); T x; endclass\n"
                "class D #(type A = int, type U = byte) extends B #(U); A a; "
                "endclass\n"
                "class E #(type A = int, type U = A) extends B #(U); endclass\n"
                "module t;\n"
                "  D #(shortint) d = new;\n"
                "  D #(shortint, int) g = new;\n"
                "  E #(shortint) e = new;\n"
                "  initial begin\n"
                "    d.x = 300; d.a = 70000; g.x = 300; e.x = 70000;\n"
                "    $display(\"%0d %0d %0d %0d\", d.x, d.a, g.x, e.x);\n"
                "  end\n"
                "endmodule\n",
                f),
            "44 4464 300 4464\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, ASpecializedBaseOfAPackageIsFoundWithoutAnImport) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  class B #(type T = int); T x; endclass\n"
                       "  class D #(type U = int) extends B #(U); endclass\n"
                       "endpackage\n"
                       "class E extends p::B #(byte); endclass\n"
                       "module t;\n"
                       "  E e = new;\n"
                       "  p::D #(byte) d = new;\n"
                       "  p::D i = new;\n"
                       "  initial begin\n"
                       "    e.x = 300; d.x = 300; i.x = 300;\n"
                       "    $display(\"%0d %0d %0d\", e.x, d.x, i.x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "44 44 300\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, ABaseTypeParameterTakesAClassOfAPackage) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  class B;\n"
          "    int v = 5;\n"
          "    function int f(); return v + 1; endfunction\n"
          "  endclass\n"
          "endpackage\n"
          "class Z;\n"
          "  int v = 1;\n"
          "  function int f(); return v + 1; endfunction\n"
          "endclass\n"
          "class D #(type P = Z) extends P; endclass\n"
          "module t;\n"
          "  D #(p::B) d = new;\n"
          "  D z = new;\n"
          "  initial $display(\"%0d %0d %0d %0d\", d.v, d.f(), z.v, z.f());\n"
          "endmodule\n",
          f),
      "5 6 1 2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, ABaseTypeParameterTakesASpecializationsOwnStatics) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C #(type T = bit);\n"
                       "  T x;\n"
                       "  static int n = 0;\n"
                       "  function void bump(); n++; endfunction\n"
                       "endclass\n"
                       "class D #(type P = C) extends P; endclass\n"
                       "module t;\n"
                       "  D #(C #(shortint)) a = new;\n"
                       "  D #(C #(byte)) b = new;\n"
                       "  initial begin\n"
                       "    a.bump(); a.bump(); b.bump();\n"
                       "    a.x = 70000; b.x = 300;\n"
                       "    $display(\"%0d %0d %0d\", C #(shortint)::n, C "
                       "#(byte)::n, C #()::n);\n"
                       "    $display(\"%0d %0d\", a.x, b.x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2 1 0\n4464 44\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, ASpecializationOfASubclassOfAMailboxIsAMailbox) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class M #(type T = int) extends mailbox #(T); int puts; endclass\n"
          "module t;\n"
          "  M #(byte) m;\n"
          "  byte a = 7, v;\n"
          "  initial begin\n"
          "    m = new;\n"
          "    m.puts = 3;\n"
          "    void'(m.try_put(a));\n"
          "    m.get(v);\n"
          "    $display(\"%0d %0d %0d\", m.puts, v, m.num());\n"
          "  end\n"
          "endmodule\n",
          f),
      "3 7 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, AMethodOfADefaultBaseReadsItsOwnTypeParameter) {
  EXPECT_EQ(RunAndGet("class C #(type T = byte); static T v = 70000; endclass\n"
                      "class B #(type T = shortint);\n"
                      "  function int f(); return C #(T)::v; endfunction\n"
                      "endclass\n"
                      "class D #(type T = longint) extends B; endclass\n"
                      "module t;\n"
                      "  D d = new;\n"
                      "  int r;\n"
                      "  initial r = d.f();\n"
                      "endmodule\n",
                      "r"),
            4464u);
}

TEST(ClassParamsSim, ASpecializationsPropertyOfABaseClassesTypedefHoldsIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class B;\n"
                 "  typedef struct packed { logic [3:0] a; logic b; } s_t;\n"
                 "endclass\n"
                 "class D #(int N = 1) extends B;\n"
                 "  s_t s;\n"
                 "  logic [N-1:0] n;\n"
                 "endclass\n"
                 "class G #(int W = 2); typedef int v_t; endclass\n"
                 "class H #(int N = 1) extends G #(N); v_t v; endclass\n"
                 "module t;\n"
                 "  D #(3) d = new;\n"
                 "  H #(3) h = new;\n"
                 "  initial begin\n"
                 "    d.s = 5'b10110; d.n = '1; h.v = 70000;\n"
                 "    $display(\"%0d %0d %b %0d\", d.s.a, d.s.b, d.n, h.v);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "11 0 111 70000\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, AnArraySizedByAParameterWhoseDefaultIsZero) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C #(int N = 0); int p[N]; endclass\n"
                 "module t;\n"
                 "  C #(3) c = new;\n"
                 "  initial begin\n"
                 "    c.p[0] = 1; c.p[2] = 7;\n"
                 "    $display(\"%0d %0d %0d\", c.p[0], c.p[1], c.p[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 0 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, ATypedefOfAnArrayOfATypeParameterShapesItsProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C #(type T = int);\n"
                 "  typedef T arr_t [3];\n"
                 "  arr_t a;\n"
                 "endclass\n"
                 "module t;\n"
                 "  C #(shortint) c = new;\n"
                 "  initial begin\n"
                 "    c.a[1] = 300; c.a[2] = 7;\n"
                 "    $display(\"%0d %0d %0d\", c.a[0], c.a[1], c.a[2]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "0 300 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, AStaticAssociativePropertyIndexedByAParameterHoldsKeys) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C #(type T); static int m[T]; endclass\n"
                 "module t;\n"
                 "  C #(int) c = new;\n"
                 "  initial begin\n"
                 "    c.m[3] = 5; c.m[-1] = 6;\n"
                 "    $display(\"%0d %0d %0d\", c.m.num(), c.m[3], c.m[-1]);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "2 5 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, AnIndexTypeNamedByABaseParametersTypedefHoldsKeys) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class B; typedef int S; typedef bit N; endclass\n"
                 "class C #(type T = int); int m[T]; endclass\n"
                 "class D #(type P = B) extends P;\n"
                 "  function int f();\n"
                 "    C #(S) c = new;\n"
                 "    C #(N [7:0]) d = new;\n"
                 "    c.m[3] = 1; c.m[-1] = 2; d.m[3] = 1; d.m[200] = 2;\n"
                 "    return c.m.num() * 10 + d.m.num();\n"
                 "  endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  D d = new;\n"
                 "  initial $display(\"%0d\", d.f());\n"
                 "endmodule\n",
                 f),
      "22\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, AHandleHeldThroughATypedefOfItsClassRunsItsMethods) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class A; function int g(); return 7; endfunction endclass\n"
                 "class D;\n"
                 "  typedef A a_t;\n"
                 "  a_t h;\n"
                 "  function int f(); h = new; return h.g() + 1; endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  D d = new;\n"
                 "  int r;\n"
                 "  initial begin\n"
                 "    r = d.f();\n"
                 "    $display(\"%0d %0d\", r, d.h.g());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "8 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, ANegativeParameterKeepsItsSignInAStaticMethod) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C #(int W = 1);\n"
                 "  static function int neg(); return W < 0; endfunction\n"
                 "  static function int half(); return W / 2; endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  initial $display(\"%0d %0d %0d\", C#(-5)::neg(), "
                 "C#(-5)::half(), C#(5)::neg());\n"
                 "endmodule\n",
                 f),
      "1 -2 0\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, ANegativeParameterKeepsItsSignInWhatIsComputedFromIt) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C #(int A = 4, int B = A / 2);\n"
                       "  localparam int H = A / 2;\n"
                       "  static int s = A / 2;\n"
                       "  static function int b(); return B; endfunction\n"
                       "  static function int h(); return H; endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  initial $display(\"%0d %0d %0d\", C#(-5)::b(), "
                       "C#(-5)::h(), C#(-5)::s);\n"
                       "endmodule\n",
                       f),
            "-2 -2 -2\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, AStringParameterReadInAStaticMethodStaysAString) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "class C #(string S = \"xyz\");\n"
                "  static function int len(); return S.len(); endfunction\n"
                "  static function string twice(); return {S, S}; endfunction\n"
                "endclass\n"
                "module t;\n"
                "  C #(\"ab\") c = new;\n"
                "  initial\n"
                "    $display(\"%0d %s %0d %s\", c.len(), c.twice(), "
                "C#(\"abcd\")::len(),\n"
                "             C#()::twice());\n"
                "endmodule\n",
                f),
            "2 abab 4 xyzxyz\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, ATypedefOfASpecializationTakesTheParameterItNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C #(type A = int, type B = byte, type D = bit);\n"
                       "  typedef B t;\n"
                       "endclass\n"
                       "module t;\n"
                       "  typedef C#(int, logic [4:0])::t u;\n"
                       "  typedef C#(.D(int), .B(logic [2:0]))::t n;\n"
                       "  typedef C#(int)::t d;\n"
                       "  u v; n w; d x;\n"
                       "  initial begin\n"
                       "    v = '1; w = '1; x = '1;\n"
                       "    $display(\"%0d %0d %0d\", v, w, x);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "31 7 -1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassParamsSim, DISABLED_AStructureGivenInPlaceHoldsAnAssociativeArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module top;\n"
          "  class K #(type P = int);\n"
          "    P v;\n"
          "  endclass\n"
          "  K #(struct {int s [string];}) a = new;\n"
          "  K #(struct {byte b; int s [int];}) b = new;\n"
          "  K #(struct {int s [*];}) c = new;\n"
          "  initial begin\n"
          "    a.v.s[\"one\"] = 5;\n"
          "    b.v.s[4] = 6;\n"
          "    b.v.s[9] = 8;\n"
          "    c.v.s[3] = 7;\n"
          "    $display(\"%0d %0d %0d %0d %0d %0d\", a.v.s.num(), "
          "a.v.s[\"one\"], b.v.s.num(), b.v.s[4], c.v.s.num(), c.v.s[3]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "1 5 2 6 1 7\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassTypedefOfASpecializationSim,
     APropertyHasTheSpecializationATypedefNames) {
  struct Design {
    const char* source;
    const char* output;
  };
  const Design kDesigns[] = {
      {"class h #(type u = int); u w; endclass\n"
       "module top;\n"
       "  typedef logic [4:0] a;\n"
       "  typedef h #(a) t;\n"
       "  class c; typedef t z; z v = new; endclass\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v.w = '1;\n"
       "    $display(\"%0d\", o.v.w);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"class h #(type u = int); u w; endclass\n"
       "typedef h #(logic [4:0]) t;\n"
       "class c; typedef t z; z v = new; endclass\n"
       "module top;\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v.w = '1;\n"
       "    $display(\"%0d\", o.v.w);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"package p;\n"
       "class h #(type u = int); u w; endclass\n"
       "typedef h #(logic [4:0]) t;\n"
       "class c; typedef t z; z v = new; endclass\n"
       "endpackage\n"
       "module top;\n"
       "  p::c o = new;\n"
       "  initial begin\n"
       "    o.v.w = '1;\n"
       "    $display(\"%0d\", o.v.w);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"package g; class h #(type u = int); u w; endclass endpackage\n"
       "package p;\n"
       "  import g::h;\n"
       "  typedef h #(logic [4:0]) t;\n"
       "  class c; typedef t z; z v = new; endclass\n"
       "endpackage\n"
       "package q;\n"
       "  import g::h;\n"
       "  typedef h #(logic [2:0]) t;\n"
       "  class c; typedef t z; z v = new; endclass\n"
       "endpackage\n"
       "module top;\n"
       "  p::c o = new;\n"
       "  q::c k = new;\n"
       "  initial begin\n"
       "    o.v.w = '1;\n"
       "    k.v.w = '1;\n"
       "    $display(\"%0d %0d\", o.v.w, k.v.w);\n"
       "  end\n"
       "endmodule\n",
       "31 7\n"},
      {"class h #(type u = int); u w; endclass\n"
       "typedef h #(logic [4:0]) t;\n"
       "class c; typedef t y; typedef y z; z v = new; endclass\n"
       "module top;\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v.w = '1;\n"
       "    $display(\"%0d\", o.v.w);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"class h #(int n = 2); logic [n-1:0] w; endclass\n"
       "typedef h #(8) t;\n"
       "class c; typedef t z; z v = new; endclass\n"
       "module top;\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v.w = '1;\n"
       "    $display(\"%0d\", o.v.w);\n"
       "  end\n"
       "endmodule\n",
       "255\n"},
      {"class h #(type u = int); u w; endclass\n"
       "typedef h t;\n"
       "class c; typedef t z; z v = new; endclass\n"
       "module top;\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v.w = '1;\n"
       "    $display(\"%0d\", o.v.w);\n"
       "  end\n"
       "endmodule\n",
       "-1\n"},
  };
  for (const Design& design : kDesigns) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(ClassTypedefOfASpecializationSim,
     EveryPlaceBuildsTheSpecializationATypedefNames) {
  struct Design {
    const char* source;
    const char* output;
  };
  const Design kDesigns[] = {
      {"class h #(type u = int); u w; endclass\n"
       "typedef h #(logic [4:0]) t;\n"
       "class c; typedef t z; z v; endclass\n"
       "module top;\n"
       "  c o = new;\n"
       "  initial begin\n"
       "    o.v = new;\n"
       "    o.v.w = '1;\n"
       "    $display(\"%0d\", o.v.w);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"class h #(type u = int); u w; endclass\n"
       "typedef h #(logic [4:0]) t;\n"
       "class c; typedef t z; static z v; endclass\n"
       "module top;\n"
       "  initial begin\n"
       "    c::v = new;\n"
       "    c::v.w = '1;\n"
       "    $display(\"%0d\", c::v.w);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
      {"class h #(type u = int); u w; endclass\n"
       "typedef h #(logic [4:0]) t;\n"
       "class c;\n"
       "  typedef t z;\n"
       "  function int f();\n"
       "    z v = new;\n"
       "    v.w = '1;\n"
       "    return v.w;\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  c o = new;\n"
       "  initial $display(\"%0d\", o.f());\n"
       "endmodule\n",
       "31\n"},
      {"class h #(type u = int); u w; endclass\n"
       "typedef h #(logic [4:0]) t;\n"
       "class c; typedef t z; endclass\n"
       "module top;\n"
       "  c::z v = new;\n"
       "  initial begin\n"
       "    v.w = '1;\n"
       "    $display(\"%0d\", v.w);\n"
       "  end\n"
       "endmodule\n",
       "31\n"},
  };
  for (const Design& design : kDesigns) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(ClassTypedefOfASpecializationSim, ATypedefOfABuiltInClassNamesIt) {
  struct Design {
    const char* source;
    const char* output;
  };
  const Design kDesigns[] = {
      {"class C;\n"
       "  typedef process P;\n"
       "  P p;\n"
       "  function new();\n"
       "    p = process::self();\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial begin\n"
       "    C o;\n"
       "    o = new;\n"
       "    $display(\"%0d\", o.p == process::self());\n"
       "  end\n"
       "endmodule\n",
       "1\n"},
  };
  for (const Design& design : kDesigns) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

void ExpectOutput(const std::string& source, const std::string& output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(TypeParameterNameSim, AnArgumentNamedLikeAnotherParameterKeepsItsOwnType) {
  ExpectOutput(R"(typedef logic [2:0] T;
class G #(type T = int); T v; endclass
module top;
  G #(T) g = new;
  initial begin g.v = '1; $display("%0d", g.v); end
endmodule
)",
               "7\n");
  ExpectOutput(R"(class A; int x; endclass
class B; int y; endclass
class C #(type A = int, type B = int); A a; endclass
module top;
  C #(B, A) c = new;
  initial begin
    $write("%0d ", c.a == null);
    c.a = new;
    c.a.y = 7;
    $display("%0d", c.a.y);
  end
endmodule
)",
               "1 7\n");
}

TEST(StructureTypeOfASpecializationSim, TheTypeOperatorTellsTwoApart) {
  ExpectOutput(R"(class c_t #(int K = 0, type T = int);
  typedef struct { int a; int b; } u_t;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
endclass
module t;
  localparam bit A = type(c_t#(1)::p_t) == type(c_t#(2)::p_t);
  localparam bit B = type(c_t#(1)::p_t) == type(c_t#(1, byte)::p_t);
  localparam bit C = type(c_t#(1)::p_t) == type(c_t#(.K(1))::p_t);
  localparam bit D = type(c_t#(1)::u_t) == type(c_t#(1, int)::u_t);
  initial $display("%0d %0d %0d %0d", A, B, C, D);
endmodule
)",
               "0 0 1 1\n");
}

TEST(StructureTypeOfASpecializationSim,
     ADefaultOfAnothersTypeIsGivenItsMembers) {
  ExpectOutput(R"(class c_t #(int K = 0);
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
endclass
module t;
  c_t#(1)::p_t v, j [2];
  c_t#(2)::p_t k [2];
  initial begin
    v = 8'h25;
    k = '{default: v};
    j = '{default: v};
    $display("%0h %0h, %0h %0h", k[1].a, k[1].b, j[1].a, j[1].b);
  end
endmodule
)",
               "5 5, 2 5\n");
  ExpectOutput(R"(class c_t #(int K = 0, type T = int);
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
endclass
typedef c_t#(1) one_t;
module t;
  c_t#(1)::p_t v;
  c_t#(.K(1), .T(int))::p_t j [2];
  one_t::p_t k [2];
  c_t#(1, byte)::p_t m [2];
  initial begin
    v = 8'h25;
    j = '{default: v};
    k = '{default: v};
    m = '{default: v};
    $display("%0h %0h, %0h %0h, %0h %0h", j[1].a, j[1].b, k[1].a, k[1].b,
        m[1].a, m[1].b);
  end
endmodule
)",
               "2 5, 2 5, 5 5\n");
}

TEST(StructureTypeOfASpecializationSim, OneIsOneTypeInEverySpelling) {
  ExpectOutput(R"(class c_t #(int K = 0, type T = int);
  typedef struct { int a; int b; } u_t;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
endclass
typedef c_t#(1) one_t;
module t;
  c_t#(1)::u_t v;
  c_t#(.T(int), .K(1))::u_t w;
  one_t::u_t x;
  initial begin
    v = '{1, 2};
    w = v;
    x = v;
    $display("%0d %0d, %0d %0d", w.a, w.b, x.a, x.b);
  end
endmodule
)",
               "1 2, 1 2\n");
}

TEST(StructureTypeOfASpecializationSim, DISABLED_ACastNamesItsOwnType) {
  ExpectOutput(R"(class c_t #(int K = 0, type T = int);
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
endclass
module t;
  c_t#(1)::p_t j [2];
  c_t#(2)::p_t k [2];
  c_t#(1, byte)::p_t m [2];
  initial begin
    k = '{default: c_t#(1)::p_t'(8'h25)};
    j = '{default: c_t#(1)::p_t'(8'h25)};
    m = '{default: c_t#(1)::p_t'(8'h25)};
    $display("%0h %0h, %0h %0h, %0h %0h", k[1].a, k[1].b, j[1].a, j[1].b,
        m[1].a, m[1].b);
  end
endmodule
)",
               "5 5, 2 5, 5 5\n");
  ExpectOutput(R"(class c_t #(int W = 8);
  typedef struct packed { logic [W-1:0] a; logic [W-1:0] b; } p_t;
endclass
module t;
  c_t#(4)::p_t j [2];
  c_t#(8)::p_t k [2];
  initial begin
    k = '{default: c_t#(4)::p_t'(8'h25)};
    j = '{default: c_t#(4)::p_t'(8'h25)};
    $display("%0h %0h, %0h %0h", k[1].a, k[1].b, j[1].a, j[1].b);
  end
endmodule
)",
               "25 25, 2 5\n");
}

TEST(StructureTypeOfASpecializationSim,
     DISABLED_AnInheritedTypeIsTheBaseSpecializations) {
  ExpectOutput(R"(class b_t #(int K = 0);
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
endclass
class d_t #(int L = 0) extends b_t #(1);
endclass
class e_t #(int L = 0) extends b_t #(1);
endclass
class f_t #(int L = 0) extends b_t #(2);
endclass
module t;
  localparam bit A = type(d_t#(0)::p_t) == type(e_t#(0)::p_t);
  localparam bit B = type(d_t#(0)::p_t) == type(d_t#(5)::p_t);
  localparam bit C = type(d_t#(0)::p_t) == type(f_t#(0)::p_t);
  localparam bit D = type(d_t#(0)::p_t) == type(b_t#(1)::p_t);
  initial $display("%0d %0d %0d %0d", A, B, C, D);
endmodule
)",
               "1 1 0 1\n");
}

TEST(SpecializationArgumentSim, ATypesWidthTakesTheConvertedValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(class c_t #(logic [3:0] K = 0);
  typedef logic [K:0] v_t;
  typedef struct { logic [K:0] a; } u_t;
endclass
class s_t #(byte K = 0);
  typedef logic [3 - K:0] v_t;
endclass
module t;
  c_t#(17)::v_t v;
  c_t#(1)::v_t w;
  c_t#(18)::u_t s;
  s_t#(255)::v_t n;
  initial $display("%0d %0d %0d %0d", $bits(v), $bits(w), $bits(s.a), $bits(n));
endmodule
)",
                       f),
            "2 2 3 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SpecializationArgumentSim, ATypesWidthTakesTheValueOfANamedType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef logic [1:0] two_t;
class c_t #(two_t K = 0);
  typedef logic [K:0] v_t;
endclass
class d_t #(type T = int, T K = 0);
  typedef logic [K:0] v_t;
endclass
module t;
  c_t#(5)::v_t v;
  d_t#(byte, 258)::v_t w;
  d_t#(int, 3)::v_t x;
  initial $display("%0d %0d %0d", $bits(v), $bits(w), $bits(x));
endmodule
)",
                       f),
            "2 3 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SpecializationArgumentSim, AConstantHiddenAroundTheArgumentIsNotItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(parameter int N = 7;
class c_t #(int K = 0);
  typedef struct { int a; } u_t;
  u_t u;
endclass
class d_t #(int L = 1);
  c_t #(L) v;
  function new();
    v = new;
    v.u.a = 4;
  endfunction
endclass
module t;
  localparam int L = 5;
  localparam int N = 2;
  c_t #(1) x;
  c_t #(2) y;
  d_t #(1) d;
  int r[1:4];
  for (genvar i = 1; i < 2; i++) begin : h
    localparam int L = i;
    c_t #(L) v;
    initial begin
      v = new;
      v.u.a = 1;
      #1 x = new;
      x.u = v.u;
      r[1] = x.u.a;
    end
  end
  module n;
    c_t #(N) v;
    initial begin
      v = new;
      v.u.a = 2;
      #1 y = new;
      y.u = v.u;
      r[2] = y.u.a;
    end
  endmodule
  n i_n();
  initial begin
    begin
      localparam int L = 1;
      static c_t #(L) v = new;
      v.u.a = 3;
      #2 x.u = v.u;
      r[3] = x.u.a;
    end
    d = new;
    x.u = d.v.u;
    r[4] = x.u.a;
    $display("%0d %0d %0d %0d", r[1], r[2], r[3], r[4]);
  end
endmodule
)",
                       f),
            "1 2 3 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SpecializationArgumentSim, AnInstancesTypeArgumentDecidesAnAssignment) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package p;
  typedef struct { int a; } u_t;
  typedef struct { int a; } w_t;
endpackage
module m;
  parameter type T = p::u_t;
  T x;
  p::w_t z;
  initial begin
    z.a = 5;
    x = z;
    $display("%0d", x.a);
  end
endmodule
module t;
  m #(.T(p::w_t)) i ();
endmodule
)",
                       f),
            "5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(SpecializationArgumentSim, AClassHeadersTypeArgumentDecidesAnAssignment) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(typedef struct { int a; } u_t;
typedef struct { int a; } w_t;
class c_t #(type T = u_t);
  T v;
  function void f(w_t z);
    v = z;
  endfunction
endclass
module t;
  c_t #(w_t) h = new;
  w_t z;
  initial begin
    z.a = 5;
    h.f(z);
    $display("%0d", h.v.a);
  end
endmodule
)",
                       f),
            "5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
