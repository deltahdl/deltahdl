#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

const char* const kPackageClassTypeSrc =
    "package p;\n"
    "  class C; typedef byte b; endclass\n"
    "endpackage\n"
    "package q;\n"
    "  class C #(int W = 1); typedef int U; parameter type T = int; endclass\n"
    "endpackage\n"
    "package rp;\n"
    "  p::C::b a;\n"
    "  typedef p::C::b tb;\n"
    "  tb b;\n"
    "  int pw;\n"
    "endpackage\n"
    "typedef p::C::b ub;\n"
    "class Q; typedef p::C::b qb; qb m; p::C::b n; endclass\n"
    "module n #(type V = p::C::b) (); V z; endmodule\n"
    "interface ifc; p::C::b a; typedef p::C::b tb; tb b; endinterface\n"
    "program pr;\n"
    "  p::C::b a;\n"
    "  typedef p::C::b tb;\n"
    "  tb b;\n"
    "  initial begin rp::pw = $bits(a) * 100 + $bits(b); #5; end\n"
    "endprogram\n"
    "function int uf(); p::C::b a; typedef p::C::b tb; tb b; return $bits(a) * "
    "100 + $bits(b); endfunction\n"
    "module top;\n"
    "  p::C::b y;\n"
    "  typedef p::C::b tb;\n"
    "  tb x;\n"
    "  ub u;\n"
    "  var type(p::C::b) w;\n"
    "  localparam type LV = p::C::b;\n"
    "  LV z;\n"
    "  Q qq = new;\n"
    "  n nn();\n"
    "  ifc ii();\n"
    "  pr pp();\n"
    "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14;\n"
    "  initial begin\n"
    "    r1 = $bits(y); r2 = $bits(x); r3 = $bits(u); r4 = $bits(qq.m); r5 = "
    "$bits(qq.n);\n"
    "    r6 = $bits(w); r7 = $bits(z); r8 = $bits(nn.z); r9 = "
    "$bits(q::C#(4)::U); r10 = $bits(q::C#(4)::T);\n"
    "    r11 = $bits(ii.a) * 100 + $bits(ii.b); r13 = $bits(rp::a) * 100 + "
    "$bits(rp::b); r14 = uf();\n"
    "    #1 r12 = rp::pw;\n"
    "  end\n"
    "endmodule\n";

TEST(ClassScopeResolutionSim, NestedClassFoldsItsConstantsOverTheOuterOnes) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class O;\n"
      "  localparam int K = 3;\n"
      "  class I;\n"
      "    localparam int X = K + 1;\n"
      "    static int s = K + 2;\n"
      "  endclass\n"
      "endclass\n"
      "class Q #(int K = 4);\n"
      "  localparam int L = K * 3;\n"
      "  class I #(int P = K + 1);\n"
      "    localparam int X = K + L;\n"
      "    static int s = P + L;\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  int K = 100, L = 200;\n"
      "  int r1, r2, r3, r4, r5, r6, r7;\n"
      "  initial begin\n"
      "    r1 = O::I::X; r2 = O::I::s;\n"
      "    r3 = Q#()::I#()::P; r4 = Q#()::I#()::X; r5 = Q#()::I#()::s;\n"
      "    r6 = Q#()::I#(2)::s; r7 = Q#()::I#(2)::X;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors());
  LowerRunAndCheck(f, design,
                   {{"r1", 4u},
                    {"r2", 5u},
                    {"r3", 5u},
                    {"r4", 16u},
                    {"r5", 17u},
                    {"r6", 14u},
                    {"r7", 16u}});
}

TEST(ClassScopeResolutionSim,
     NestedClassReadThroughASpecializationTakesItsArguments) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class O #(int K = 1, type T = logic [3:0]);\n"
      "  localparam int OK = K * 2;\n"
      "  class C #(int P = K + 10);\n"
      "    localparam int Q = P + OK;\n"
      "  endclass\n"
      "  class I;\n"
      "    localparam int X = K + 10;\n"
      "    localparam T IT = 100;\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8, r9;\n"
      "  initial begin\n"
      "    r1 = O#(5)::C#(2)::P; r2 = O#(5)::C#()::P;\n"
      "    r3 = O#(5)::C#(2)::Q; r4 = O#(5)::I::X;\n"
      "    r5 = O#(.T(bit [5:0]))::I::IT; r6 = O#()::C#()::P;\n"
      "    r7 = O#()::C#(3)::Q; r8 = O#(5)::C#(.P(4))::Q;\n"
      "    r9 = O#(5)::C#()::Q;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors());
  LowerRunAndCheck(f, design,
                   {{"r1", 2u},
                    {"r2", 15u},
                    {"r3", 12u},
                    {"r4", 15u},
                    {"r5", 36u},
                    {"r6", 11u},
                    {"r7", 5u},
                    {"r8", 14u},
                    {"r9", 25u}});
}

const char* const kNestedUnderASpecializationSrc =
    "class O #(type T = int, int W = 2);\n"
    "  class N;\n"
    "    T a; logic [W-1:0] w; static int cnt;\n"
    "    localparam int BT = $bits(T);\n"
    "  endclass\n"
    "  class M #(type U = int); T a; U b; endclass\n"
    "endclass\n"
    "class OD #(type T = shortint);\n"
    "  class N; T a; endclass\n"
    "endclass\n"
    "package pk;\n"
    "  typedef bit [11:0] t;\n"
    "  class PO #(type T = int); class N; T a; endclass endclass\n"
    "  PO#(shortint)::N pv;\n"
    "endpackage\n"
    "typedef O#(shortint)::N nt;\n"
    "class H; O#(shortint)::N p; endclass\n"
    "class E extends O#(shortint)::N; endclass\n"
    "O#(shortint)::N un;\n";

TEST(ClassScopeResolutionSim, NestedClassUnderASpecializationTakesItsTypes) {
  SimFixture f;
  auto* design = ElaborateSrc(
      std::string(kNestedUnderASpecializationSrc) +
          "module m;\n"
          "  O#(shortint)::N n;\n"
          "  nt t;\n"
          "  H h;\n"
          "  E e;\n"
          "  function automatic int f(O#(shortint)::N x);\n"
          "    return $bits(x.a);\n"
          "  endfunction\n"
          "  function automatic int g();\n"
          "    O#(shortint)::N v = new;\n"
          "    return $bits(v.a);\n"
          "  endfunction\n"
          "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10;\n"
          "  initial begin\n"
          "    automatic O#(shortint)::N l = new;\n"
          "    n = new; t = new; h = new; h.p = new; e = new; un = new;\n"
          "    r1 = $bits(n.a); r2 = $bits(n.w); r3 = $bits(t.a);\n"
          "    r4 = $bits(h.p.a); r5 = $bits(e.a); r6 = $bits(l.a);\n"
          "    r7 = f(n); r8 = g(); r9 = $bits(un.a);\n"
          "    r10 = $bits(n.a) + $bits(l.a);\n"
          "  end\n"
          "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors());
  LowerRunAndCheck(f, design,
                   {{"r1", 16u},
                    {"r2", 2u},
                    {"r3", 16u},
                    {"r4", 16u},
                    {"r5", 16u},
                    {"r6", 16u},
                    {"r7", 16u},
                    {"r8", 16u},
                    {"r9", 16u},
                    {"r10", 32u}});
}

TEST(ClassScopeResolutionSim, EachSpecializationHoldsItsOwnNestedClass) {
  SimFixture f;
  auto* design = ElaborateSrc(
      std::string(kNestedUnderASpecializationSrc) +
          "module m;\n"
          "  O#(shortint)::M#(byte) mm;\n"
          "  O#(int, 5)::N k;\n"
          "  OD#()::N dn;\n"
          "  O#(pk::t)::N q;\n"
          "  pk::PO#(shortint)::N pn;\n"
          "  pk::PO#(pk::t)::N pq;\n"
          "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12;\n"
          "  initial begin\n"
          "    mm = new; k = new; dn = new; q = new; pn = new; pq = new;\n"
          "    r11 = O#(shortint)::N::BT; r12 = O#()::N::BT;\n"
          "    pk::pv = new;\n"
          "    O#(shortint)::N::cnt = 3;\n"
          "    O#(int)::N::cnt = 4;\n"
          "    r1 = $bits(mm.a); r2 = $bits(mm.b); r3 = $bits(k.w);\n"
          "    r4 = $bits(dn.a); r5 = O#(shortint)::N::cnt;\n"
          "    r6 = O#(int)::N::cnt; r7 = $bits(q.a); r8 = $bits(pn.a);\n"
          "    r9 = $bits(pq.a); r10 = $bits(pk::pv.a);\n"
          "  end\n"
          "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors());
  LowerRunAndCheck(f, design,
                   {{"r1", 16u},
                    {"r2", 8u},
                    {"r3", 5u},
                    {"r4", 16u},
                    {"r5", 3u},
                    {"r6", 4u},
                    {"r7", 12u},
                    {"r8", 16u},
                    {"r9", 12u},
                    {"r10", 16u},
                    {"r11", 16u},
                    {"r12", 32u}});
}

TEST(ClassScopeResolutionSim, TypedefNamingANestedClassDeclaresItsHandle) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class P; class N; shortint a; endclass endclass\n"
      "class O #(type T = int); class N; T a; endclass endclass\n"
      "typedef P::N pt;\n"
      "typedef O#(byte)::N ot;\n"
      "module m;\n"
      "  typedef P::N mpt;\n"
      "  typedef O#(shortint)::N mot;\n"
      "  pt a; ot b; mpt c; mot d;\n"
      "  function automatic int f();\n"
      "    pt l = new;\n"
      "    ot k = new;\n"
      "    return $bits(l.a) + $bits(k.a);\n"
      "  endfunction\n"
      "  int r1, r2, r3, r4, r5;\n"
      "  initial begin\n"
      "    a = new; b = new; c = new; d = new;\n"
      "    r1 = $bits(a.a); r2 = $bits(b.a); r3 = $bits(c.a);\n"
      "    r4 = $bits(d.a); r5 = f();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors());
  LowerRunAndCheck(
      f, design,
      {{"r1", 16u}, {"r2", 8u}, {"r3", 16u}, {"r4", 16u}, {"r5", 24u}});
}

TEST(ClassScopeResolutionSim, NestedClassMethodReadsTheOuterTypeArgument) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class O #(type T = int);\n"
      "  class N;\n"
      "    function int wt(); T x; return $bits(x) * 100 + $bits(T);\n"
      "    endfunction\n"
      "    static function int st(); T y; return $bits(y) * 100 + $bits(T);\n"
      "    endfunction\n"
      "  endclass\n"
      "  class S;\n"
      "    typedef byte T;\n"
      "    function int wt(); T x; return $bits(x) * 100 + $bits(T);\n"
      "    endfunction\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  O#(shortint)::N n;\n"
      "  O#()::N d;\n"
      "  O#(shortint)::S s;\n"
      "  int r1, r2, r3, r4;\n"
      "  initial begin\n"
      "    n = new; d = new; s = new;\n"
      "    r1 = n.wt(); r2 = O#(shortint)::N::st(); r3 = d.wt();\n"
      "    r4 = s.wt();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors());
  LowerRunAndCheck(f, design,
                   {{"r1", 1616u}, {"r2", 1616u}, {"r3", 3232u}, {"r4", 808u}});
}

TEST(ClassScopeResolutionSim, PackageClassTypeDeclaresAVariable) {
  SimFixture f;
  auto* design = ElaborateSrc(kPackageClassTypeSrc, f);
  LowerRunAndCheck(f, design, {{"r1", 8u}});
}

TEST(ClassScopeResolutionSim, PackageClassTypeHasItsWidthEverywhere) {
  SimFixture f;
  auto* design = ElaborateSrc(kPackageClassTypeSrc, f);
  LowerRunAndCheck(f, design,
                   {{"r2", 8u},
                    {"r3", 8u},
                    {"r4", 8u},
                    {"r5", 8u},
                    {"r6", 8u},
                    {"r7", 8u},
                    {"r8", 8u},
                    {"r9", 32u},
                    {"r10", 32u},
                    {"r11", 808u},
                    {"r12", 808u},
                    {"r13", 808u},
                    {"r14", 808u}});
}

constexpr std::string_view kSameNamedClasses =
    "package pk;\n"
    "  typedef logic [11:0] t;\n"
    "  class K;\n"
    "    typedef byte inner; typedef t viat; typedef inner again;\n"
    "    typedef shortint sh;\n"
    "    typedef struct packed { logic [3:0] hi; inner lo; } st;\n"
    "    class NK; typedef again deep; endclass\n"
    "  endclass\n"
    "  class D extends K; typedef inner fromk; endclass\n"
    "endpackage\n"
    "package pj; class K; typedef shortint inner; endclass endpackage\n"
    "class K; typedef logic [8:0] inner; endclass\n"
    "class Q; pk::K::inner x; pj::K::inner y; K::inner z; endclass\n";

std::string InTopWithSameNamedClasses(std::string_view items) {
  return std::string(kSameNamedClasses) + "module top;\n" + std::string(items) +
         "endmodule\n";
}

TEST(ClassScopeResolutionSim, PackageClassTypeIsThatOfThePackageNamed) {
  SimFixture f;
  auto* design = ElaborateSrc(
      InTopWithSameNamedClasses(
          "  typedef pk::K::inner ta; typedef pj::K::inner tb;\n"
          "  ta a; tb b; Q q = new;\n"
          "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10;\n"
          "  initial begin\n"
          "    pk::K::inner x; pj::K::inner y; K::inner z;\n"
          "    r1 = $bits(x); r2 = $bits(y); r3 = $bits(z);\n"
          "    r4 = $bits(a); r5 = $bits(b);\n"
          "    r6 = $bits(q.x); r7 = $bits(q.y); r8 = $bits(q.z);\n"
          "    r9 = $bits(pk::K::inner); r10 = $bits(pj::K::inner);\n"
          "  end\n"),
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 8u},
                    {"r2", 16u},
                    {"r3", 9u},
                    {"r4", 8u},
                    {"r5", 16u},
                    {"r6", 8u},
                    {"r7", 16u},
                    {"r8", 9u},
                    {"r9", 8u},
                    {"r10", 16u}});
}

TEST(ClassScopeResolutionSim, PackageClassTypeNamesTheTypesAroundIt) {
  SimFixture f;
  auto* design = ElaborateSrc(
      InTopWithSameNamedClasses(
          "  typedef pk::K::viat ta; typedef pk::K::again tb;\n"
          "  typedef pk::K::NK::deep tc; typedef pk::D::fromk td;\n"
          "  ta a; tb b; tc c; td d;\n"
          "  int r1, r2, r3, r4;\n"
          "  initial begin\n"
          "    r1 = $bits(a); r2 = $bits(b); r3 = $bits(c); r4 = $bits(d);\n"
          "  end\n"),
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 12u}, {"r2", 8u}, {"r3", 8u}, {"r4", 8u}});
}

TEST(ClassScopeResolutionSim, PackageClassTypeSizesMembersCastsAndIndexes) {
  SimFixture f;
  auto* design = ElaborateSrc(
      InTopWithSameNamedClasses(
          "  typedef struct packed { pk::K::inner a; pk::K::sh b; } ts;\n"
          "  ts u;\n"
          "  int aa[pk::K::sh];\n"
          "  int r1, r2, r3, r4, r5, r6;\n"
          "  initial begin\n"
          "    var type(pk::K::inner) v;\n"
          "    struct { pk::K::inner a; pk::K::sh b; } s;\n"
          "    aa[65535] = 3;\n"
          "    r1 = $bits(u); r2 = $bits(s); r3 = pk::K::inner'(300);\n"
          "    r4 = aa[-1]; r5 = $bits(v); r6 = $bits(type(pk::K::inner));\n"
          "  end\n"),
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 24u},
                    {"r2", 24u},
                    {"r3", 44u},
                    {"r4", 3u},
                    {"r5", 8u},
                    {"r6", 8u}});
}

TEST(ClassScopeResolutionSim, PackageClassStructureTypeSelectsMembers) {
  SimFixture f;
  auto* design = ElaborateSrc(
      InTopWithSameNamedClasses(
          "  pk::K::st s = 12'ha3c; typedef pk::K::st ts; ts u = 12'h123;\n"
          "  int r1, r2, r3, r4, r5, r6;\n"
          "  initial begin\n"
          "    pk::K::st v; v = 12'h456;\n"
          "    r1 = s.hi; r2 = s.lo; r3 = u.hi; r4 = u.lo;\n"
          "    r5 = v.hi; r6 = v.lo;\n"
          "  end\n"),
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 0xau},
                    {"r2", 0x3cu},
                    {"r3", 1u},
                    {"r4", 0x23u},
                    {"r5", 4u},
                    {"r6", 0x56u}});
}

TEST(ClassScopeResolutionSim, PackageClassTypeIsComparedAsItself) {
  SimFixture f;
  auto* design = ElaborateSrc(
      InTopWithSameNamedClasses(
          "  int r1, r2, r3;\n"
          "  if (type(pk::K::inner) == type(byte)) initial r1 = 1;\n"
          "  else initial r1 = 2;\n"
          "  if (type(pk::K::inner) == type(pj::K::inner)) initial r2 = 1;\n"
          "  else initial r2 = 2;\n"
          "  initial r3 = type(pj::K::inner) == type(shortint) ? 1 : 2;\n"),
      f);
  LowerRunAndCheck(f, design, {{"r1", 1u}, {"r2", 2u}, {"r3", 1u}});
}

TEST(ClassScopeResolutionSim,
     PackageClassSpecializationTypeIsComparedAsItself) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package q;\n"
      "  class C #(int W = 1, type T = int);\n"
      "    typedef bit [W-1:0] v; typedef T u;\n"
      "  endclass\n"
      "endpackage\n"
      "module top;\n"
      "  int r1, r2, r3, r4;\n"
      "  if (type(q::C#(4)::v) == type(bit [3:0])) initial r1 = 1;\n"
      "  else initial r1 = 2;\n"
      "  if (type(q::C#(4)::v) == type(q::C#(5)::v)) initial r2 = 1;\n"
      "  else initial r2 = 2;\n"
      "  if (type(q::C#(.W(), .T(byte))::u) == type(byte)) initial r3 = 1;\n"
      "  else initial r3 = 2;\n"
      "  var type(q::C#(4)::v) x;\n"
      "  initial r4 = $bits(x);\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 1u}, {"r2", 2u}, {"r3", 1u}, {"r4", 4u}});
}

TEST(ClassScopeResolutionSim, TypeReferenceTakesTheSpecializationsArguments) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package q;\n"
      "  class C #(int W = 1, type T = int);\n"
      "    typedef bit [W-1:0] v; typedef T u;\n"
      "  endclass\n"
      "  class D; typedef byte b; endclass\n"
      "  typedef bit [3:0] nib;\n"
      "endpackage\n"
      "class E #(type T = int, int W = 1); static int w = W; endclass\n"
      "class C #(int W = 1, type T = int);\n"
      "  typedef bit [W-1:0] v; typedef T u;\n"
      "endclass\n"
      "module top;\n"
      "  localparam int P = 8'h35;\n"
      "  typedef bit [3:0] nib4;\n"
      "  localparam struct packed { bit [3:0] hi; bit [3:0] lo; } SP = 8'h35;\n"
      "  var type(q::C#(P)::v) a;\n"
      "  var type(q::C#(P[3:0])::v) b;\n"
      "  var type(q::C#(P[0])::v) c;\n"
      "  var type(q::C#(P[0 +: 3])::v) d;\n"
      "  var type(q::C#(P[5 -: 2])::v) e;\n"
      "  var type(q::C#(SP.lo[1:0])::v) g;\n"
      "  var type(q::C#(1, nib4 [1:0])::u) h;\n"
      "  var type(q::C#(1, bit [1:0][2:0])::u) i;\n"
      "  var type(q::C#(1, q::nib)::u) j;\n"
      "  var type(q::C#(1, q::nib [2:0])::u) k;\n"
      "  var type(q::C#(1, q::D::b)::u) l;\n"
      "  var type(C#(P[3:0])::v) m;\n"
      "  var type(C#(1, byte)::u) n;\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14;\n"
      "  initial begin\n"
      "    r1 = $bits(a); r2 = $bits(b); r3 = $bits(c); r4 = $bits(d);\n"
      "    r5 = $bits(e); r6 = $bits(g); r7 = $bits(h); r8 = $bits(i);\n"
      "    r9 = $bits(j); r10 = $bits(k); r11 = $bits(l); r12 = $bits(m);\n"
      "    r13 = $bits(n); r14 = E#(type(a), 4)::w;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 53u},
                    {"r2", 5u},
                    {"r3", 1u},
                    {"r4", 5u},
                    {"r5", 3u},
                    {"r6", 1u},
                    {"r7", 8u},
                    {"r8", 6u},
                    {"r9", 4u},
                    {"r10", 12u},
                    {"r11", 8u},
                    {"r12", 5u},
                    {"r13", 8u},
                    {"r14", 4u}});
}

TEST(ClassScopeResolutionSim,
     AStaticArrayPropertyIsReachedThroughAPackageOrAnEnclosingClass) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  typedef enum {ON, OFF} sw_e;\n"
          "  class D;\n"
          "    static int di [2] = '{4, 5};\n"
          "    static sw_e ds [2] = '{OFF, ON};\n"
          "    static int dm [2][2];\n"
          "    static int dd [];\n"
          "    static sw_e dx = OFF;\n"
          "  endclass\n"
          "endpackage\n"
          "module t;\n"
          "  class O;\n"
          "    class I;\n"
          "      static int na [2] = '{1, 2};\n"
          "    endclass\n"
          "  endclass\n"
          "  int s;\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d\", p::D::di[1], p::D::ds[0],\n"
          "             $size(p::D::di));\n"
          "    p::D::di[0] = 9;\n"
          "    p::D::dm[1][0] = 3;\n"
          "    p::D::dd = new[3];\n"
          "    p::D::dd[2] = 6;\n"
          "    O::I::na[0] = 4;\n"
          "    $display(\"%0d %0d %0d %0d\", p::D::di[0], p::D::dm[1][0],\n"
          "             p::D::dd.size(), p::D::dd[2]);\n"
          "    s = 0;\n"
          "    foreach (p::D::di[i]) s += p::D::di[i];\n"
          "    $display(\"%0d %0d\", s, p::D::di.sum());\n"
          "    $display(\"%0d %0d\", O::I::na[0], $size(O::I::na));\n"
          "    $display(\"%p %p %p %p %p\", p::D::di, p::D::ds, p::D::dm,\n"
          "             O::I::na, p::D::dx);\n"
          "  end\n"
          "endmodule\n",
          f),
      "5 1 2\n9 3 3 6\n14 14\n4 2\n"
      "'{9, 5} '{OFF, ON} '{'{0, 0}, '{3, 0}} '{4, 2} OFF\n");
}

TEST(ClassScopeResolutionSim,
     ANestedClassOfAPackageIsReachedPastAModuleClassOfTheSameName) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  class O;\n"
          "    class I;\n"
          "      static int sc = 7;\n"
          "      static int ia [3] = '{7, 8, 9};\n"
          "      class J;\n"
          "        static int jx = 1;\n"
          "      endclass\n"
          "    endclass\n"
          "  endclass\n"
          "endpackage\n"
          "module t;\n"
          "  class O;\n"
          "    class I;\n"
          "      static int na [2] = '{1, 2};\n"
          "      static int sc = 5;\n"
          "    endclass\n"
          "  endclass\n"
          "  initial begin\n"
          "    $display(\"%0d %0d %0d %0d\", p::O::I::sc, p::O::I::ia[1],\n"
          "             $size(p::O::I::ia), p::O::I::J::jx);\n"
          "    p::O::I::sc = 3;\n"
          "    p::O::I::ia[2] = 6;\n"
          "    p::O::I::J::jx = 2;\n"
          "    $display(\"%0d %p %0d\", p::O::I::sc, p::O::I::ia,\n"
          "             p::O::I::J::jx);\n"
          "    $display(\"%0d %0d\", O::I::sc, O::I::na[1]);\n"
          "  end\n"
          "endmodule\n",
          f),
      "7 8 3 1\n3 '{7, 8, 6} 2\n5 2\n");
}

TEST(ClassScopeResolutionSim,
     AnEnumPropertyReachedThroughAPackageOrAnEnclosingClassTakesItsMethods) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  typedef enum {ON, OFF} sw_e;\n"
          "  class D;\n"
          "    static sw_e dx = OFF;\n"
          "  endclass\n"
          "  class O;\n"
          "    class I;\n"
          "      typedef enum {RED, BLUE, GREEN} col_e;\n"
          "      static col_e ic = BLUE;\n"
          "    endclass\n"
          "  endclass\n"
          "endpackage\n"
          "module t;\n"
          "  class O;\n"
          "    class I;\n"
          "      typedef enum {LO, HI} lh_e;\n"
          "      static lh_e nx = HI;\n"
          "    endclass\n"
          "  endclass\n"
          "  initial begin\n"
          "    $display(\"%s %s %s\", p::D::dx.name(), p::O::I::ic.name(),\n"
          "             O::I::nx.name());\n"
          "    $display(\"%s %0d %0d\", p::O::I::ic.next().name(),\n"
          "             p::D::dx.first(), p::D::dx.next());\n"
          "  end\n"
          "endmodule\n",
          f),
      "OFF BLUE HI\nGREEN 0 0\n");
}

TEST(ClassScopeResolutionSim,
     ANestedClassLocalParamOfAPackageTypeTakesItsWidth) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p; typedef logic [3:0] nib_t; endpackage\n"
                 "module m;\n"
                 "  class Outer;\n"
                 "    class Inner; localparam p::nib_t N = 5'h1F; endclass\n"
                 "  endclass\n"
                 "  initial $display(\"%0d\", Outer::Inner::N);\n"
                 "endmodule\n",
                 f),
      "15\n");
}

TEST(ClassScopeResolutionSim,
     ANestedClassReadsRealAndFourStateOuterParameters) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  class Outer #(real R = 1.5, logic [3:0] X = 4'b1x0z);\n"
                 "    class Inner;\n"
                 "      static function real r(); return R; endfunction\n"
                 "      static function logic [3:0] x(); return X; "
                 "endfunction\n"
                 "    endclass\n"
                 "  endclass\n"
                 "  initial $display(\"%0.1f %b\", Outer#()::Inner::r(), "
                 "Outer#()::Inner::x());\n"
                 "endmodule\n",
                 f),
      "1.5 1x0z\n");
}

TEST(ClassScopeResolutionSim, ANestedClassComparesTheOuterTypeParameter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  class Outer #(type T = int);\n"
                 "    class Inner;\n"
                 "      static function bit same(); "
                 "return type(T) == type(int); endfunction\n"
                 "    endclass\n"
                 "  endclass\n"
                 "  initial $display(\"%0d %0d\", Outer#()::Inner::same(), "
                 "Outer#(byte)::Inner::same());\n"
                 "endmodule\n",
                 f),
      "1 0\n");
}

TEST(ClassScopeResolutionSim,
     AClassTwoScopesBelowASpecializationReadsItsParameter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  class Outer #(int P = 1);\n"
                 "    class Mid;\n"
                 "      class Leaf; function int get(); return P; "
                 "endfunction endclass\n"
                 "    endclass\n"
                 "  endclass\n"
                 "  Outer#(2)::Mid::Leaf h;\n"
                 "  initial begin h = new; $display(\"%0d\", h.get()); end\n"
                 "endmodule\n",
                 f),
      "2\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ClassScopeResolutionSim, AHandleOfAClassTwoScopesDownTakesThatClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                "package p;\n"
                "  class Outer;\n"
                "    class Inner; int v = 3; endclass\n"
                "    class Mid; class Leaf; int v = 4; endclass endclass\n"
                "  endclass\n"
                "endpackage\n"
                "class Top;\n"
                "  class Mid; class Leaf; int v = 5; endclass endclass\n"
                "endclass\n"
                "p::Outer::Inner h1;\n"
                "p::Outer::Mid::Leaf h2;\n"
                "Top::Mid::Leaf h3;\n"
                "$unit::Top::Mid::Leaf h4;\n"
                "module m;\n"
                "  Top::Mid::Leaf h5;\n"
                "  p::Outer::Mid::Leaf h6;\n"
                "  $unit::Top::Mid::Leaf h7;\n"
                "  function automatic int get(Top::Mid::Leaf a);\n"
                "    return a.v;\n"
                "  endfunction\n"
                "  initial begin\n"
                "    h1 = new; h2 = new; h3 = new; h4 = new; h5 = new; "
                "h6 = new; h7 = new;\n"
                "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", h1.v, h2.v, "
                "h3.v, h4.v, h5.v, h6.v, get(h5), h7.v);\n"
                "  end\n"
                "endmodule\n",
                f),
            "3 4 5 5 5 4 5 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ClassScopeResolutionSim, APackagesClassGivesItsStaticAssociativeArrays) {
  for (const char* cls : {"pk::C", "pk::D"}) {
    std::string src =
        "package pk;\n"
        "  class C;\n"
        "    static int a[int] = '{1: 10, 5: 50};\n"
        "    static int s[string] = '{\"k\": 3, \"m\": 4};\n"
        "  endclass\n"
        "  class D extends C; endclass\n"
        "endpackage\n"
        "module t;\n"
        "  int b[int], n, m, k;\n"
        "  int c[string];\n"
        "  string w;\n"
        "  initial begin\n"
        "    $display(\"%0d %0d\", @::a[5], @::s[\"m\"]);\n"
        "    @::a[7] = 70; @::s[\"z\"] = 9;\n"
        "    $display(\"%0d %0d %0d %0d\", @::a.num(), @::s.num(),\n"
        "             @::a.exists(7), @::s.exists(\"q\"));\n"
        "    n = @::a.first(k); m = @::s.first(w);\n"
        "    $display(\"%0d %0d %0d %s\", n, k, m, w);\n"
        "    foreach (@::a[i]) $write(\"%0d:%0d \", i, @::a[i]);\n"
        "    foreach (@::s[i]) $write(\"%s:%0d \", i, @::s[i]);\n"
        "    $display(\"\");\n"
        "    b = @::a; c = @::s;\n"
        "    $display(\"%0d %0d %0d %0d\", b.num(), b[7], c.num(), "
        "c[\"z\"]);\n"
        "    @::a.delete(1); @::s.delete(\"k\");\n"
        "    $display(\"%0d %0d\", @::a.num(), @::s.num());\n"
        "    b.delete(5); c.delete(\"m\");\n"
        "    b[3] = 30; c[\"q\"] = 6;\n"
        "    @::a = b; @::s = c;\n"
        "    $display(\"%0d %0d %0d %0d\", @::a.num(), @::a[3], @::s.num(), "
        "@::s[\"q\"]);\n"
        "    @::a.delete(); @::s.delete();\n"
        "    $display(\"%0d %0d\", @::a.num(), @::s.num());\n"
        "  end\n"
        "endmodule\n";
    for (size_t at = src.find('@'); at != std::string::npos;
         at = src.find('@')) {
      src.replace(at, 1, cls);
    }
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f),
              "50 4\n3 3 1 0\n1 1 1 k\n1:10 5:50 7:70 k:3 m:4 z:9 \n"
              "3 70 3 9\n2 2\n3 30 3 6\n0 0\n")
        << cls;
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(ClassScopeResolutionSim,
     AWriteToAnElementOfAPackagesClassRunsItsReadersAgain) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  class C;\n"
                       "    static int a[int] = '{1: 10, 5: 50};\n"
                       "    static int s[string] = '{\"k\": 3, \"m\": 4};\n"
                       "  endclass\n"
                       "  class D extends C; endclass\n"
                       "endpackage\n"
                       "module t;\n"
                       "  always_comb $display(\"a %0d at %0t\", "
                       "pk::C::a[5], $time);\n"
                       "  always_comb $display(\"s %0d at %0t\", "
                       "pk::D::s[\"m\"], $time);\n"
                       "  initial begin\n"
                       "    #1 pk::C::a[5] = 51;\n"
                       "    #1 pk::D::s[\"m\"] = 41;\n"
                       "    #1 pk::D::a[5] = 52;\n"
                       "    #1 pk::C::a[1] = 11;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "a 50 at 0\ns 4 at 0\na 51 at 1\ns 41 at 2\na 52 at 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ClassScopeResolutionSim,
     ArraysOfTheObjectAClassScopedHandleHoldsAreItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  class PA; int q[$]; endclass\n"
                       "  class PC; static PA sp; endclass\n"
                       "  PA v;\n"
                       "endpackage\n"
                       "class A;\n"
                       "  int q[$];\n"
                       "  int aa[int];\n"
                       "  A h;\n"
                       "endclass\n"
                       "class C;\n"
                       "  static A sp;\n"
                       "endclass\n"
                       "module t;\n"
                       "  C c;\n"
                       "  initial begin\n"
                       "    c = new;\n"
                       "    C::sp = new;\n"
                       "    C::sp.aa[5] = 7;\n"
                       "    c.sp.aa[6] = 9;\n"
                       "    c.sp.h = new;\n"
                       "    C::sp.h.q.push_back(4);\n"
                       "    pk::PC::sp = new;\n"
                       "    pk::PC::sp.q.push_back(5);\n"
                       "    pk::v = new;\n"
                       "    pk::v.q.push_back(6);\n"
                       "    $display(\"%0d %0d %0d %0d\", C::sp.aa[6], "
                       "c.sp.aa[5], C::sp.aa.num(), c.sp.h.q[0]);\n"
                       "    $display(\"%0d %0d %0d\", C::sp.h.q.size(), "
                       "pk::PC::sp.q[0], pk::v.q[0]);\n"
                       "    $display(\"%p\", C::sp.aa);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "9 7 2 4\n1 5 6\n'{5:7, 6:9}\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim,
     EventsAndSyncObjectsOfTheObjectAClassScopedHandleHoldsAreItsOwn) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class A;\n"
                 "  event e;\n"
                 "  mailbox m;\n"
                 "  semaphore s;\n"
                 "endclass\n"
                 "class C;\n"
                 "  static A sp;\n"
                 "endclass\n"
                 "module t;\n"
                 "  C c;\n"
                 "  int v, got;\n"
                 "  initial begin\n"
                 "    c = new;\n"
                 "    C::sp = new;\n"
                 "    C::sp.m = new;\n"
                 "    C::sp.s = new(1);\n"
                 "    C::sp.m.put(4);\n"
                 "    void'(c.sp.m.try_get(v));\n"
                 "    got = C::sp.s.try_get(1);\n"
                 "    $display(\"%0d %0d %0d %0d\", v, C::sp.m.num(), "
                 "got > 0, c.sp.s.try_get(1));\n"
                 "    fork\n"
                 "      begin @(C::sp.e); $display(\"a %0t\", $time); end\n"
                 "      #5 -> c.sp.e;\n"
                 "    join\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "4 0 1 0\na 5\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassScopeResolutionSim,
     ASuperclassPropertyNamedThroughItsClassIsTheObjects) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package q;\n"
                 "  class P; int x = 5; endclass\n"
                 "endpackage\n"
                 "class Other; static int s = 3; endclass\n"
                 "class B;\n"
                 "  typedef enum {E0, E1} e_t;\n"
                 "  static int s = 2;\n"
                 "  int x;\n"
                 "  protected int px = 6;\n"
                 "endclass\n"
                 "class D extends B;\n"
                 "  function void show();\n"
                 "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", B::x, B::px,\n"
                 "             super.x, x, B::s, B::E1, Other::s);\n"
                 "  endfunction\n"
                 "  function void put(int v); B::x = v; endfunction\n"
                 "endclass\n"
                 "class N #(int K = 1); int x; endclass\n"
                 "class E extends N #(4);\n"
                 "  function int get(); return N#(4)::x; endfunction\n"
                 "  function void put(int v); N#(4)::x = v; endfunction\n"
                 "endclass\n"
                 "class F extends q::P;\n"
                 "  function int get(); return q::P::x; endfunction\n"
                 "  function void put(int v); q::P::x = v; endfunction\n"
                 "endclass\n"
                 "module t;\n"
                 "  D d = new;\n"
                 "  E e = new;\n"
                 "  F g = new;\n"
                 "  initial begin\n"
                 "    d.x = 9;\n"
                 "    d.show();\n"
                 "    d.put(7);\n"
                 "    e.x = 8;\n"
                 "    $display(\"%0d %0d\", d.x, e.get());\n"
                 "    e.put(11);\n"
                 "    $display(\"%0d %0d\", e.x, g.get());\n"
                 "    g.put(12);\n"
                 "    $display(\"%0d\", g.x);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "9 6 9 9 2 1 3\n7 8\n11 5\n12\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
