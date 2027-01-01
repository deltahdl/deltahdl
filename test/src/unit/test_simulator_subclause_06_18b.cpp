#include <gtest/gtest.h>

#include <format>
#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kArrayTypedefs =
    "  typedef int fix_t [5];\n"
    "  typedef int dyn_t [];\n"
    "  typedef int que_t [$];\n"
    "  typedef int map_t [string];\n"
    "  fix_t v;\n"
    "  fix_t g = '{1, 2, 3, 4, 5};\n"
    "  dyn_t d;\n"
    "  que_t c;\n"
    "  map_t m;\n";

constexpr std::string_view kFill =
    "  function automatic void fill();\n"
    "    v[2] = 3;\n"
    "    d = new[3];\n"
    "    d[1] = 6;\n"
    "    c.push_back(5);\n"
    "    m[\"k\"] = 4;\n"
    "  endfunction\n";

constexpr std::string_view kArraysPrinted = "3 5 4 3 6 1 5 1 4\n";

std::string ArrayReads(std::string_view prefix) {
  return std::format(
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", {0}v[2],\n"
      "        $size({0}v), {0}g[3], $size({0}d), {0}d[1], {0}c.size(),\n"
      "        {0}c[0], {0}m.num(), {0}m[\"k\"]);\n",
      prefix);
}

std::string ModuleCallingFill(std::string_view import, std::string_view call,
                              std::string_view reads) {
  return std::format(
      "module t;\n{}  initial begin\n    {}();\n{}  end\nendmodule\n", import,
      call, reads);
}

TEST(ScopeArrayTypedefSim, APackagesOwnVariableTakesItsTypedefsDimensions) {
  const std::string kPackage =
      std::format("package q;\n{}{}endpackage\n", kArrayTypedefs, kFill);
  const std::string kModules[] = {
      ModuleCallingFill("", "q::fill", ArrayReads("q::")),
      ModuleCallingFill("  import q::*;\n", "fill", ArrayReads("")),
      ModuleCallingFill("  import q::v, q::g, q::d, q::c, q::m, q::fill;\n",
                        "fill", ArrayReads("")),
  };
  for (const std::string& mod : kModules) {
    SimFixture f;
    EXPECT_EQ(RunCapture(kPackage + mod, f), kArraysPrinted) << mod;
    EXPECT_FALSE(f.has_errors) << mod;
  }
}

TEST(ScopeArrayTypedefSim, AUnitsOwnVariableTakesItsTypedefsDimensions) {
  const std::string kSrc = std::format(
      "{}{}{}", kArrayTypedefs, kFill,
      ModuleCallingFill("", "fill", ArrayReads("") + ArrayReads("$unit::")));
  SimFixture f;
  EXPECT_EQ(RunCapture(kSrc, f), std::format("{0}{0}", kArraysPrinted));
  EXPECT_FALSE(f.has_errors);
}

TEST(ScopeClassTypedefSim, AUnitOrPackageVariableOfAClassTypedefHoldsAnObject) {
  const std::string kSrc =
      "package q;\n"
      "  class QC; int m = 6; endclass\n"
      "  class QX #(type T = int);\n"
      "    T v;\n"
      "    function int w(); return $bits(v); endfunction\n"
      "  endclass\n"
      "  class QP; class N; shortint a; endclass endclass\n"
      "  class QO #(type T = int); class N; T a; endclass endclass\n"
      "  typedef QC qct;\n"
      "  typedef qct qctt;\n"
      "  typedef QX #(logic [6:0]) qxt;\n"
      "  typedef QP::N qpt;\n"
      "  typedef QO#(byte)::N qot;\n"
      "  qct a = new;\n"
      "  qctt a2 = new;\n"
      "  qxt b = new;\n"
      "  qxt b2;\n"
      "  qpt c = new;\n"
      "  qot d = new;\n"
      "  qct e;\n"
      "endpackage\n"
      "package r;\n"
      "  typedef q::QC rct;\n"
      "  typedef q::QO#(shortint)::N rot;\n"
      "  typedef q::QP::N rpt;\n"
      "  rct a = new;\n"
      "  rot d = new;\n"
      "  rpt c = new;\n"
      "endpackage\n"
      "class C; int m = 4; endclass\n"
      "class X #(type T = int);\n"
      "  T v;\n"
      "  function int w(); return $bits(v); endfunction\n"
      "endclass\n"
      "class P; class N; shortint a; endclass endclass\n"
      "class O #(type T = int); class N; T a; endclass endclass\n"
      "typedef C ct;\n"
      "typedef ct ctt;\n"
      "typedef X #(logic [6:0]) xt;\n"
      "typedef P::N pt;\n"
      "typedef O#(byte)::N ot;\n"
      "typedef q::QC uqt;\n"
      "ct a = new;\n"
      "ctt a2 = new;\n"
      "xt b = new;\n"
      "xt b2;\n"
      "pt c = new;\n"
      "ot d = new;\n"
      "ct e;\n"
      "uqt f = new;\n"
      "module m;\n"
      "  initial begin\n"
      "    b2 = new; q::b2 = new;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d\", a.m, a2.m,\n"
      "        $bits(b.v), b.w(), b2.w(), $bits(c.a), $bits(d.a), e == null,\n"
      "        f.m);\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d %0d\", q::a.m, q::a2.m,\n"
      "        $bits(q::b.v), q::b.w(), q::b2.w(), $bits(q::c.a),\n"
      "        $bits(q::d.a), q::e == null);\n"
      "    $display(\"%0d %0d %0d\", r::a.m, $bits(r::d.a), $bits(r::c.a));\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCapture(kSrc, f),
            "4 4 7 7 7 16 8 1 6\n6 6 7 7 7 16 8 1\n6 16 16\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ScopeClassTypedefSim, AClassTypedefReadInAMethodTakesItsType) {
  const std::string kSrc =
      "class Q #(int W = 4, type T = int);\n"
      "  typedef logic [W-1:0] V;\n"
      "  typedef T U;\n"
      "  typedef byte B;\n"
      "  typedef U UU;\n"
      "  typedef byte BA [2];\n"
      "  typedef bit [3:0] NB;\n"
      "  function int wv(); V v; return $bits(v) * 100 + $bits(V);\n"
      "  endfunction\n"
      "  function int wu(); UU u; return $bits(u) * 100 + $bits(UU);\n"
      "  endfunction\n"
      "  function int wa(); BA a; return $bits(a) * 100 + $bits(BA);\n"
      "  endfunction\n"
      "  function int wl();\n"
      "    typedef int B;\n"
      "    B b;\n"
      "    return $bits(b) * 100 + $bits(B);\n"
      "  endfunction\n"
      "  function int ws();\n"
      "    B b = -1; U u = -1; NB n = 15;\n"
      "    return (b < 0) + 10 * (u < 0) + 100 * (n > 0);\n"
      "  endfunction\n"
      "  function V rv(); return '1; endfunction\n"
      "  function B rb(); return 300; endfunction\n"
      "  static function int sb();\n"
      "    B b; U u;\n"
      "    return $bits(b) * 1000000 + $bits(B) * 10000 + $bits(u) * 100 +\n"
      "           $bits(U);\n"
      "  endfunction\n"
      "endclass\n"
      "class D extends Q #(12, shortint);\n"
      "  function int wd();\n"
      "    B b; U u; V v;\n"
      "    return $bits(b) * 1000000 + $bits(B) * 10000 + $bits(u) * 100 +\n"
      "           $bits(v);\n"
      "  endfunction\n"
      "endclass\n"
      "module m;\n"
      "  Q#(12, shortint) q; D d; Q#() g;\n"
      "  initial begin\n"
      "    q = new; d = new; g = new;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", q.wv(), q.wu(), q.wa(),\n"
      "             q.wl(), q.ws(), Q#(12, shortint)::sb(), d.wd());\n"
      "    $display(\"%0d %0d %0d %0d %0d\", g.wv(), g.wu(), g.wa(), g.ws(),\n"
      "             Q#()::sb());\n"
      "    $display(\"%0d %0d %0d\", q.rv(), q.rb(), g.rv());\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCapture(kSrc, f),
            "1212 1616 1616 3232 111 8081616 8081612\n"
            "404 3232 1616 111 8083232\n"
            "4095 44 15\n");
  EXPECT_FALSE(f.has_errors);
}

struct Design {
  std::string_view source;
  std::string_view output;
};

void ExpectOutputs(std::span<const Design> designs) {
  for (const Design& design : designs) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string(design.source), f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(ScopeClassTypedefSim, ATypedefNamesASpecializationOfTheUnitsClass) {
  constexpr Design kDesigns[] = {
      {R"(class K #(type T = int); typedef T y; T x; endclass
class V #(int W = 1); logic [W-1:0] x; endclass
class C; int z = 7; endclass
localparam int W = 6;
module top; typedef logic [6:0] u; typedef K #(u)::y t; t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(v)); end
endmodule
)",
       "127 7\n"},
      {R"(class K #(type T = int); typedef T y; T x; endclass
class V #(int W = 1); logic [W-1:0] x; endclass
class C; int z = 7; endclass
localparam int W = 6;
module top; typedef K #(C) t; t v;
  initial begin v = new; v.x = new; $display("%0d", v.x.z); end
endmodule
)",
       "7\n"},
      {R"(class K #(type T = int); typedef T y; T x; endclass
class V #(int W = 1); logic [W-1:0] x; endclass
class C; int z = 7; endclass
localparam int W = 6;
module top; typedef K #(byte) t; t v;
  initial begin v = new; v.x = '1; $display("%0d", v.x); end
endmodule
)",
       "-1\n"},
      {R"(class K #(type T = int); typedef T y; T x; endclass
class V #(int W = 1); logic [W-1:0] x; endclass
class C; int z = 7; endclass
localparam int W = 6;
module top; typedef V #(W) t; t v;
  initial begin v = new; v.x = '1; $display("%0d", v.x); end
endmodule
)",
       "63\n"},
      {R"(class K #(type T = int); typedef T y; T x; endclass
class V #(int W = 1); logic [W-1:0] x; endclass
class C; int z = 7; endclass
localparam int W = 6;
module top; typedef V #(W + 1) t; t v;
  initial begin v = new; v.x = '1; $display("%0d", v.x); end
endmodule
)",
       "127\n"},
      {R"(class V #(int W = 1); logic [W-1:0] x; endclass
class K #(type T = int); T x; endclass
class C; int z = 7; endclass
module top; typedef K #($unit::C) t; t v;
  initial begin v = new; v.x = new; $display("%0d", v.x.z); end
endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ScopeClassTypedefSim, ATypedefNamesTheUnitsClassOrAnImportedOne) {
  constexpr Design kDesigns[] = {
      {R"(class C; int z = 7; endclass
module top; typedef $unit::C t; t v;
  initial begin v = new; $display("%0d %0d", v.z, v == null); end
endmodule
)",
       "7 0\n"},
      {R"(package pk; class C; int z = 7; endclass
endpackage
module top; import pk::*; typedef C t; t v;
  initial begin v = new; $display("%0d %0d", v.z, v == null); end
endmodule
)",
       "7 0\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ScopeClassTypedefSim,
     AnArrayTypedefHoldsHandlesOfTheUnitsOrAPackagesClass) {
  constexpr Design kDesigns[] = {
      {R"(class V #(int W = 1); logic [W-1:0] x; endclass
class K #(type T = int); T x; endclass
class C; int z = 7; endclass
module top; typedef $unit::C t [2]; t v;
  initial begin v[1] = new; $display("%0d", v[1].z); end
endmodule
)",
       "7\n"},
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass
endpackage
module top; typedef pk::C t [2]; t v;
  initial begin v[1] = new; $display("%0d", v[1].z); end
endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ScopeClassTypedefSim, AStructuresMemberNamesAPackagesClass) {
  constexpr Design kDesigns[] = {
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass
endpackage
module top; typedef struct {pk::C c; int a;} t; t v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
)",
       "7\n"},
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass
endpackage
module top; typedef struct {pk::V #(4) c; int a;} t; t v;
  initial begin v.c = new; v.c.x = '1; $display("%0d", v.c.x); end
endmodule
)",
       "15\n"},
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass
endpackage
module top; import pk::*; typedef struct {C c; int a;} t; t v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
)",
       "7\n"},
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass
endpackage
module top; import pk::*; typedef struct {V #(4) c; int a;} t; t v;
  initial begin v.c = new; v.c.x = '1; $display("%0d", v.c.x); end
endmodule
)",
       "15\n"},
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass
endpackage
module top; typedef struct {pk::C c;} s; typedef struct {s x; int a;} t; t v;
  initial begin v.x.c = new; $display("%0d", v.x.c.z); end
endmodule
)",
       "7\n"},
      {R"(package pk; class C; int z = 7; endclass
  typedef C D;
endpackage
module top; typedef struct {pk::D c; int a;} t; t v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ScopeClassTypedefSim, AStructuresMemberNamesATypeOfTheUnit) {
  constexpr Design kDesigns[] = {
      {R"(class K #(type T = int); typedef T y; T x; endclass
class V #(int W = 1); logic [W-1:0] x; endclass
class C; int z = 7; endclass
localparam int W = 6;
module top; typedef logic [6:0] u; typedef struct {V #(4) c; u a;} t; t v;
  initial begin v.a = '1; v.c = new; v.c.x = '1;
    $display("%0d %0d", v.a, v.c.x); end
endmodule
)",
       "127 15\n"},
      {R"(typedef logic [6:0] u;
module top; typedef struct {$unit::u c; int a;} t; t v;
  initial begin v.c = '1; $display("%0d", v.c); end
endmodule
)",
       "127\n"},
      {R"(class C; int z = 7; endclass
typedef C D;
module top; typedef struct {$unit::D c; int a;} t; t v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
)",
       "7\n"},
      {R"(class O; class C; int z = 7; endclass endclass
module top; typedef struct {$unit::O::C c; int a;} t; t v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
)",
       "7\n"},
      {R"(class O; class C; int z = 7; endclass endclass
module top; typedef struct {O::C c; int a;} t; t v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
)",
       "7\n"},
      {R"(interface class I; pure virtual function int f(); endclass
class C implements I;
  virtual function int f(); return 7; endfunction
endclass
module top; typedef struct {$unit::I c; int a;} t; t v; C l = new;
  initial begin v.c = l; $display("%0d", v.c.f()); end
endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ScopeClassTypedefSim, AHandleIsCopiedOutOfAStructuresMember) {
  constexpr Design kDesigns[] = {
      {R"(class C; int z = 7; endclass
module top; typedef struct {$unit::C c; int a;} t; t v; C l;
  initial begin v.a = 3; v.c = new; l = v.c;
    $display("%0d %0d %0d %0d", v.c == null, l == null, v.a,
             l == null ? -1 : l.z); end
endmodule
)",
       "0 0 3 7\n"},
      {R"(class C; int z = 7; endclass
module top; typedef struct {$unit::C c; int a;} t; t v; C l = new;
  initial begin v.c = l; l = v.c; $display("%0d %0d", l == null, v.c.z); end
endmodule
)",
       "0 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ScopeClassTypedefSim,
     DISABLED_AVariableOfAPackagesClassTypedefHoldsAnObject) {
  constexpr Design kDesigns[] = {
      {R"(package pk; class C; int z = 7; endclass
endpackage
module top; typedef pk::C t; t v;
  initial begin v = new; $display("%0d %0d", v.z, v == null); end
endmodule
)",
       "7 0\n"},
      {R"(package pk; class C; int z = 7;
  function int f(); return z; endfunction endclass
endpackage
module top; typedef pk::C t; t v;
  initial begin v = new; v.z = 9; $display("%0d %0d", v.f(), v.z); end
endmodule
)",
       "9 9\n"},
      {R"(package pk; class C; int z = 7; endclass
endpackage
typedef pk::C t;
module top; t v;
  initial begin v = new; $display("%0d %0d", v.z, v == null); end
endmodule
)",
       "7 0\n"},
      {R"(package pk; class C; int z = 7; endclass
endpackage
module top; typedef pk::C t;
  initial begin automatic t v = new; $display("%0d %0d", v.z, v == null); end
endmodule
)",
       "7 0\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(ScopeClassTypedefSim,
     DISABLED_APropertyIsReadBehindAStructureOfAnObjectOrAnArrayMember) {
  constexpr Design kDesigns[] = {
      {R"(class C; int z = 7; endclass
module top; typedef struct {$unit::C c; int a;} t;
  class H; t v; endclass H h = new;
  initial begin h.v.c = new; $display("%0d", h.v.c.z); end
endmodule
)",
       "7\n"},
      {R"(class C; int z = 7; endclass
module top; typedef struct {$unit::C c [2]; int a;} t; t v;
  initial begin v.c[1] = new; $display("%0d", v.c[1].z); end
endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
