#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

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

TEST(TypeTakenThroughAPortSim, AStringAndARealWrittenInPlaceStayWhatTheyAre) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef string t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v = "abc"; $display("%s %0d", v, v.len()); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "abc 3\n"},
      {R"(interface i; typedef real t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v = 1.5; $display("%g", v); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "1.5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, AMemberWrittenInPlaceKeepsItsType) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef struct { struct { logic [3:0] a; logic [7:0] b; }
    x; int k; } t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v.x.b = 200; v.x.a = 5; $display("%0d %0d", v.x.a, v.x.b); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "5 200\n"},
      {R"(interface i; typedef struct { logic [3:0] a [2]; } t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v.a[1] = 9; $display("%0d", v.a[1]); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "9\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, TwoInstancesOfOneInterfaceGiveOneType) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [4:0] t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i a(); i b(); sub s(a); sub u(b); endmodule
)",
       "31 5\n31 5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, ItsNameIsThatOfTheTypeItStandsFor) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [6:0] u; typedef u t;
    typedef logic [5:0] o; endinterface
module sub(i p);
  typedef p.t t; typedef p.u r; typedef p.o o; t v;
  initial $display("%0d %0d %0d", $typename(t) == $typename(r),
    $typename(v) == $typename(t), $typename(t) == $typename(o));
endmodule
module top; i n(); sub s(n); endmodule
)",
       "1 1 0\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     AVariableOfTheInterfaceTakesItsValueThroughThePort) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [6:0] u; typedef u t; t w; endinterface
module sub(i p);
  initial begin p.w = '1; $display("%0d", p.w); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127\n"},
      {R"(interface i; typedef enum { Y, N } r; typedef r t; r w; endinterface
module sub(i p); typedef p.t t; t v; assign p.w = v; initial begin v = v.last();
    #1 $display("%s %s", v.name(), p.w.name()); end endmodule
module top; i n(); sub s(n); endmodule
)",
       "N N\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     ItMayTakeTheInterfacesNameBesideTypesOfTheModule) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [6:0] u; typedef u t; endinterface
module sub(i p);
  typedef logic [1:0] u; typedef p.t t; t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
      {R"(interface i; typedef logic [2:0] n; typedef enum n { A = 1, B = 6 } t;
    endinterface
module sub(i p);
  typedef logic [1:0] u; typedef logic [1:0] n; typedef logic C; typedef p.t t;
    t v;
  initial begin v = v.last(); $display("%s %0d %0d", v.name(), v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6 3\n"},
      {R"(interface i; typedef u; typedef u t; typedef logic [6:0] u;
    endinterface
module sub(i p);
  typedef logic [1:0] u; typedef logic [1:0] n; typedef logic C; typedef p.t t;
    t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
      {R"(interface i; typedef logic [6:0] u; typedef u t; endinterface
module sub(i p);
  typedef logic [1:0] u; typedef logic [1:0] n; typedef logic C;
    if (1) begin : g typedef p.t t; t v; initial begin v='1;
    #1 $display("g %0d", v); end end typedef p.t t; t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\ng 127\n"},
      {R"(interface i; typedef logic [6:0] u; typedef u d [2]; typedef d t [3];
    endinterface
module sub(i p);
  typedef logic [1:0] u; typedef logic [1:0] n; typedef logic C; typedef p.t t;
    t v;
  initial begin v[2][1] = 99; $display("%0d %0d", v[2][1], $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "99 42\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, AnIndexIsCastToTheInterfacesIndexType) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [3:0] n; typedef int t [n]; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v[20] = 3; $display("%0d %0d", v.exists(4), v.num()); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "1 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     ALocalTypeParameterIsNotTheModulesTypeOfItsName) {
  constexpr Design kDesigns[] = {
      {R"(interface i; localparam type T = logic [6:0]; typedef T t;
    endinterface
module sub(i p); typedef logic [1:0] T; typedef logic u; typedef p.t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, AHandleMayStandAloneOrBehindAnotherMember) {
  constexpr Design kDesigns[] = {
      {R"(class V #(int W = 1); logic [W-1:0] x; endclass
class K #(type T = int); T x; endclass
class C; int z = 7; endclass
interface i; typedef struct {V #(4) c;} t; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v.c = new; v.c.x = '1; $display("%0d", v.c.x); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "15\n"},
      {R"(class V #(int W = 1); logic [W-1:0] x; endclass
class K #(type T = int); T x; endclass
class C; int z = 7; endclass
interface i; typedef logic [6:0] u;
  typedef struct {u a; V #(4) c;} t; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v.c = new; v.c.x = '1; $display("%0d", v.c.x); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "15\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, AClassOfAPackageIsNamedByAnImportOrItsPackage) {
  constexpr Design kDesigns[] = {
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass endpackage
interface i; import pk::*; typedef struct {V #(4) c; int a;} t; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v.c = new; v.c.x = '1; $display("%0d", v.c.x); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "15\n"},
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass endpackage
interface i; typedef struct {pk::C c; int a;} t; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass endpackage
interface i; import pk::*; typedef C t; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v = new; $display("%0d", v.z); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, AnArrayOrAQueueMayHoldHandles) {
  constexpr Design kDesigns[] = {
      {R"(package pk; class C; int z = 7; endclass
  class V #(int W = 1); logic [W-1:0] x; endclass endpackage
interface i; import pk::*; typedef C t [2]; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v[1] = new; $display("%0d", v[1].z); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
      {R"(class V #(int W = 1); logic [W-1:0] x; endclass
class K #(type T = int); T x; endclass
class C; int z = 7; endclass
interface i; typedef C t [2]; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v[1] = new; $display("%0d", v[1].z); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
      {R"(class V #(int W = 1); logic [W-1:0] x; endclass
class K #(type T = int); T x; endclass
class C; int z = 7; endclass
interface i; typedef C t [$]; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v.push_back(null); v[0] = new; $display("%0d", v[0].z); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, AStructureMayHoldAClassOfTheInterface) {
  constexpr Design kDesigns[] = {
      {R"(interface i; class C; int z = 7; endclass
  typedef struct {C c; int a;} t; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, AClassIsNotTheModulesTypedefOfItsName) {
  constexpr Design kDesigns[] = {
      {R"(class C; int z = 7;
  function int f(); return z + 1; endfunction endclass
interface i; typedef struct {C c; int a;} t; endinterface
module sub(i p); typedef logic C; typedef p.t w; w v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
      {R"(class C; int z = 7;
  function int f(); return z + 1; endfunction endclass
interface i; typedef C t; endinterface
module sub(i p); typedef logic C; typedef p.t w; w v;
  initial begin v = new; $display("%0d", v.z); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
      {R"(interface i; class C; int x = 7; endclass typedef C t; endinterface
module sub(i p);
  typedef logic [1:0] u; typedef logic [1:0] n; typedef logic C;
  typedef p.t t; t v;
  initial begin v = new; $display("%0d", v.x); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
      {R"(interface i; class C; typedef logic [6:0] y; endclass
  typedef C::y t; endinterface
module sub(i p);
  typedef logic [1:0] u; typedef logic [1:0] n; typedef logic C;
  typedef p.t t; t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, DISABLED_TheConnectedInstancesParameterSizesIt) {
  constexpr Design kDesigns[] = {
      {R"(interface i #(int W = 1); typedef logic [W-1:0] t; endinterface
module sub #(int D = 0) (interface p);
  typedef p.t t; t v;
  initial begin v = '1; #D $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i #(3) a(); i #(6) b(); sub #(1) s(.p(a)); sub #(2) u(.p(b));
    endmodule
)",
       "7 3\n63 6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_TypesOfOneNameInTwoInterfacesKeepTheirSizes) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef logic [4:0] t; endinterface
interface j; typedef logic [8:0] t; endinterface
module sub #(int D = 0) (interface p);
  typedef p.t t; t v;
  initial begin v = '1; #D $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i a(); j b(); sub #(1) s(.p(a)); sub #(2) u(.p(b)); endmodule
)",
       "31 5\n511 9\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_AnEnumerationInAStructureHasItsMethods) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef struct { enum logic [2:0] { A = 1, B = 6 } m;
    int k; } t; endinterface
module sub(i p);
  typedef p.t t; t v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int n = 0; n < s.len(); n++) if (s[n] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6 1\n"},
      {R"(interface i; int q; endinterface
module sub(i p);
  typedef struct { enum logic [2:0] { A = 1, B = 6 } m; int k; } t; t v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int n = 0; n < s.len(); n++) if (s[n] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6 1\n"},
      {R"(interface i; int q; endinterface
module sub(i p);
  typedef enum logic [2:0] { A = 1, B = 6 } e; typedef struct { e m; int k; } t;
    t v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int n = 0; n < s.len(); n++) if (s[n] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_AnEnumerationInAStructureBehindThePortHasItsMethods) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef enum logic [2:0] { A = 1, B = 6 } e;
    typedef struct { e m; int k; } t; t w; typedef e x; x y; endinterface
module sub(i p);
  initial begin p.w.m = p.w.m.last(); $display("%s %0d", p.w.m.name(), p.w.m);
    p.y = p.y.last(); $display("%s", p.y.name()); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6\nB\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, DISABLED_AStructureIsCopiedOutOfTheInterface) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef struct { int a; string s; } t; t w; endinterface
module sub(i p); typedef p.t t; t v; initial begin p.w.a = 5; v = p.w;
    $display("%0d", v.a); end endmodule
module top; i n(); sub s(n); endmodule
)",
       "5\n"},
      {R"(interface i; typedef struct { int a; string s; } r; typedef r t; r w;
    endinterface
module sub(i p); typedef p.t t; t v; initial begin p.w.a = 5; v = p.w;
    $display("%0d", v.a); end endmodule
module top; i n(); sub s(n); endmodule
)",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, DISABLED_AConstantOfTheInterfaceSizesIt) {
  constexpr Design kDesigns[] = {
      {R"(interface i; localparam int W = 6; typedef logic [W-1:0] t;
    endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "63 6\n"},
      {R"(interface i; typedef logic [6:0] u; typedef logic [$bits(u)-1:0] t;
    endinterface
module sub(i p);
  typedef logic [1:0] u; typedef logic [1:0] n; typedef logic C; typedef p.t t;
    t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_ATypeFromOutsideTheInterfaceSizesItUnderOneName) {
  constexpr Design kDesigns[] = {
      {R"(typedef logic [6:0] u;
interface i; typedef u t; endinterface
module sub(i p);
  typedef logic [1:0] u; typedef logic [1:0] n; typedef logic C; typedef p.t t;
    t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
      {R"(package pk; typedef logic [6:0] u; endpackage
interface i import pk::*; (); typedef u t; endinterface
module sub(i p); typedef logic [1:0] u; typedef p.t t; t v; initial begin v='1;
    $display("%0d %0d", v, $bits(t)); end endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
      {R"(package pk; typedef logic [6:0] u; endpackage
interface i; import pk::u; typedef u t; endinterface
module sub(i p);
  typedef logic [1:0] u; typedef logic [1:0] n; typedef logic C; typedef p.t t;
    t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_AnEnumerationTheInterfaceNamesHasItsMethodsInAStructure) {
  constexpr Design kDesigns[] = {
      {R"(interface i; typedef enum logic [2:0] { A = 1, B = 6 } e;
    typedef struct { e m; int k; } t; endinterface
module sub(i p);
  typedef p.t t; t v;
  string s; int found;
  initial begin
    v.m = v.m.last();
    s = $sformatf("%p", v);
    for (int n = 0; n < s.len(); n++) if (s[n] == "B") found++;
    $display("%s %0d %0d", v.m.name(), v.m, found);
  end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "B 6 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, DISABLED_ATypeParameterOfTheInterfaceSizesIt) {
  constexpr Design kDesigns[] = {
      {R"(interface i #(type T = logic [6:0]); typedef T t; endinterface
module sub(i p); typedef p.t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
      {R"(interface i #(type T = logic [6:0]); typedef T t; endinterface
module sub(i p); typedef logic [1:0] T; typedef logic u; typedef p.t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
      {R"(interface i #(type T = logic [2:0]); typedef T t; endinterface
module sub(interface p); typedef p.t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(logic [6:0]) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
      {R"(interface i #(type T = logic [2:0]); typedef T t; endinterface
module sub(interface p); typedef logic [1:0] T; typedef logic u; typedef p.t w;
    w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(logic [6:0]) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
      {R"(interface i #(type T = logic [6:0]); typedef T t; endinterface
module sub(i p);
  typedef p.t t; t v;
  initial begin v = '1; $display("%0d %0d", v, $bits(t)); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "127 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim, DISABLED_ATypeParameterInTheBodySizesIt) {
  constexpr Design kDesigns[] = {
      {R"(interface i; parameter type T = logic [2:0]; typedef T t; endinterface
module sub(interface p); typedef p.t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(.T(logic [6:0])) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
      {R"(interface i; parameter type T = logic [2:0]; typedef T t; endinterface
module sub(interface p); typedef logic [1:0] T; typedef logic u; typedef p.t w;
    w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(.T(logic [6:0])) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_ATypeBuiltFromATypeParameterIsSizedByIt) {
  constexpr Design kDesigns[] = {
      {R"(interface i #(type T = logic [2:0]); typedef struct packed {T a;} t;
    endinterface
module sub(interface p); typedef p.t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(logic [6:0]) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
      {R"(interface i #(type T = logic [2:0]); typedef struct packed {T a;} t;
    endinterface
module sub(interface p); typedef logic [1:0] T; typedef logic u; typedef p.t w;
    w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(logic [6:0]) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
      {R"(interface i #(type T = logic [2:0]); typedef T u; typedef u t;
    endinterface
module sub(interface p); typedef p.t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(logic [6:0]) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
      {R"(interface i #(type T = logic [2:0]); typedef T u; typedef u t;
    endinterface
module sub(interface p); typedef logic [1:0] T; typedef logic u; typedef p.t w;
    w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(logic [6:0]) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
      {R"(interface i #(type T = logic [2:0]); localparam type L = T;
    typedef L t; endinterface
module sub(interface p); typedef p.t w; w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(logic [6:0]) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
      {R"(interface i #(type T = logic [2:0]); localparam type L = T;
    typedef L t; endinterface
module sub(interface p); typedef logic [1:0] T; typedef logic u; typedef p.t w;
    w v;
  initial begin v = '1; $display("%0d %0d", v, $bits(w)); end
endmodule
module top; i #(logic [6:0]) n(); sub s(.p(n)); endmodule
)",
       "127 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_AClassOfTheUnitIsNotTheModulesClassOfItsName) {
  constexpr Design kDesigns[] = {
      {R"(class C; int z = 7;
  function int f(); return z + 1; endfunction endclass
interface i; typedef struct {C c; int a;} t; endinterface
module sub(i p); class C; int z = 9; endclass typedef p.t w; w v;
  initial begin v.c = new; $display("%0d", v.c.z); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypeTakenThroughAPortSim,
     DISABLED_AClassOfTheInterfaceIsNotTheModulesClassOfItsName) {
  constexpr Design kDesigns[] = {
      {R"(interface i; class C; int x = 7; endclass typedef C t; endinterface
module sub(i p); class C; int y = 3; endclass typedef p.t t; t v; C c;
  initial begin v = new; c = new; $display("%0d %0d", v.x, c.y); end
endmodule
module top; i n(); sub s(n); endmodule
)",
       "7 3\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
