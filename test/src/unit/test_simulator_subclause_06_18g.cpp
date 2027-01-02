#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct TakenType {
  std::string_view ahead;
  std::string_view declared;
  std::string_view run;
  std::string_view output;
};

constexpr std::string_view kLikeNamed =
    "typedef logic [1:0] u; typedef logic [1:0] n; typedef logic e;"
    " typedef logic r; typedef logic d;";

std::string DesignOf(const TakenType& taken, std::string_view own) {
  std::string source(taken.ahead);
  source.append("interface i; ").append(taken.declared);
  source.append(" endinterface\nmodule sub(i p); ").append(own);
  source.append(" typedef p.t w; w v;\n  initial begin ").append(taken.run);
  source.append(" end\nendmodule\nmodule top; i n(); sub s(n); endmodule\n");
  return source;
}

void ExpectRuns(const std::string& source, std::string_view output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

void ExpectTaken(std::span<const TakenType> types) {
  for (const TakenType& taken : types) {
    ExpectRuns(DesignOf(taken, ""), taken.output);
    ExpectRuns(DesignOf(taken, kLikeNamed), taken.output);
  }
}

constexpr std::string_view kFill =
    "v = '1; $display(\"%0d %0d\", v, $bits(w));";

TEST(InterfaceTypeOfOwnNamesSim, AVectorNamedInTheInterfaceKeepsItsWidth) {
  constexpr TakenType kTypes[] = {
      {"", "typedef logic [6:0] u; typedef u t;", kFill, "127 7\n"},
      {"", "typedef logic [6:0] u; typedef u n; typedef n t;", kFill,
       "127 7\n"},
      {"", "typedef logic [3:0] n; typedef n [1:0] t;", kFill, "255 8\n"},
      {"", "typedef u; typedef u t; typedef logic [6:0] u;", kFill, "127 7\n"},
      {"", "typedef logic signed [6:0] u; typedef u t;",
       "v = -3; $display(\"%0d %0d\", v, v < 0);", "-3 1\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, ARealAStringAndAnObjectStayWhatTheyAre) {
  constexpr TakenType kTypes[] = {
      {"", "typedef real r; typedef r t;", "v = 1.5; $display(\"%0.2f\", v);",
       "1.50\n"},
      {"", "typedef string u; typedef u t;",
       "v = \"abc\"; $display(\"%s %0d\", v, v.len());", "abc 3\n"},
      {"class C; int x = 7; endclass\n", "typedef C u; typedef u t;",
       "v = new; $display(\"%0d\", v.x);", "7\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, AnArraysElementKeepsItsType) {
  constexpr TakenType kTypes[] = {
      {"", "typedef logic [3:0] n; typedef n t [3];",
       "v[1] = '1; $display(\"%0d %0d\", v[1], $bits(w));", "15 12\n"},
      {"", "typedef logic [3:0] d [2]; typedef d t [3];",
       "v[2][1] = 9; $display(\"%0d %0d\", v[2][1], $bits(w));", "9 24\n"},
      {"", "typedef logic [3:0] n; typedef n d [2]; typedef d t;",
       "v[1] = '1; $display(\"%0d %0d\", v[1], $bits(w));", "15 8\n"},
      {"", "typedef logic [3:0] n; typedef n t [$];",
       "v.push_back('1); $display(\"%0d %0d\", v[0], v.size());", "15 1\n"},
      {"", "typedef logic [3:0] n; typedef n t [];",
       "v = new[2]; v[1] = '1; $display(\"%0d %0d\", v[1], v.size());",
       "15 2\n"},
      {"", "typedef logic [3:0] n; typedef n t [string];",
       "v[\"k\"] = '1; $display(\"%0d %0d\", v[\"k\"], v.num());", "15 1\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, AnIndexTypeOfTheInterfaceIndexesTheArray) {
  constexpr TakenType kTypes[] = {
      {"", "typedef logic [3:0] n; typedef int t [n];",
       "v[4'd9] = 3; v[4'd1] = 5;"
       " $display(\"%0d %0d %0d\", v.exists(4'd9), v.exists(4'd8), v.num());",
       "1 0 2\n"},
      {"", "typedef string u; typedef int t [u];",
       "v[\"k\"] = 3; $display(\"%0d %0d\", v.exists(\"k\"), v.num());",
       "1 1\n"},
      {"", "typedef logic [3:0] n; typedef int t [type(n)];",
       "v[4'd9] = 3; $display(\"%0d %0d\", v.exists(4'd9), v.num());", "1 1\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, AStructuresMembersKeepTheirTypes) {
  constexpr TakenType kTypes[] = {
      {"", "typedef logic [3:0] n; typedef struct packed {n a; n b;} t;", kFill,
       "255 8\n"},
      {"", "typedef struct {logic [3:0] a; logic [7:0] b;} r; typedef r t;",
       "v.a = 5; v.b = 200; $display(\"%0d %0d\", v.a, v.b);", "5 200\n"},
      {"",
       "typedef struct {logic [3:0] a; logic [7:0] b;} r;"
       " typedef struct {r x; int k;} t;",
       "v.x.a = 5; v.x.b = 200; v.k = 7;"
       " $display(\"%0d %0d %0d\", v.x.a, v.x.b, v.k);",
       "5 200 7\n"},
      {"", "typedef logic [3:0] d [2]; typedef struct {d x; int k;} t;",
       "v.x[1] = 9; v.k = 7; $display(\"%0d %0d\", v.x[1], v.k);", "9 7\n"},
      {"", "typedef logic [6:0] u; typedef struct {u a = 7'd99;} t;",
       "$display(\"%0d %0d\", v.a, $bits(w));", "99 7\n"},
      {"",
       "typedef logic [3:0] n; typedef union packed {n a; logic [3:0] b;} t;",
       "v.a = '1; $display(\"%0d %0d\", v.b, $bits(w));", "15 4\n"},
      {"",
       "typedef enum logic [2:0] {A = 1, B = 6} e;"
       " typedef struct {e m; int k;} t;",
       "v.k = 7; $display(\"%0d %0d\", v.k, $bits(v.m));", "7 3\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, AnEnumerationKeepsItsConstantsAndItsBase) {
  constexpr TakenType kTypes[] = {
      {"", "typedef enum logic [2:0] {A = 1, B = 6} e; typedef e t;",
       "v = v.last(); $display(\"%s %0d %0d\", v.name(), v, $bits(w));",
       "B 6 3\n"},
      {"", "typedef logic [2:0] n; typedef enum n {A = 1, B = 6} t;",
       "v = v.last(); $display(\"%s %0d %0d\", v.name(), v, $bits(w));",
       "B 6 3\n"},
      {"",
       "typedef logic [2:0] n; typedef n u; typedef enum u {A = 1, B = 6} e;"
       " typedef e t;",
       "v = v.last(); $display(\"%s %0d %0d\", v.name(), v, $bits(w));",
       "B 6 3\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, ANameTheInterfaceImportsIsThePackages) {
  constexpr std::string_view kPackage =
      "package pk; typedef logic [6:0] u; endpackage\n";
  constexpr TakenType kTypes[] = {
      {kPackage, "import pk::*; typedef u t;", kFill, "127 7\n"},
      {kPackage, "import pk::u; typedef u t;", kFill, "127 7\n"},
      {kPackage, "import pk::*; typedef u n; typedef struct packed {n a;} t;",
       kFill, "127 7\n"},
      {kPackage, "typedef pk::u t;", kFill, "127 7\n"},
      {"typedef logic [6:0] u;\n", "typedef u t;", kFill, "127 7\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, AnImportedBaseSizesTheEnumeration) {
  constexpr TakenType kTypes[] = {
      {"package pk; typedef logic [2:0] n; endpackage\n",
       "import pk::*; typedef enum n {A = 1, B = 6} t;",
       "v = v.last(); $display(\"%s %0d %0d\", v.name(), v, $bits(w));",
       "B 6 3\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, ATypeOfAClassOfTheInterfaceIsFollowed) {
  constexpr TakenType kTypes[] = {
      {"",
       "class C; typedef logic [6:0] y; typedef y z; endclass"
       " typedef C::z t;",
       kFill, "127 7\n"},
      {"class K #(type T = int); T x; endclass\n",
       "typedef logic [6:0] u; typedef K #(u) t;",
       "v = new; v.x = '1; $display(\"%0d\", v.x);", "127\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, ATypeOperatorReadsTheInterfacesNames) {
  constexpr TakenType kTypes[] = {
      {"", "typedef logic [6:0] u; typedef type(u) t;", kFill, "127 7\n"},
      {"", "logic [6:0] r; typedef type(r) t;", kFill, "127 7\n"},
      {"", "typedef logic [6:0] u; u r; typedef type(r) t;", kFill, "127 7\n"},
      {"", "typedef type(logic [6:0]) t;", kFill, "127 7\n"},
      {"", "logic [3:0] r [2]; typedef type(r) t;",
       "v[1] = '1; $display(\"%0d %0d\", v[1], $bits(w));", "15 8\n"},
      {"",
       "logic [6:0] r; class C; typedef type(r) y; endclass typedef C::y t;",
       kFill, "127 7\n"},
      {"logic [6:0] x;\n", "typedef type(x) t;", kFill, "127 7\n"},
      {"", "logic [6:0] r; typedef type(r + 1) t;",
       "v = 9; $display(\"%0d %0d\", v, $bits(w));", "9 32\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, AClassArgumentIsReadInTheInterface) {
  constexpr std::string_view kClasses =
      "class K #(type T = int); typedef T y; T x; endclass\n"
      "class V #(int W = 1); logic [W-1:0] x; endclass\n"
      "class C; int z = 7; endclass\n"
      "localparam int W = 6;\n";
  constexpr TakenType kTypes[] = {
      {kClasses, "typedef logic [6:0] u; typedef K #(u)::y t;", kFill,
       "127 7\n"},
      {kClasses, "typedef K #(C) t;",
       "v = new; v.x = new; $display(\"%0d\", v.x.z);", "7\n"},
      {kClasses, "typedef K #(byte) t;",
       "v = new; v.x = '1; $display(\"%0d\", v.x);", "-1\n"},
      {kClasses, "typedef logic [6:0] u; typedef struct {V #(4) c; u a;} t;",
       "v.a = '1; v.c = new; v.c.x = '1; $display(\"%0d %0d\", v.a, v.c.x);",
       "127 15\n"},
      {kClasses, "typedef V #(W) t;",
       "v = new; v.x = '1; $display(\"%0d\", v.x);", "63\n"},
      {kClasses, "typedef V #(W + 1) t;",
       "v = new; v.x = '1; $display(\"%0d\", v.x);", "127\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, AFixedSizeNamedInTheUnitIsNoIndexType) {
  constexpr TakenType kTypes[] = {
      {"localparam int N = 3;\n", "typedef logic [3:0] n; typedef n t [N];",
       "v[2] = '1; $display(\"%0d %0d %0d\", v[2], $bits(w), $size(v));",
       "15 12 3\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, ATypeParameterStandsForItsType) {
  constexpr TakenType kTypes[] = {
      {"", "localparam type T = logic [6:0]; typedef T t;", kFill, "127 7\n"},
      {"", "typedef logic [6:0] u; localparam type T = u; typedef T t;", kFill,
       "127 7\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, AnOverriddenTypeParameterSizesTheType) {
  constexpr std::string_view kSub =
      "module sub(i p); typedef p.t w; initial $display(\"%0d\", $bits(w));\n"
      "endmodule\n"
      "module top; i #(logic [6:0]) n(); sub s(n); endmodule\n";
  ExpectRuns(std::string("interface i #(type T = logic [2:0]); typedef T t;"
                         " endinterface\n")
                 .append(kSub),
             "7\n");
  ExpectRuns(std::string("interface i; parameter type T = logic [2:0];"
                         " typedef T t; endinterface\n")
                 .append(kSub),
             "7\n");
}

TEST(InterfaceTypeOfOwnNamesSim, AStructureMayHoldAHandle) {
  constexpr std::string_view kClasses =
      "class C; int z = 7; endclass\n"
      "class K #(type T = int); T x; endclass\n"
      "class V #(int W = 1); logic [W-1:0] x; endclass\n"
      "package pk; class P; int z = 9; endclass endpackage\n";
  constexpr std::string_view kMake = "v.c = new; $display(\"%0d\", v.c.z);";
  constexpr std::string_view kFillMember =
      "v.c = new; v.c.x = '1; $display(\"%0d\", v.c.x);";
  constexpr TakenType kTypes[] = {
      {kClasses, "typedef struct {C c; int a;} t;", kMake, "7\n"},
      {kClasses, "import pk::*; typedef struct {P c; int a;} t;", kMake, "9\n"},
      {kClasses, "typedef struct {V #(4) c; int a;} t;", kFillMember, "15\n"},
      {kClasses, "typedef struct {V c; int a;} t;", kFillMember, "1\n"},
      {kClasses, "typedef struct {K #(byte) c; int a;} t;", kFillMember,
       "-1\n"},
      {kClasses, "typedef logic [6:0] u; typedef struct {K #(u) c; int a;} t;",
       kFillMember, "127\n"},
      {kClasses, "typedef struct {C c;} r; typedef struct {r x; int a;} t;",
       "v.x.c = new; $display(\"%0d\", v.x.c.z);", "7\n"},
      {kClasses, "typedef struct {C c; int a;} r; typedef r t [2];",
       "v[1].c = new; $display(\"%0d\", v[1].c.z);", "7\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, AHandleMayBeGivenTheStructureThatHoldsIt) {
  constexpr std::string_view kClass =
      "class K #(type T = int); T x; int n = 7; endclass\n";
  constexpr std::string_view kRun =
      "v.k = 5; v.next = new; v.next.x.k = 3;"
      " $display(\"%0d %0d %0d\", v.k, v.next.n, v.next.x.k);";
  constexpr TakenType kTypes[] = {
      {kClass,
       "typedef struct s; typedef struct {K #(s) next; int k;} s;"
       " typedef s t;",
       kRun, "5 7 3\n"},
      {kClass,
       "typedef struct s; typedef s q; typedef struct {K #(q) next; int k;} s;"
       " typedef s t;",
       kRun, "5 7 3\n"},
      {kClass,
       "typedef logic [6:0] u; typedef struct s;"
       " typedef struct {K #(s) next; K #(u) c; int k;} s; typedef s t;",
       "v.k = 5; v.c = new; v.c.x = '1; $display(\"%0d %0d\", v.k, v.c.x);",
       "5 127\n"},
      {kClass,
       "typedef logic [6:0] u; typedef struct q;"
       " typedef struct {K #(q) next; int k;} s;"
       " typedef struct {s x; u y;} q; typedef s t;",
       "v.k = 5; v.next = new; $display(\"%0d %0d\", v.k, v.next.n);", "5 7\n"},
  };
  ExpectTaken(kTypes);
}

struct HeldType {
  std::string_view holder;
  std::string_view declared;
  std::string_view type;
  std::string_view run;
  std::string_view output;
};

constexpr std::string_view kHolder =
    "class K #(type T = int); T x; int n = 7;\n"
    "  function int local_k(); T y; y.k = 5; return y.k; endfunction\n"
    "  function int formal_k(T y); return y.k; endfunction\n"
    "endclass\n";

constexpr std::string_view kHolderOfAnyType =
    "class K #(type T = int); T x; int n = 7; endclass\n";

constexpr std::string_view kHeldByItsMembersClass =
    "typedef struct s; typedef struct {K #(s) next; int k;} s;";

constexpr HeldType kHeldTypes[] = {
    {kHolder, kHeldByItsMembersClass, "s",
     "v.k = 5; v.next = new; v.next.x.k = 3;"
     " $display(\"%0d %0d %0d\", v.k, v.next.n, v.next.x.k);",
     "5 7 3\n"},
    {kHolder, kHeldByItsMembersClass, "s",
     "v.next = new; $display(\"%0d\", v.next.local_k());", "5\n"},
    {kHolder, kHeldByItsMembersClass, "s",
     "v.k = 5; v.next = new; $display(\"%0d\", v.next.formal_k(v));", "5\n"},
    {kHolder, kHeldByItsMembersClass, "s",
     "v.k = 5; v.next = new; v.next.x = v;"
     " $display(\"%0d %0d\", v.next.x.k, v.next.x.next == v.next);",
     "5 1\n"},
    {kHolder, kHeldByItsMembersClass, "s",
     "v.next = new; v.next.x.next = new; v.next.x.next.x.k = 6;"
     " $display(\"%0d\", v.next.x.next.x.k);",
     "6\n"},
    {kHolder, "typedef struct t; typedef struct {K #(t) next; int k;} t;", "t",
     "v.k = 5; v.next = new; $display(\"%0d\", v.k);", "5\n"},
    {kHolder,
     "typedef struct s; typedef struct {K #(s) next; int k;} s; typedef s r;",
     "r", "v.k = 5; v.next = new; $display(\"%0d\", v.k);", "5\n"},
    {kHolderOfAnyType,
     "typedef logic [6:0] u; typedef struct s;"
     " typedef struct {K #(s) next; int k;} r; typedef struct {r x; u y;} s;",
     "r",
     "v.k = 5; v.next = new; v.next.x.y = '1; v.next.x.x.k = 3;"
     " $display(\"%0d %0d %0d %0d\", v.k, v.next.n, v.next.x.y,"
     " v.next.x.x.k);",
     "5 7 127 3\n"},
};

TEST(StructureHeldByItsMembersClassSim, IsWholeInItsModule) {
  for (const HeldType& held : kHeldTypes) {
    std::string source(held.holder);
    source.append("module top; ").append(held.declared).append(" ");
    source.append(held.type).append(" v;\n  initial begin ");
    source.append(held.run).append(" end\nendmodule\n");
    ExpectRuns(source, held.output);
  }
}

TEST(StructureHeldByItsMembersClassSim, IsTheInterfacesThroughAPort) {
  constexpr std::string_view kOwn[] = {"", "typedef logic s;",
                                       "typedef struct {logic [1:0] k;} s;"};
  for (const HeldType& held : kHeldTypes) {
    std::string declared(held.declared);
    if (held.type != "t") {
      declared.append(" typedef ").append(held.type).append(" t;");
    }
    for (std::string_view own : kOwn) {
      ExpectRuns(DesignOf({held.holder, declared, held.run, held.output}, own),
                 held.output);
    }
  }
}

TEST(InterfaceTypeOfOwnNamesSim, AMembersTypeMayBeAUnionOrATypeOperator) {
  constexpr TakenType kTypes[] = {
      {"",
       "typedef union packed {logic [3:0] g; logic [3:0] h;} r;"
       " typedef struct packed {r x; logic [3:0] y;} t;",
       "v = 8'h5a; $display(\"%0d %0d %0d\", v.x.g, v.x.h, v.y);", "5 5 10\n"},
      {"", "logic [6:0] a; typedef struct {type(a) m; int k;} t;",
       "v.m = '1; v.k = 4; $display(\"%0d %0d\", v.m, v.k);", "127 4\n"},
      {"", "logic [6:0] a; typedef struct {type(a + 1) m; int k;} t;",
       "v.m = 9; v.k = 4; $display(\"%0d %0d\", v.m, v.k);", "9 4\n"},
      {"", "typedef logic [6:0] u; typedef struct {type(u) m; int k;} t;",
       "v.m = '1; v.k = 4; $display(\"%0d %0d\", v.m, v.k);", "127 4\n"},
  };
  ExpectTaken(kTypes);
}

TEST(InterfaceTypeOfOwnNamesSim, TwoTypedefsOfOneTypeMatch) {
  constexpr std::string_view kOwn =
      "typedef struct packed {logic [3:0] a; logic [3:0] b;} o;";
  const auto kDesign = [&](std::string_view declared, std::string_view run) {
    return std::string("interface i; typedef logic [3:0] n; ")
        .append(declared)
        .append(" endinterface\nmodule sub(i p); ")
        .append(kOwn)
        .append(" typedef p.t w; typedef p.t x; w v; x y;\n  initial begin ")
        .append(run)
        .append(" end\nendmodule\nmodule top; i n(); sub s(n); endmodule\n");
  };
  ExpectRuns(kDesign("typedef struct {n a; int k;} t;",
                     "v.a = 5; v.k = 9; y = v; $display(\"%0d %0d %0d\", y.a,"
                     " y.k, type(w) == type(x));"),
             "5 9 1\n");
  ExpectRuns(kDesign("typedef n t [3];",
                     "v[1] = 5; y = v; $display(\"%0d %0d\", y[1],"
                     " type(w) == type(x));"),
             "5 1\n");
  ExpectRuns(kDesign("typedef struct packed {n a; n b;} t;",
                     "v = 8'h5a; y = v; $display(\"%0d %0d %0d %0d\", y.a, y.b,"
                     " type(w) == type(x), type(w) == type(o));"),
             "5 10 1 0\n");
  ExpectRuns(kDesign("typedef n t;",
                     "$display(\"%0d %0d\", type(w) == type(x),"
                     " type(w) == type(logic [3:0]));"),
             "1 1\n");
}

TEST(InterfaceTypeOfOwnNamesSim, TwoTypedefsOfARenamedStructureMatch) {
  ExpectRuns(
      "interface i; typedef logic [3:0] n; typedef struct {n q;} r;"
      " typedef r t; endinterface\n"
      "module sub(i p); typedef p.t a; typedef p.t b; a v; b w;"
      " initial begin v.q = 5; w = v;"
      " $display(\"%0d %0d\", w.q, type(a) == type(b)); end endmodule\n"
      "module top; i x(); sub s(x); endmodule\n",
      "5 1\n");
}

TEST(InterfaceTypeOfOwnNamesSim, ASumIsAsWideAsItsWidestOperand) {
  ExpectRuns(
      "interface i; logic [6:0] w; typedef type(w + 32'd1) t; endinterface\n"
      "module sub(i p); typedef p.t t; t v; initial begin v='1;"
      " $display(\"%0d %0d\", v, $bits(t)); end endmodule\n"
      "module top; i n(); sub s(n); endmodule\n",
      "4294967295 32\n");
}

TEST(InterfaceTypeOfOwnNamesSim, TheTypedefMayTakeTheInnerTypesName) {
  ExpectRuns(
      "interface i; typedef logic [6:0] u; typedef u t; endinterface\n"
      "module sub(i p); typedef p.t u; u v;\n"
      "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(u)); end\n"
      "endmodule\n"
      "module top; i n(); sub s(n); endmodule\n",
      "127 7\n");
}

TEST(InterfaceTypeOfOwnNamesSim, AGenerateBlockTakesTheTypeAlike) {
  ExpectRuns(
      "interface i; typedef logic [6:0] u; typedef u t; endinterface\n"
      "module sub(i p); typedef logic [1:0] u;\n"
      "  if (1) begin : g\n"
      "    typedef p.t w; w v;\n"
      "    initial begin v = '1; $display(\"%0d %0d\", v, $bits(w)); end\n"
      "  end\n"
      "endmodule\n"
      "module top; i n(); sub s(n); endmodule\n",
      "127 7\n");
}

TEST(InterfaceTypeOfOwnNamesSim, AnInterfaceMayBeDefinedBelowItsUser) {
  ExpectRuns(
      "module sub(i p);\n"
      "  typedef logic [1:0] u;\n"
      "  typedef p.t w;\n"
      "  w v;\n"
      "  initial begin\n"
      "    v = '1;\n"
      "    $display(\"%0d %0d\", v, $bits(w));\n"
      "  end\n"
      "endmodule\n"
      "interface i;\n"
      "  typedef logic [6:0] u;\n"
      "  typedef u t;\n"
      "endinterface\n"
      "module top;\n"
      "  i n();\n"
      "  sub s(n);\n"
      "endmodule\n",
      "127 7\n");
  ExpectRuns(
      "module sub(i p);\n"
      "  typedef logic [1:0] u;\n"
      "  typedef p.t w;\n"
      "  w v;\n"
      "  initial begin\n"
      "    v = '1;\n"
      "    $display(\"%0d %0d\", v, $bits(w));\n"
      "  end\n"
      "endmodule\n"
      "interface i;\n"
      "  logic [6:0] a;\n"
      "  typedef type(a) t;\n"
      "endinterface\n"
      "module top;\n"
      "  i n();\n"
      "  sub s(n);\n"
      "endmodule\n",
      "127 7\n");
}

TEST(InterfaceTypeOfOwnNamesSim, AnInterfacesOwnPortIsFollowed) {
  ExpectRuns(
      "interface j; typedef logic [6:0] n; typedef n u; endinterface\n"
      "interface i(j q); typedef q.u x; typedef x t; endinterface\n"
      "module sub(i p); typedef logic [1:0] u; typedef logic x;\n"
      "  typedef p.t w; w v;\n"
      "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(w)); end\n"
      "endmodule\n"
      "module top; j m(); i n(m); sub s(n); endmodule\n",
      "127 7\n");
}

TEST(InterfaceTypeOfOwnNamesSim, ATypedefOfItsClassMayGoThroughThePort) {
  ExpectRuns(
      "interface j; typedef logic [6:0] n; typedef n u; endinterface\n"
      "interface i(j q); class C; typedef q.u y; endclass typedef C::y t;"
      " endinterface\n"
      "module sub(i p); typedef logic [1:0] n; typedef p.t w; w v;\n"
      "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(w)); end\n"
      "endmodule\n"
      "module top; j m(); i n(m); sub s(n); endmodule\n",
      "127 7\n");
}

TEST(InterfaceTypeOfOwnNamesSim, AGenericPortOfTheInterfaceIsFollowed) {
  ExpectRuns(
      "interface j; typedef logic [6:0] u; endinterface\n"
      "interface i(interface q); typedef q.u t; endinterface\n"
      "module sub(i p); typedef p.t w; w v;\n"
      "  initial begin v = '1; $display(\"%0d %0d\", v, $bits(w)); end\n"
      "endmodule\n"
      "module top; j m(); i n(m); sub s(n); endmodule\n",
      "127 7\n");
}

}  // namespace
