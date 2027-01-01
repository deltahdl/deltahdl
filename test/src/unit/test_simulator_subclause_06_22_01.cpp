#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SCOPED_TRACE(source);
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(MatchingTypeComparisonSim, TypeParameterOverrideMatchesTheTypeItNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub #(type T = int);\n"
                       "  localparam bit IsInt = type(T) == type(int);\n"
                       "  localparam bit IsByte = type(T) == type(byte);\n"
                       "endmodule\n"
                       "module top;\n"
                       "  typedef byte word_t;\n"
                       "  sub u0();\n"
                       "  sub #(.T(byte)) u1();\n"
                       "  sub #(.T(word_t)) u2();\n"
                       "  sub #(.T(shortint)) u3();\n"
                       "  initial $display(\"%0d%0d %0d%0d %0d%0d %0d%0d\", "
                       "u0.IsInt, u0.IsByte, u1.IsInt, u1.IsByte, u2.IsInt, "
                       "u2.IsByte, u3.IsInt, u3.IsByte);\n"
                       "endmodule\n",
                       f),
            "10 01 01 00\n");
}

TEST(MatchingTypeComparisonSim, BuiltInComparisonsHoldInEveryPlace) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package q;\n"
                 "  localparam bit Same = type(int) == type(int);\n"
                 "  localparam bit Other = type(int) == type(shortint);\n"
                 "  function bit fs;\n"
                 "    return type(byte) == type(byte);\n"
                 "  endfunction\n"
                 "endpackage\n"
                 "localparam bit USame = type(byte) == type(byte);\n"
                 "localparam bit UOther = type(byte) == type(bit [7:0]);\n"
                 "class N;\n"
                 "  localparam bit Same = type(real) == type(real);\n"
                 "  localparam bit Other = type(real) == type(shortreal);\n"
                 "endclass\n"
                 "module top;\n"
                 "  function bit fs;\n"
                 "    return type(longint) == type(longint);\n"
                 "  endfunction\n"
                 "  function bit fo;\n"
                 "    return type(longint) == type(integer);\n"
                 "  endfunction\n"
                 "  if (type(time) == type(time)) begin : g\n"
                 "    localparam bit Other = type(time) == type(int);\n"
                 "  end\n"
                 "  initial $display(\"%0d%0d%0d %0d%0d %0d%0d %0d%0d "
                 "%0d\", q::Same, q::Other, q::fs(), USame, UOther, "
                 "N::Same, N::Other, fs(), fo(), g.Other);\n"
                 "endmodule\n",
                 f),
      "101 10 10 10 0\n");
}

TEST(MatchingTypeComparisonSim, PackageObjectsMatchTheirTypesInsideThePackage) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package q;\n"
                 "  struct packed {int A;} PA1, PA2;\n"
                 "  struct packed {int A;} PA3;\n"
                 "  typedef struct packed {int A;} st;\n"
                 "  st S1;\n"
                 "  int I1;\n"
                 "  localparam bit Same = type(PA1) == type(PA2);\n"
                 "  localparam bit Other = type(PA1) == type(PA3);\n"
                 "  localparam bit Named = type(S1) == type(st);\n"
                 "  localparam bit BuiltIn = type(I1) == type(int);\n"
                 "endpackage\n"
                 "module top;\n"
                 "  initial $display(\"%0d%0d%0d%0d\", q::Same, q::Other, "
                 "q::Named, q::BuiltIn);\n"
                 "endmodule\n",
                 f),
      "1011\n");
}

TEST(MatchingTypeComparisonSim,
     UnitObjectsMatchTheirTypesInTheCompilationUnit) {
  SimFixture f;
  EXPECT_EQ(RunCapture("struct packed {int A;} UA1, UA2;\n"
                       "struct packed {int A;} UA3;\n"
                       "typedef struct packed {int A;} ust;\n"
                       "ust US1;\n"
                       "byte UI1;\n"
                       "localparam bit USame = type(UA1) == type(UA2);\n"
                       "localparam bit UOther = type(UA1) == type(UA3);\n"
                       "localparam bit UNamed = type(US1) == type(ust);\n"
                       "localparam bit UBuiltIn = type(UI1) == type(byte);\n"
                       "localparam bit UWider = type(UI1) == type(int);\n"
                       "module top;\n"
                       "  initial $display(\"%0d%0d%0d%0d%0d\", USame, UOther, "
                       "UNamed, UBuiltIn, UWider);\n"
                       "endmodule\n",
                       f),
            "10110\n");
}

TEST(MatchingTypeComparisonSim,
     ClassTypeParameterOverrideMatchesTheTypeItNames) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class K #(type T = int);\n"
                       "  localparam bit IsInt = type(T) == type(int);\n"
                       "  localparam bit IsByte = type(T) == type(byte);\n"
                       "endclass\n"
                       "module top;\n"
                       "  initial $display(\"%0d%0d %0d%0d\", K#()::IsInt, "
                       "K#()::IsByte, K#(byte)::IsInt, K#(byte)::IsByte);\n"
                       "endmodule\n",
                       f),
            "10 01\n");
}

TEST(StructureTypeOfAnInstanceSim,
     AMemberOfAnotherInstancesTypeIsGivenItsMembers) {
  ExpectOutput(R"(module sub;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  p_t v, k [2];
  d_t m;
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    x.v = 8'h25;
    y.m = '{default: x.v};
    x.m = '{default: x.v};
    $display("%0h %0h %0h, %0h %0h %0h", y.m.p.a, y.m.p.b, y.m.n, x.m.p.a,
        x.m.p.b, x.m.n);
  end
endmodule
)",
               "5 5 25, 2 5 25\n");
}

TEST(StructureTypeOfAnInstanceSim,
     AnElementOfAnotherInstancesTypeIsGivenItsMembers) {
  ExpectOutput(R"(module sub;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  p_t v, k [2];
  d_t m;
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    x.v = 8'h25;
    y.k = '{default: x.v};
    x.k = '{default: x.v};
    $display("%0h %0h, %0h %0h", y.k[1].a, y.k[1].b, x.k[1].a, x.k[1].b);
  end
endmodule
)",
               "5 5, 2 5\n");
}

TEST(StructureTypeOfAnInstanceSim, ARenamedTypeStaysTheInstances) {
  ExpectOutput(R"(module sub;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
  typedef p_t q_t;
  p_t v;
  q_t k [2];
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    x.v = 8'h25;
    x.k = '{default: x.v};
    y.k = '{default: x.v};
    $display("%0h %0h, %0h %0h", x.k[1].a, x.k[1].b, y.k[1].a, y.k[1].b);
  end
endmodule
)",
               "2 5, 5 5\n");
}

TEST(StructureTypeOfAnInstanceSim, ATypeWrittenInTheDeclarationIsTheInstances) {
  ExpectOutput(R"(module sub;
  struct packed { logic [3:0] a; logic [3:0] b; } v, k [2];
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    x.v = 8'h25;
    x.k = '{default: x.v};
    y.k = '{default: x.v};
    $display("%0h %0h, %0h %0h", x.k[1].a, x.k[1].b, y.k[1].a, y.k[1].b);
  end
endmodule
)",
               "2 5, 5 5\n");
}

TEST(StructureTypeOfAnInstanceSim, AMembersTypeWrittenInPlaceIsTheInstances) {
  ExpectOutput(R"(module sub;
  typedef struct {
    struct packed { logic [3:0] a; logic [3:0] b; } p;
    int n;
  } d_t;
  d_t m, w;
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    x.m.p = 8'h25;
    x.w = '{default: x.m.p};
    y.w = '{default: x.m.p};
    $display("%0h %0h %0h, %0h %0h %0h", x.w.p.a, x.w.p.b, x.w.n, y.w.p.a,
        y.w.p.b, y.w.n);
  end
endmodule
)",
               "2 5 25, 5 5 25\n");
}

TEST(StructureTypeOfAnInstanceSim, EachBlockOfALoopHasItsOwn) {
  ExpectOutput(R"(module t;
  for (genvar i = 0; i < 2; i++) begin : g
    typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
    p_t v, k [2];
  end
  initial begin
    g[0].v = 8'h25;
    g[0].k = '{default: g[0].v};
    g[1].k = '{default: g[0].v};
    $display("%0h, %0h", g[0].k[1], g[1].k[1]);
  end
endmodule
)",
               "25, 55\n");
}

TEST(StructureTypeOfAnInstanceSim, EachElementOfAnInstanceArrayHasItsOwn) {
  ExpectOutput(R"(module sub;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
  p_t v, k [2];
endmodule
module t;
  sub x [1:0] ();
  initial begin
    x[1].v = 8'h25;
    x[1].k = '{default: x[1].v};
    x[0].k = '{default: x[1].v};
    $display("%0h, %0h", x[1].k[1], x[0].k[1]);
  end
endmodule
)",
               "25, 55\n");
}

TEST(StructureTypeOfAnInstanceSim, ATypeDeclaredOutsideIsOneInEveryInstance) {
  ExpectOutput(R"(package pk;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
endpackage
module sub;
  typedef struct { pk::p_t p; int n; } d_t;
  pk::p_t v, k [2];
  d_t m;
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    x.v = 8'h25;
    y.k = '{default: x.v};
    y.m = '{default: x.v};
    $display("%0h %0h, %0h %0h %0h", y.k[1].a, y.k[1].b, y.m.p.a, y.m.p.b,
        y.m.n);
  end
endmodule
)",
               "2 5, 2 5 25\n");
  ExpectOutput(R"(module sub #(type T = int);
  T v, k [2];
endmodule
module t;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
  typedef struct { p_t p; int n; } d_t;
  sub #(p_t) u ();
  p_t w;
  d_t m;
  initial begin
    u.v = 8'h25;
    w = 8'h25;
    m = '{default: u.v};
    u.k = '{default: w};
    $display("%0h %0h %0h, %0h %0h", m.p.a, m.p.b, m.n, u.k[1].a, u.k[1].b);
  end
endmodule
)",
               "2 5 25, 2 5\n");
  ExpectOutput(R"(typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
module sub;
  typedef struct { p_t p; int n; } d_t;
  p_t v, k [2];
  d_t m;
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    x.v = 8'h25;
    y.k = '{default: x.v};
    y.m = '{default: x.v};
    $display("%0h %0h, %0h %0h %0h", y.k[1].a, y.k[1].b, y.m.p.a, y.m.p.b,
        y.m.n);
  end
endmodule
)",
               "2 5, 2 5 25\n");
}

TEST(StructureTypeOfAnInstanceSim, ACastInEachInstanceNamesItsOwn) {
  ExpectOutput(R"(module sub #(int W = 4);
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
  p_t k [2];
  initial begin
    k = '{default: p_t'(8'h25)};
  end
endmodule
module t;
  sub #(4) x ();
  sub #(5) y ();
  initial begin
    #1 $display("%0h %0h, %0h %0h", x.k[1].a, x.k[1].b, y.k[1].a, y.k[1].b);
  end
endmodule
)",
               "2 5, 2 5\n");
}

TEST(StructureTypeOfAnInstanceSim,
     DISABLED_AFunctionsResultHasItsInstancesType) {
  ExpectOutput(R"(module sub;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
  p_t k [2];
  function automatic p_t f();
    return 8'h25;
  endfunction
  initial k = '{default: f()};
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    #1 $write("%0h %0h, %0h %0h, ", x.k[1].a, x.k[1].b, y.k[1].a, y.k[1].b);
    y.k = '{default: x.f()};
    $display("%0h %0h", y.k[1].a, y.k[1].b);
  end
endmodule
)",
               "2 5, 2 5, 5 5\n");
}

TEST(StructureTypeOfAnInstanceSim,
     AnUnpackedStructureIsCopiedWhereItsTypeIsOne) {
  ExpectOutput(R"(module sub;
  typedef struct { int a; int b; } u_t;
  u_t v, w;
endmodule
module t;
  sub x ();
  initial begin
    x.v = '{1, 2};
    x.w = x.v;
    $display("%0d %0d", x.w.a, x.w.b);
  end
endmodule
)",
               "1 2\n");
  ExpectOutput(R"(package pk;
  typedef struct { int a; int b; } u_t;
endpackage
module sub;
  pk::u_t v;
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    x.v = '{1, 2};
    y.v = x.v;
    $display("%0d %0d", y.v.a, y.v.b);
  end
endmodule
)",
               "1 2\n");
}

TEST(StructureTypeOfAnInstanceSim, ATypeReferenceGivesTheInstancesOwn) {
  ExpectOutput(R"(module sub;
  typedef struct packed { logic [3:0] a; logic [3:0] b; } p_t;
  typedef struct packed { p_t p; logic [7:0] n; } d_t;
  d_t v, k [2];
  var type(v) w;
endmodule
module t;
  sub x ();
  sub y ();
  initial begin
    x.w = 16'h2534;
    y.w = 16'h2534;
    y.k = '{default: x.w};
    x.k = '{default: x.w};
    $write("%0h %0h ", y.k[1], x.k[1]);
    y.k = '{default: y.w};
    $display("%0h", y.k[1]);
  end
endmodule
)",
               "4434 2534 2534\n");
}

}  // namespace
