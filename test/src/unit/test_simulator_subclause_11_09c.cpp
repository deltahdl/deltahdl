#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kUnionDecl =
    "  typedef union tagged { void Invalid; int Valid; int Other; } u_t;\n";
constexpr const char* kStructDecl = "  typedef struct { u_t u; int c; } s_t;\n";

void ElaborateAndRun(const std::string& src, SimFixture& f) {
  auto* design = ElaborateSrc(src, f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  LowerAndRun(design, f);
}

uint64_t ValueOf(SimFixture& f, std::string_view name) {
  auto* var = f.ctx.FindVariable(name);
  EXPECT_NE(var, nullptr) << name;
  return var == nullptr ? 0 : var->value.ToUint64();
}

void ExpectTagLandedAtTheEvent(SimFixture& f, uint32_t before) {
  EXPECT_EQ(ValueOf(f, "w"), 1u);
  EXPECT_EQ(ValueOf(f, "y"), 5u);
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "run-time error: accessing member", before,
                             "11.9"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "run-time error: accessing member", before + 1,
                             "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "tagged union 'u' which currently has tag 'Valid'",
                            before + 2, "11.9"));
}

void ExpectMemberTagLanded(SimFixture& f, uint32_t before, uint32_t after) {
  EXPECT_EQ(ValueOf(f, "y"), 5u);
  EXPECT_EQ(ValueOf(f, "z"), 5u);
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "assigning member 'Other'",
                             before, "11.9"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "assigning member 'Other' of tagged union 's.u' which currently has "
      "tag 'Valid'",
      after, "11.9"));
}

TEST(TaggedUnionEval, EventControlledNbaLandsTheTagAtTheEvent) {
  SimFixture f;
  ElaborateAndRun(std::string("module t;\n") + kUnionDecl +
                      "  u_t u;\n"
                      "  event e;\n"
                      "  int w, y, z;\n"
                      "  initial begin\n"
                      "    u = tagged Other 1;\n"
                      "    u <= @(e) tagged Valid 5;\n"
                      "    #1 w = u.Other;\n"
                      "    #2 y = u.Valid;\n"
                      "    z = u.Other;\n"
                      "  end\n"
                      "  initial #2 -> e;\n"
                      "endmodule\n",
                  f);
  ExpectTagLandedAtTheEvent(f, 9);
}

TEST(TaggedUnionEval, EventControlledNbaCallResultLandsTheReturnedTag) {
  SimFixture f;
  ElaborateAndRun(std::string("module t;\n") + kUnionDecl +
                      "  u_t u;\n"
                      "  event e;\n"
                      "  int w, y, z;\n"
                      "  function u_t g();\n"
                      "    return tagged Valid 5;\n"
                      "  endfunction\n"
                      "  initial begin\n"
                      "    u = tagged Other 1;\n"
                      "    u <= @(e) g();\n"
                      "    #1 w = u.Other;\n"
                      "    #2 y = u.Valid;\n"
                      "    z = u.Other;\n"
                      "  end\n"
                      "  initial #2 -> e;\n"
                      "endmodule\n",
                  f);
  ExpectTagLandedAtTheEvent(f, 12);
}

TEST(TaggedUnionEval, NonblockingTaggedAssignmentToAMemberLandsTheTag) {
  SimFixture f;
  ElaborateAndRun(std::string("module t;\n") + kUnionDecl + kStructDecl +
                      "  s_t s;\n"
                      "  int y, z;\n"
                      "  initial begin\n"
                      "    s.u = tagged Other 1;\n"
                      "    s.u <= tagged Valid 5;\n"
                      "    s.u.Other = 2;\n"
                      "    #1 y = s.u.Valid;\n"
                      "    s.u.Other = 3;\n"
                      "    z = s.u.Valid;\n"
                      "  end\n"
                      "endmodule\n",
                  f);
  ExpectMemberTagLanded(f, 9, 11);
}

TEST(TaggedUnionEval, NonblockingCallResultToAMemberLandsTheReturnedTag) {
  SimFixture f;
  ElaborateAndRun(std::string("module t;\n") + kUnionDecl + kStructDecl +
                      "  s_t s;\n"
                      "  int y, z;\n"
                      "  function u_t g();\n"
                      "    return tagged Valid 5;\n"
                      "  endfunction\n"
                      "  initial begin\n"
                      "    s.u = tagged Other 1;\n"
                      "    s.u <= g();\n"
                      "    s.u.Other = 2;\n"
                      "    #1 y = s.u.Valid;\n"
                      "    s.u.Other = 3;\n"
                      "    z = s.u.Valid;\n"
                      "  end\n"
                      "endmodule\n",
                  f);
  ExpectMemberTagLanded(f, 12, 14);
}

TEST(TaggedUnionSim, AssignmentCarriesTheTagOfTheValue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module m;\n"
                 "  typedef union tagged { void Invalid; int Valid; } VInt;\n"
                 "  VInt a, b, c, d;\n"
                 "  bit e = 1;\n"
                 "  initial begin\n"
                 "    a = tagged Valid 5;\n"
                 "    b = tagged Invalid;\n"
                 "    b = a;\n"
                 "    c = e ? tagged Valid 7 : tagged Invalid;\n"
                 "    d = !e ? tagged Invalid : tagged Valid 9;\n"
                 "    $display(\"%0d %0d %0d\", b.Valid, c.Valid, d.Valid);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "5 7 9\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(ArrayOfATaggedUnion, ComesFromAPatternAConcatenationOrAnArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct { int x; int y; } pair;
  union tagged { int a[]; int n; } d;
  union tagged { int a[$]; int n; } q;
  union tagged { int a[string]; int n; } s;
  union tagged { pair a[]; int n; } p;
  initial begin
    d = tagged a '{1, 2, 3};
    q = tagged a '{4, 5};
    s = tagged a '{"x": 6};
    p = tagged a '{'{7, 8}, '{9, 10}};
    $display("%0d %0d", d.a.size(), d.a[2]);
    $display("%0d %0d", q.a.size(), q.a[1]);
    $display("%0d %0d", s.a.num(), s.a["x"]);
    $display("%0d %0d", p.a.size(), p.a[1].y);
  end
endmodule
)",
                       f),
            "3 3\n"
            "2 5\n"
            "1 6\n"
            "2 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayOfATaggedUnion, ComesFromAnyExpressionOfItsType) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef union tagged { int a[]; int n; } ut;
  int two[] = '{4, 5};
  ut i = tagged a '{1, 2, 3};
  ut n;
  ut c;
  initial begin
    automatic ut l = tagged a '{6};
    n <= tagged a two;
    c = i;
    c.a[2] = 9;
    #1 $display("%0d %0d", i.a.size(), i.a[2]);
    $display("%0d %0d", l.a.size(), l.a[0]);
    $display("%0d %0d", n.a.size(), n.a[1]);
    $display("%0d %0d", c.a.size(), c.a[2]);
  end
endmodule
)",
                       f),
            "3 3\n"
            "1 6\n"
            "2 5\n"
            "3 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayOfATaggedUnion, ReachesAMemberOfAnObject) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  union tagged { int a[]; int b; } u;
  initial begin
    u = tagged a '{1, 2, 3};
    #1 u.a[1] = 5;
    #2 $display("%0d %0d %0d", u.a[0], u.a[1], u.a[2]);
  end
  initial #2 u.a[2] = 6;
endmodule
)",
                       f),
            "1 5 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayOfATaggedUnion, OfFixedSizeTakesStructuresAndArrays) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct { int x; int y; } pair;
  union tagged { pair a[2]; int v[2]; int n; } p;
  pair a[2];
  int v[2];
  initial begin
    p = tagged a '{'{1, 2}, '{3, 4}};
    a = p.a;
    $display("%0d %0d %0d %0d", a[0].x, a[0].y, a[1].x, a[1].y);
    a[0].x = 5;
    a[0].y = 6;
    a[1].x = 7;
    a[1].y = 8;
    p = tagged a a;
    $write("%0d %0d ", p.a[0].x, p.a[0].y);
    $display("%0d %0d", p.a[1].x, p.a[1].y);
    v = '{9, 10};
    p = tagged v v;
    $display("%0d %0d", p.v[0], p.v[1]);
  end
endmodule
)",
                       f),
            "1 2 3 4\n"
            "5 6 7 8\n"
            "9 10\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayOfATaggedUnion, GivesAMemberOfAnElementUnderItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef struct { int x; int y; } pair;
  typedef union tagged { pair a[2]; int n; } ut;
  union tagged { pair a[]; int n; } d;
  class C;
    ut u;
  endclass
  ut p;
  C c;
  initial begin
    p = tagged a '{'{7, 8}, '{9, 10}};
    p.a[1].y = 30;
    $display("%0d %0d", p.a[0].y, p.a[1].y);
    d = tagged a '{'{7, 8}, '{9, 10}};
    $display("%0d", d.a[1].y);
    c = new;
    c.u = tagged a '{'{11, 12}, '{13, 14}};
    c.u.a[1].y = 40;
    $display("%0d %0d", c.u.a[0].y, c.u.a[1].y);
  end
endmodule
)",
                       f),
            "8 30\n"
            "10\n"
            "12 40\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayOfATaggedUnion, HasNoMemberOfAnElementUnderAnotherTag) {
  SimFixture f;
  RunCapture(R"(module t;
  typedef struct { int x; int y; } pair;
  union tagged { pair a[2]; int n; } p;
  initial begin
    p = tagged n 5;
    p.a[1].y = 30;
    $display("%0d", p.a[1].y);
  end
endmodule
)",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'a' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            6, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'a' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            7, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ArrayOfATaggedUnion, GivesAnElementUnderItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  union tagged { int v[2]; int m[2][2]; int d[]; int q[$]; int s[string]; int n; } p;
  initial begin
    p = tagged v '{1, 2};
    $write("%0d ", p.v[1]);
    p = tagged m '{'{1, 2}, '{3, 4}};
    $write("%0d ", p.m[1][0]);
    p = tagged d '{5, 6};
    $write("%0d ", p.d[1]);
    p = tagged q '{7, 8};
    $write("%0d ", p.q[0]);
    p = tagged s '{"x": 9};
    $display("%0d", p.s["x"]);
  end
endmodule
)",
                       f),
            "2 3 6 7 9\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayOfATaggedUnion, HasNoElementUnderAnotherTag) {
  SimFixture f;
  RunCapture(R"(module t;
  union tagged { int v[2]; int m[2][2]; int d[]; int q[$]; int s[string]; int n; } p;
  int i;
  initial begin
    p = tagged n 5;
    i = p.v[1];
    i = p.m[1][0];
    i = p.d[1];
    i = p.q[0];
    i = p.s["x"];
  end
endmodule
)",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'v' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            6, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'm' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            7, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'd' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            8, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'q' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            9, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 's' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            10, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 5u);
}

TEST(TaggedUnionInAnObject, IsReadAndWrittenUnderItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef union tagged { int n; int b; } ut;
  typedef struct { ut u; int k; } holder;
  class B;
    ut x;
  endclass
  class C extends B;
    ut u;
    holder h;
    function void by_name(); u.b = 3; endfunction
    function void by_this(); this.u.b = 3; endfunction
    function void by_super(); super.x.b = 3; endfunction
    function int this_read(); return this.u.b; endfunction
    function int super_read(); return super.x.b; endfunction
  endclass
  C c;
  initial begin
    c = new;
    c.u = tagged b 1;
    c.x = tagged b 1;
    c.h.u = tagged b 1;
    c.by_name();
    c.by_super();
    $display("%0d %0d", c.u.b, c.x.b);
    c.u.b = 2;
    c.by_this();
    $display("%0d %0d", c.this_read(), c.super_read());
    c.u.b = 4;
    $display("%0d", c.u.b);
    c.h.u.b = 6;
    $display("%0d", c.h.u.b);
  end
endmodule
)",
                       f),
            "3 3\n"
            "3 3\n"
            "4\n"
            "6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(TaggedUnionInAnObject, IsNeitherUnderAnotherTag) {
  SimFixture f;
  RunCapture(R"(module t;
  typedef union tagged { int n; int b; } ut;
  typedef struct { ut u; int k; } holder;
  class B;
    ut x;
  endclass
  class C extends B;
    ut u;
    holder h;
    function void by_name(); u.b = 3; endfunction
    function void by_this(); this.u.b = 3; endfunction
    function void by_super(); super.x.b = 3; endfunction
    function int this_read(); return this.u.b; endfunction
    function int super_read(); return super.x.b; endfunction
  endclass
  C c;
  int i;
  initial begin
    c = new;
    c.u = tagged n 5;
    c.x = tagged n 5;
    c.h.u = tagged n 5;
    c.u.b = 3;
    c.by_name();
    c.by_this();
    c.by_super();
    i = c.this_read();
    i = c.super_read();
    i = c.h.u.b;
    c.h.u.b = 3;
  end
endmodule
)",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: assigning member 'b' of tagged uni"
                            "on 'u' which currently has tag 'n'",
                            10, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: assigning member 'b' of tagged uni"
                            "on 'this.u' which currently has tag 'n'",
                            11, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: assigning member 'b' of tagged uni"
                            "on 'super.x' which currently has tag 'n'",
                            12, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'b' of tagged uni"
                            "on 'this.u' which currently has tag 'n'",
                            13, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'b' of tagged uni"
                            "on 'super.x' which currently has tag 'n'",
                            14, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: assigning member 'b' of tagged uni"
                            "on 'c.u' which currently has tag 'n'",
                            23, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'b' of tagged uni"
                            "on 'c.h.u' which currently has tag 'n'",
                            29, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: assigning member 'b' of tagged uni"
                            "on 'c.h.u' which currently has tag 'n'",
                            30, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 8u);
}

TEST(ArrayOfATaggedUnion, IsCopiedUnderItsTag) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  union tagged { int d[]; int q[$]; int s[string]; int n; } p;
  int d[];
  int q[$];
  int s[string];
  initial begin
    p = tagged d '{1, 2};
    d = p.d;
    $display("%0d %0d", d.size(), d[1]);
    p = tagged q '{3};
    q = p.q;
    $display("%0d %0d", q.size(), q[0]);
    p = tagged s '{"x": 4};
    s = p.s;
    $display("%0d %0d", s.num(), s["x"]);
  end
endmodule
)",
                       f),
            "2 2\n"
            "1 3\n"
            "1 4\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayOfATaggedUnion, IsNotCopiedUnderAnotherTag) {
  SimFixture f;
  RunCapture(R"(module t;
  union tagged { int d[]; int q[$]; int s[string]; int n; } p;
  int d[];
  int q[$];
  int s[string];
  initial begin
    p = tagged n 5;
    d = p.d;
    q = p.q;
    s = p.s;
  end
endmodule
)",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'd' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            8, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'q' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            9, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 's' of tagged uni"
                            "on 'p' which currently has tag 'n'",
                            10, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(ArrayOfATaggedUnion,
     DISABLED_HasNoMemberOfAnElementThatIsAUnionOfAnotherTag) {
  SimFixture f;
  RunCapture(R"(module t;
  typedef union tagged { int n; int b; } ut;
  ut a[2];
  int i;
  initial begin
    a[1] = tagged n 5;
    i = a[1].b;
    a[1].b = 3;
  end
endmodule
)",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'b' of tagged uni"
                            "on 'a[1]' which currently has tag 'n'",
                            7, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: assigning member 'b' of tagged uni"
                            "on 'a[1]' which currently has tag 'n'",
                            8, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(TaggedUnionInAnObject,
     DISABLED_IsNotReadUnderAnotherTagInAStaticProperty) {
  SimFixture f;
  RunCapture(R"(module t;
  typedef union tagged { int n; int b; } ut;
  class C;
    static ut w;
  endclass
  int i;
  initial begin
    C::w = tagged n 5;
    i = C::w.b;
    C::w.b = 3;
  end
endmodule
)",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'b' of tagged uni"
                            "on 'C.w' which currently has tag 'n'",
                            9, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: assigning member 'b' of tagged uni"
                            "on 'C.w' which currently has tag 'n'",
                            10, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(ArrayOfATaggedUnion, HasNoMemberOfAnElementInAnyHolder) {
  SimFixture f;
  RunCapture(R"(module t;
  typedef struct { int x; int y; } pair;
  typedef union tagged { pair a[2]; int n; } ut;
  union tagged { pair a[]; int n; } d;
  class C;
    ut u;
  endclass
  C c;
  int i;
  initial begin
    d = tagged n 5;
    i = d.a[1].y;
    c = new;
    c.u = tagged n 5;
    i = c.u.a[1].y;
    c.u.a[1].y = 40;
  end
endmodule
)",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'a' of tagged uni"
                            "on 'd' which currently has tag 'n'",
                            12, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'a' of tagged uni"
                            "on 'c.u' which currently has tag 'n'",
                            15, "11.9"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'a' of tagged uni"
                            "on 'c.u' which currently has tag 'n'",
                            16, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(TaggedUnionInAnObject, TakesNoTagInsideAnotherOfAnotherTag) {
  SimFixture f;
  RunCapture(R"(module t;
  typedef union tagged { int n; int b; } ut;
  typedef union tagged { ut i; int k; } outer;
  class C;
    outer u;
  endclass
  C c;
  initial begin
    c = new;
    c.u = tagged k 5;
    c.u.i = tagged n 3;
  end
endmodule
)",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: assigning member 'i' of tagged uni"
                            "on 'c.u' which currently has tag 'k'",
                            11, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ArrayOfATaggedUnion, DISABLED_KeepsTheTagOfEachElementOfAHeldArray) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(module t;
  typedef union tagged { int n; int b; } ut;
  typedef struct { ut a[2]; int k; } holder;
  class C;
    holder h;
  endclass
  C c;
  holder s;
  initial begin
    c = new;
    c.h.a[1] = tagged n 5;
    s.a[1] = tagged n 6;
    if (c.h.a[1] matches tagged n .v) $write("%0d ", v);
    else $write("none ");
    if (s.a[1] matches tagged n .v) $display("%0d", v);
    else $display("none");
  end
endmodule
)",
                       f),
            "5 6\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ArrayOfATaggedUnion, IsNotCopiedByANonblockingAssignmentUnderAnotherTag) {
  SimFixture f;
  RunCapture(R"(module t;
  union tagged { int v[2]; int n; } p;
  int a[2];
  initial begin
    p = tagged n 5;
    a <= p.v;
  end
endmodule
)",
             f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "run-time error: accessing member 'v' of tagged "
                            "union 'p' which currently has tag 'n'",
                            6, "11.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
