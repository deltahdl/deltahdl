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
}  // namespace
