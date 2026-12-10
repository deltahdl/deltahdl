#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>

#include "builders_ast.h"
#include "common/arena.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/dyn_struct_member.h"
#include "simulator/eval_array.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context_types.h"

using namespace delta;

static void VerifyStructField(const StructFieldInfo& field,
                              const char* expected_name,
                              uint32_t expected_offset, uint32_t expected_width,
                              size_t index) {
  EXPECT_EQ(field.name, expected_name) << "field " << index;
  EXPECT_EQ(field.bit_offset, expected_offset) << "field " << index;
  EXPECT_EQ(field.width, expected_width) << "field " << index;
}

namespace {

TEST(StructType, RegisterAndFind_Metadata) {
  SimFixture f;
  StructTypeInfo info;
  info.type_name = "point_t";
  info.is_packed = true;
  info.total_width = 16;
  info.fields.push_back({"x", 8, 8});
  info.fields.push_back({"y", 0, 8});

  f.ctx.RegisterStructType("point_t", info);
  auto* found = f.ctx.FindStructType("point_t");
  ASSERT_NE(found, nullptr);
  EXPECT_EQ(found->type_name, "point_t");
  EXPECT_TRUE(found->is_packed);
  EXPECT_EQ(found->total_width, 16u);
  ASSERT_EQ(found->fields.size(), 2u);
}

TEST(StructType, RegisterAndFind_Fields) {
  SimFixture f;
  StructTypeInfo info;
  info.type_name = "point_t";
  info.is_packed = true;
  info.total_width = 16;
  info.fields.push_back({"x", 8, 8});
  info.fields.push_back({"y", 0, 8});

  f.ctx.RegisterStructType("point_t", info);
  auto* found = f.ctx.FindStructType("point_t");
  ASSERT_NE(found, nullptr);
  ASSERT_EQ(found->fields.size(), 2u);

  VerifyStructField(found->fields[0], "x", 8, 8, 0);
  VerifyStructField(found->fields[1], "y", 0, 8, 1);
}

TEST(StructType, FindNonexistent) {
  SimFixture f;
  EXPECT_EQ(f.ctx.FindStructType("no_such_type"), nullptr);
}

TEST(StructType, SetVariableStructType) {
  SimFixture f;
  StructTypeInfo info;
  info.type_name = "color_t";
  info.is_packed = true;
  info.total_width = 24;
  info.fields.push_back({"r", 16, 8});
  info.fields.push_back({"g", 8, 8});
  info.fields.push_back({"b", 0, 8});
  f.ctx.RegisterStructType("color_t", info);

  f.ctx.CreateVariable("pixel", 24);
  f.ctx.SetVariableStructType("pixel", "color_t");

  auto* type = f.ctx.GetVariableStructType("pixel");
  ASSERT_NE(type, nullptr);
  EXPECT_EQ(type->type_name, "color_t");
  EXPECT_EQ(type->fields.size(), 3u);
}

TEST(StructType, GetVariableStructTypeUnknown) {
  SimFixture f;
  EXPECT_EQ(f.ctx.GetVariableStructType("nonexistent"), nullptr);
}

TEST(StructType, FieldTypeKindPreserved) {
  SimFixture f;
  StructTypeInfo info;
  info.type_name = "typed_s";
  info.is_packed = true;
  info.total_width = 40;
  info.fields.push_back({"a", 8, 32, DataTypeKind::kInt});
  info.fields.push_back({"b", 0, 8, DataTypeKind::kByte});
  f.ctx.RegisterStructType("typed_s", info);
  auto* found = f.ctx.FindStructType("typed_s");
  ASSERT_NE(found, nullptr);
  EXPECT_EQ(found->fields[0].type_kind, DataTypeKind::kInt);
  EXPECT_EQ(found->fields[1].type_kind, DataTypeKind::kByte);
}

TEST(StructMemberAccess, MemberAccessBasic) {
  SimFixture f;

  auto* var = f.ctx.CreateVariable("s.x", 32);
  var->value = MakeLogic4VecVal(f.arena, 32, 99);

  auto* acc = f.arena.Create<Expr>();
  acc->kind = ExprKind::kMemberAccess;
  acc->lhs = MakeId(f.arena, "s");
  acc->rhs = MakeId(f.arena, "x");

  auto result = EvalExpr(acc, f.ctx, f.arena);
  EXPECT_EQ(result.ToUint64(), 99u);
}

TEST(StructType, MembersDeclaredThroughTypedefsHoldTheirWidth) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef enum logic [1:0] {A=1, B=2} ab_e;\n"
      "  typedef logic [5:0] six_t;\n"
      "  typedef struct {ab_e e; six_t w; int n;} s_t;\n"
      "  typedef struct packed {ab_e e; six_t w;} ps_t;\n"
      "  s_t s = '{B, 6'h2a, 3};\n"
      "  ps_t ps = '{B, 6'h2a};\n"
      "  initial $display(\"%0d %h %0d %0d %h %h %p\", s.e, s.w, s.n, ps.e, "
      "ps.w,\n"
      "                   ps, s);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 2a 3 2 2a aa '{e:B, w:42, n:3}\n");
}

TEST(StructType, SignedMembersOfAnUnpackedStructReadSigned) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct {\n"
      "    shortint address; byte c; logic signed [3:0] s; bit [3:0] u;\n"
      "  } Plain;\n"
      "  Plain pl;\n"
      "  initial begin\n"
      "    pl.address = -2;\n"
      "    pl.c = -3;\n"
      "    pl.s = -1;\n"
      "    pl.u = -1;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d\", pl.address, pl.c, pl.s, "
      "pl.u, pl.c < 0, pl.u < 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "-2 -3 -1 15 1 0\n");
}

TEST(StructType, AggregateLocalsOfAStaticBlockAndTaskHoldTheirValues) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct {int x; byte y;} s_t;\n"
      "  typedef union packed {bit [15:0] w; bit [1:0][7:0] b;} u_t;\n"
      "  int bx, by, uw, ub, px, tx;\n"
      "  task tk; s_t ts; ts.x = 7; tx = ts.x; endtask\n"
      "  initial begin\n"
      "    s_t st;\n"
      "    u_t u;\n"
      "    struct packed {int x; byte y;} ps;\n"
      "    st = '{8, 1};\n"
      "    st.x = st.x + 1;\n"
      "    bx = st.x; by = st.y;\n"
      "    u.w = 16'h1234;\n"
      "    uw = u.w; ub = u.b;\n"
      "    ps.x = 5;\n"
      "    px = ps.x;\n"
      "    tk();\n"
      "    $display(\"%0d %0d %h %h %0d %0d\", bx, by, uw, ub, px, tx);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "9 1 00001234 00001234 5 7\n");
}

TEST(StructType, UnpackedArrayMemberHoldsEachElement) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; int v[4]; } rec_t;\n"
      "  typedef struct { int v[2]; byte tail; } t_t;\n"
      "  rec_t m;\n"
      "  t_t t2;\n"
      "  initial begin\n"
      "    m.v[1] = 20; m.v[3] = 40; m.n = 5;\n"
      "    t2.v[0] = 7; t2.v[1] = 9; t2.tail = 3;\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", m.v[1], m.v[3], m.n,\n"
      "             $bits(m), t2.v[0], t2.v[1], t2.tail);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "20 40 5 160 7 9 3\n");
}

TEST(StructType, AnArrayMemberOfStringsHoldsEachElementWhole) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct { string v [2]; } names_t;\n"
      "  names_t m;\n"
      "  int k = 5;\n"
      "  initial begin\n"
      "    m.v[1] = \"abcdefghij\"; m.v[0] = \"xy\";\n"
      "    $display(\"[%s] %0d [%s] [%s]\", m.v[1], m.v[1].len(), m.v[0],\n"
      "             m.v[k]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "[abcdefghij] 10 [xy] []\n");
}

TEST(StructType, MemberDeclaredWithAnArrayTypedefHoldsEachElement) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef bit a_t [3:0];\n"
      "  typedef struct { a_t m1; byte tail; } st;\n"
      "  st s;\n"
      "  initial begin\n"
      "    s.m1[3] = 1; s.tail = 8'h5A;\n"
      "    $display(\"%0d %0d %0d %h\", $bits(s), $bits(s.m1), s.m1[3], "
      "s.tail);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "12 4 1 5a\n");
}

TEST(StructType, NestedPatternFillsAnArrayMember) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct { int addr; int crc; byte data[4]; } packet1;\n"
      "  typedef struct { int n; int v[4]; } rec_t;\n"
      "  packet1 pi = '{1, 2, '{2, 3, 4, 5}};\n"
      "  rec_t l;\n"
      "  packet1 p2;\n"
      "  initial begin\n"
      "    l = '{5, '{1, 2, 3, 4}};\n"
      "    p2 = '{7, 8, '{9, 10, 11, 12}};\n"
      "    $display(\"%0d %0d %0d %0d %0d %0d %0d\", pi.data[0], pi.data[3],\n"
      "             l.v[0], l.v[3], p2.data[0], p2.data[3], p2.crc);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 5 1 4 9 12 8\n");
}

TEST(StructType, ArrayMemberDefaultFillsEachElement) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct {\n"
      "    int addr = 6; int crc; byte data[4] = '{4{1}};\n"
      "  } packet1;\n"
      "  packet1 p1;\n"
      "  initial $display(\"%0d %0d %0d %0d %0d\", p1.addr, p1.data[0],\n"
      "                   p1.data[1], p1.data[2], p1.data[3]);\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "6 1 1 1 1\n");
}

TEST(StructType, ForeachOverAnArrayMember) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; int v[4]; } rec_t;\n"
      "  class C;\n"
      "    rec_t r;\n"
      "    function void fill(); foreach (r.v[i]) r.v[i] = (i+1)*100; "
      "endfunction\n"
      "    function int total();\n"
      "      int s = 0;\n"
      "      foreach (r.v[i]) s += r.v[i];\n"
      "      return s;\n"
      "    endfunction\n"
      "  endclass\n"
      "  rec_t m;\n"
      "  C h;\n"
      "  int s, hs;\n"
      "  initial begin\n"
      "    foreach (m.v[i]) m.v[i] = (i+1)*10;\n"
      "    s = 0; foreach (m.v[i]) s += m.v[i];\n"
      "    h = new; h.fill();\n"
      "    hs = 0; foreach (h.r.v[i]) hs += h.r.v[i];\n"
      "    $display(\"%0d %0d %0d\", s, h.total(), hs);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "100 1000 1000\n");
}

TEST(StructType, ArrayMethodsOnAnArrayMember) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef struct { int n; int v[3]; } rec_t;\n"
      "  rec_t r;\n"
      "  initial begin\n"
      "    r.v = '{4, 5, 6};\n"
      "    r.n = 1;\n"
      "    $display(\"%0d %0d %0d %0d\", r.v.sum(), $size(r.v), r.v.product(), "
      "r.n);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "15 3 120 1\n");
}

TEST(StructType, AStringMemberHoldsTheStringWrittenToIt) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef enum {ON, OFF} switch_e;\n"
      "  typedef struct {switch_e sw; string s;} pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p.sw = OFF;\n"
      "    p.s = \"d\";\n"
      "    $display(\"[%s] %0d\", p.s, p.sw);\n"
      "    p.s = \"hello world, a longer string\";\n"
      "    $display(\"[%s] %0d\", p.s, p.s.len());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "[d] 1\n[hello world, a longer string] 28\n");
}

TEST(StructType, AStringMemberTravelsWithItsStructure) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct {int n; string s;} pair_t;\n"
      "  pair_t p, q, r, blank;\n"
      "  pair_t va[int];\n"
      "  initial begin\n"
      "    q = '{7, \"hello\"};\n"
      "    va[20] = q;\n"
      "    p = va[20];\n"
      "    r = '{s: \"x\", n: 3};\n"
      "    $display(\"[%s] %0d [%s] %0d [%s]\", p.s, p.n, r.s, r.n, blank.s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "[hello] 7 [x] 3 []\n");
}

TEST(StructType, PercentPPrintsAStringMemberQuoted) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef enum {ON, OFF} switch_e;\n"
      "  typedef struct {switch_e sw; string s;} pair_t;\n"
      "  pair_t p;\n"
      "  initial begin\n"
      "    p.sw = OFF;\n"
      "    p.s = \"d\";\n"
      "    $display(\"%p\", p);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "'{sw:OFF, s:\"d\"}\n");
}

TEST(StructType, StructuresWithEqualStringMembersCompareEqual) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct {int n; string s;} pair_t;\n"
      "  pair_t p, q;\n"
      "  initial begin\n"
      "    p = '{1, \"ab\"};\n"
      "    q.n = 1;\n"
      "    q.s = {\"a\", \"b\"};\n"
      "    $display(\"%0d\", p == q);\n"
      "    q.s = \"ac\";\n"
      "    $display(\"%0d\", p == q);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1\n0\n");
}

TEST(StructType, AStringMemberHoldsItsStringWhereverTheStructureIsKept) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct {int n; string s;} pair_t;\n"
      "  class C;\n"
      "    pair_t p;\n"
      "  endclass\n"
      "  function automatic pair_t mk();\n"
      "    pair_t r;\n"
      "    r.s = \"from a function\";\n"
      "    return r;\n"
      "  endfunction\n"
      "  C c;\n"
      "  pair_t va[int];\n"
      "  pair_t q[$];\n"
      "  pair_t arr[2];\n"
      "  pair_t tmp;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    c.p.s = \"in a class property\";\n"
      "    va[1].s = \"in an associative element\";\n"
      "    q.push_back(tmp);\n"
      "    q[0].s = \"in a queue element\";\n"
      "    arr[1].s = \"in an array element\";\n"
      "    tmp = c.p; $display(\"[%s]\", tmp.s);\n"
      "    tmp = va[1]; $display(\"[%s]\", tmp.s);\n"
      "    tmp = q[0]; $display(\"[%s]\", tmp.s);\n"
      "    tmp = arr[1]; $display(\"[%s]\", tmp.s);\n"
      "    tmp.s = \"copied in whole\";\n"
      "    c.p = tmp; va[2] = tmp; q.push_back(tmp); arr[0] = tmp;\n"
      "    $display(\"[%s] [%s] [%s] [%s]\", c.p.s, va[2].s, q[1].s, "
      "arr[0].s);\n"
      "    $display(\"[%s]\", mk().s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out,
            "[in a class property]\n[in an associative element]\n"
            "[in a queue element]\n[in an array element]\n"
            "[copied in whole] [copied in whole] [copied in whole] "
            "[copied in whole]\n[from a function]\n");
}

TEST(StructType, UnpackedMembersStartAtTheirTypesDefaults) {
  SimFixture f;
  auto out = RunCapture(
      "module t;\n"
      "  typedef struct {logic [3:0] l; int i; string s;} lis_t;\n"
      "  typedef struct {logic [3:0] l; logic k;} ll_t;\n"
      "  lis_t a, b;\n"
      "  ll_t c;\n"
      "  initial begin\n"
      "    $display(\"%b %0d [%s] %b %b\", a.l, a.i, a.s, c.l, c.k);\n"
      "    b = '{4'bz01x, 5, \"s\"};\n"
      "    $display(\"%b %0d [%s]\", b.l, b.i, b.s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "xxxx 0 [] xxxx x\nz01x 5 [s]\n");
}

TEST(UnpackedStructDynamicMember, ADynamicMemberIsSizedWrittenAndRead) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { int a; byte data[]; } h_t;\n"
      "module t;\n"
      "  h_t w;\n"
      "  initial begin\n"
      "    w.data = new[3];\n"
      "    w.data[1] = 9;\n"
      "    w.a = 5;\n"
      "    $display(\"%0d %0d %0d %0d\", w.data.size(), w.data[1], w.data[0],\n"
      "             w.a);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "3 9 0 5\n");
}

TEST(UnpackedStructDynamicMember, ADynamicMembersInitializerIsTaken) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { int a = 7; byte data[] = {1, 2, 3, 4}; } h_t;\n"
      "class P; h_t h; endclass\n"
      "module t;\n"
      "  h_t m;\n"
      "  initial begin\n"
      "    static P p = new;\n"
      "    $display(\"%0d %0d %0d | %0d %0d %0d\", m.a, m.data.size(),\n"
      "             m.data[3], p.h.a, p.h.data.size(), p.h.data[2]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "7 4 4 | 7 4 3\n");
}

TEST(UnpackedStructDynamicMember, AStructAssignmentCopiesTheDynamicMember) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { byte data[]; } h_t;\n"
      "module t;\n"
      "  h_t x, y;\n"
      "  initial begin\n"
      "    x.data = new[2];\n"
      "    x.data[0] = 4;\n"
      "    y = x;\n"
      "    x.data[0] = 6;\n"
      "    $display(\"%0d %0d %0d\", y.data.size(), y.data[0], x.data[0]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 4 6\n");
}

TEST(UnpackedStructDynamicMember, AnUnwrittenMemberIsEmptyAndGrowsByMethod) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { byte data[]; } h_t;\n"
      "module t;\n"
      "  h_t e, c;\n"
      "  initial begin\n"
      "    $display(\"%0d\", e.data.size());\n"
      "    e.data = new[1];\n"
      "    c = e;\n"
      "    e.data = new[2](e.data);\n"
      "    e.data[1] = 4;\n"
      "    $display(\"%0d %0d %0d\", e.data.size(), e.data[1], "
      "c.data.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "0\n2 4 1\n");
}

TEST(UnpackedStructDynamicMember, AQueueMemberGrowsAndACopyKeepsItsOwn) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { byte data[$]; } h_t;\n"
      "module t;\n"
      "  h_t e, c;\n"
      "  initial begin\n"
      "    e.data = '{0};\n"
      "    c = e;\n"
      "    e.data.push_back(4);\n"
      "    $display(\"%0d %0d %0d\", e.data.size(), e.data[1], "
      "c.data.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 4 1\n");
}

TEST(UnpackedStructDynamicMember,
     AnInPlaceLocalStructureHoldsAQueueAndAnAssociativeMember) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  function automatic int f();\n"
      "    struct { int q[$]; int a[string]; int k; } l;\n"
      "    l.q.push_back(4);\n"
      "    l.q.push_back(5);\n"
      "    l.a[\"x\"] = 6;\n"
      "    l.k = 7;\n"
      "    return l.q[1] * 1000 + l.a[\"x\"] * 100 + l.k * 10 + l.q.size() +\n"
      "           l.a.num();\n"
      "  endfunction\n"
      "  initial $display(\"%0d\", f());\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5673\n");
}

TEST(UnpackedStructDynamicMember,
     AHandleBeyondTheAssociativeTableNamesNoArray) {
  SimFixture f;
  EXPECT_EQ(AssocMemberObject(MakeLogic4VecVal(f.arena, 64, uint64_t{1} << 40U),
                              f.ctx),
            nullptr);
}

TEST(UnpackedStructDynamicMember, AQueueMemberTakesInsertAndDelete) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { int q[$]; } h_t;\n"
      "module t;\n"
      "  h_t e;\n"
      "  initial begin\n"
      "    e.q.push_back(1);\n"
      "    e.q.push_back(3);\n"
      "    e.q.insert(1, 2);\n"
      "    $display(\"%0d %0d %0d %0d\", e.q.size(), e.q[0], e.q[1], e.q[2]);\n"
      "    e.q.delete(0);\n"
      "    $display(\"%0d %0d\", e.q.size(), e.q[0]);\n"
      "    e.q.delete();\n"
      "    $display(\"%0d\", e.q.size());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "3 1 2 3\n2 2\n0\n");
}

TEST(UnpackedStructDynamicMember, ABoundedQueueMemberKeepsToItsBound) {
  SimFixture f;
  std::string out = RunCapture(
      "typedef struct { byte data[$:1]; } h_t;\n"
      "module t;\n"
      "  h_t e;\n"
      "  initial begin\n"
      "    e.data.push_back(5);\n"
      "    e.data.push_back(6);\n"
      "    e.data.push_back(7);\n"
      "    $display(\"%0d %0d %0d\", e.data.size(), e.data[0], e.data[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 5 6\n");
}

TEST(UnpackedStructArrayMember, AMemberSizedByAParameterHoldsThatMany) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  localparam int N = 3;\n"
      "  typedef struct { int a[N]; int b[N-1:0]; int c[N-1]; } s_t;\n"
      "  s_t s;\n"
      "  initial begin\n"
      "    s.a[0] = 1;\n"
      "    s.a[2] = 5;\n"
      "    s.b[2] = 6;\n"
      "    s.c[1] = 7;\n"
      "    $display(\"%0d %0d %0d %0d\", s.a[0], s.a[2], s.b[2], s.c[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "1 5 6 7\n");
}

TEST(UnpackedStructDynamicMember, AQueueMembersParameterBoundIsKept) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  localparam int N = 3;\n"
      "  typedef struct { byte q[$:N-2]; } h_t;\n"
      "  h_t e;\n"
      "  initial begin\n"
      "    e.q.push_back(5);\n"
      "    e.q.push_back(6);\n"
      "    e.q.push_back(7);\n"
      "    $display(\"%0d %0d %0d\", e.q.size(), e.q[0], e.q[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "2 5 6\n");
}

TEST(StructWrittenInDeclaration, MembersSizedByParametersTakeEachInstances) {
  SimFixture f;
  std::string out = RunCapture(
      "module m #(parameter int W = 2, N = 2);\n"
      "  struct packed { logic [W-1:0] hi; logic [W-1:0] lo; } p;\n"
      "  struct { int a[N]; byte q[$:N-2]; } s;\n"
      "  initial begin\n"
      "    #W;\n"
      "    p = '1;\n"
      "    p.lo = 0;\n"
      "    s.a[N-1] = 5;\n"
      "    s.q.push_back(1);\n"
      "    s.q.push_back(2);\n"
      "    s.q.push_back(3);\n"
      "    $display(\"%0d %0d %0d %0d %0d\", W, $bits(p), p, s.a[N-1],\n"
      "             s.q.size());\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  m #(4, 3) a();\n"
      "  m #(8, 4) b();\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "4 8 240 5 2\n8 16 65280 5 3\n");
}

TEST(UnpackedStructClassMember, AHandleCopiedThroughAClassMemberIsKept) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x; function new(int v); x = v; endfunction endclass\n"
      "module t;\n"
      "  typedef struct { int i; C h; } st;\n"
      "  st s;\n"
      "  struct { C a; byte b; C c; } u;\n"
      "  C one, two, three, r1, r2, r3;\n"
      "  initial begin\n"
      "    one = new(1);\n"
      "    two = new(5);\n"
      "    three = new(7);\n"
      "    s.h = two;\n"
      "    u.a = three;\n"
      "    u.b = 8;\n"
      "    u.c = two;\n"
      "    r1 = s.h;\n"
      "    r2 = u.a;\n"
      "    r3 = u.c;\n"
      "    $display(\"%0d %0d %0d %0d\", r1.x, r2.x, r3.x, u.b);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5 7 5 8\n");
}

TEST(UnpackedStructClassMember, AMemberDeclaredThroughAClassTypedefIsAHandle) {
  SimFixture f;
  std::string out = RunCapture(
      "class C; int x; function new(int v); x = v; endfunction endclass\n"
      "module t;\n"
      "  typedef C c_t;\n"
      "  typedef c_t cc_t;\n"
      "  typedef struct { int i; c_t h; cc_t k; } st;\n"
      "  st s;\n"
      "  C one, r1, r2;\n"
      "  initial begin\n"
      "    one = new(1);\n"
      "    s.h = new(5);\n"
      "    s.k = new(7);\n"
      "    s.i = 9;\n"
      "    r1 = s.h;\n"
      "    r2 = s.k;\n"
      "    $display(\"%0d %0d %0d\", r1.x, r2.x, s.i);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "5 7 9\n");
}

std::string RunShortrealMemberWrite(const std::string& decls,
                                    const std::string& body) {
  SimFixture f;
  return RunCapture("module top;\n" + decls + "  initial begin\n" + body +
                        "  end\n"
                        "endmodule\n",
                    f);
}

TEST(ShortrealMemberSelectWrite, StaticStructureKeepsTheValue) {
  EXPECT_EQ(
      RunShortrealMemberWrite("  typedef struct { shortreal r; int k; } s_t;\n"
                              "  s_t m;\n",
                              "    m.r = 1.5;\n"
                              "    m.k = 3;\n"
                              "    $display(\"%0.2f %0d\", m.r, m.k);\n"),
      "1.50 3\n");
}

TEST(ShortrealMemberSelectWrite, NestedStructureMemberKeepsTheValue) {
  EXPECT_EQ(RunShortrealMemberWrite("  typedef struct { shortreal r; } in_t;\n"
                                    "  typedef struct { in_t inner; } out_t;\n"
                                    "  out_t n;\n",
                                    "    n.inner.r = 2.5;\n"
                                    "    $display(\"%0.2f\", n.inner.r);\n"),
            "2.50\n");
}

TEST(ShortrealMemberSelectWrite, ArrayElementMemberKeepsTheValue) {
  EXPECT_EQ(RunShortrealMemberWrite("  typedef struct { shortreal r; } s_t;\n"
                                    "  s_t arr [2];\n",
                                    "    arr[1].r = 4.5;\n"
                                    "    $display(\"%0.2f\", arr[1].r);\n"),
            "4.50\n");
}

TEST(ShortrealMemberSelectWrite, CompoundAssignmentUpdatesTheValue) {
  EXPECT_EQ(RunShortrealMemberWrite("  typedef struct { shortreal r; } s_t;\n"
                                    "  s_t m;\n",
                                    "    m = '{1.5};\n"
                                    "    m.r += 1.0;\n"
                                    "    $display(\"%0.2f\", m.r);\n"),
            "2.50\n");
}

TEST(ShortrealMemberSelectWrite, RealMemberOfAStaticStructureKeepsTheValue) {
  EXPECT_EQ(RunShortrealMemberWrite("  typedef struct { real r; int k; } s_t;\n"
                                    "  s_t m;\n",
                                    "    m.r = 1.5;\n"
                                    "    m.k = 3;\n"
                                    "    $display(\"%0.2f %0d\", m.r, m.k);\n"),
            "1.50 3\n");
}

TEST(ShortrealMemberSelectWrite, PatternFillsTheShortrealMembers) {
  EXPECT_EQ(
      RunShortrealMemberWrite("  typedef struct { shortreal i, r; } c_t;\n"
                              "  c_t c;\n",
                              "    c = '{2.5, 1.5};\n"
                              "    $display(\"%0.2f %0.2f\", c.i, c.r);\n"),
      "2.50 1.50\n");
}

TEST(ShortrealMemberSelectWrite, FunctionResultMemberKeepsTheValue) {
  EXPECT_EQ(RunShortrealMemberWrite("  typedef struct { shortreal r; } s_t;\n"
                                    "  s_t got;\n"
                                    "  function s_t make(shortreal v);\n"
                                    "    make.r = v;\n"
                                    "  endfunction\n",
                                    "    got = make(5.5);\n"
                                    "    $display(\"%0.2f\", got.r);\n"),
            "5.50\n");
}

TEST(ShortrealMemberSelectWrite, AutomaticStructureMemberKeepsTheValue) {
  EXPECT_EQ(RunShortrealMemberWrite(
                "  typedef struct { shortreal r; } s_t;\n"
                "  function automatic shortreal through_local(shortreal v);\n"
                "    s_t t;\n"
                "    t.r = v;\n"
                "    return t.r;\n"
                "  endfunction\n",
                "    $display(\"%0.2f\", through_local(6.5));\n"),
            "6.50\n");
}

TEST(ShortrealMemberSelectWrite, EveryKindOfValueIsConvertedToTheMember) {
  EXPECT_EQ(
      RunShortrealMemberWrite("  typedef struct { shortreal r; int k; } s_t;\n"
                              "  s_t m;\n"
                              "  real d = 2.5;\n"
                              "  int k = 3;\n"
                              "  byte b = -4;\n"
                              "  shortreal v = 1.25;\n",
                              "    m.r = d; $write(\"%0.2f \", m.r);\n"
                              "    m.r = k; $write(\"%0.2f \", m.r);\n"
                              "    m.r = b; $write(\"%0.2f \", m.r);\n"
                              "    m.r = 7; $write(\"%0.2f \", m.r);\n"
                              "    m.r = 4'b1010; $write(\"%0.2f \", m.r);\n"
                              "    m.r = d * 3; $write(\"%0.2f \", m.r);\n"
                              "    m.r = v + v; $write(\"%0.2f \", m.r);\n"
                              "    m.r = v; $display(\"%0.2f\", m.r);\n"),
      "2.50 3.00 -4.00 7.00 10.00 7.50 2.50 1.25\n");
}

TEST(ShortrealMemberSelectWrite, EveryAssignmentConvertsTheValue) {
  EXPECT_EQ(
      RunShortrealMemberWrite("  typedef struct { shortreal r; } s_t;\n"
                              "  s_t a, b, c, n;\n"
                              "  real d = 2.5;\n"
                              "  int k = 3;\n"
                              "  assign c.r = d;\n",
                              "    a.r = k;\n"
                              "    b.r <= d;\n"
                              "    n = '{1.5};\n"
                              "    n.r += k;\n"
                              "    #1 $display(\"%0.2f %0.2f %0.2f %0.2f\", "
                              "a.r, b.r, c.r, n.r);\n"),
      "3.00 2.50 2.50 4.50\n");
}

TEST(ShortrealMemberSelectWrite,
     ALiteralWrittenToAnAutomaticOrAResultMemberIsConverted) {
  EXPECT_EQ(
      RunShortrealMemberWrite("  typedef struct { shortreal i, r; } s_t;\n"
                              "  s_t a = '{1.0, 2.5};\n"
                              "  s_t got;\n"
                              "  function automatic shortreal lit();\n"
                              "    s_t t;\n"
                              "    t.r = 6.5;\n"
                              "    return t.r;\n"
                              "  endfunction\n"
                              "  function s_t make();\n"
                              "    make.i = 6.0;\n"
                              "    make.r = a.r;\n"
                              "  endfunction\n",
                              "    got = make();\n"
                              "    $display(\"%0.2f %0.2f %0.2f\", lit(), "
                              "got.i, got.r);\n"),
      "6.50 6.00 2.50\n");
}

struct ShortrealPlace {
  const char* open;
  const char* close;
};

constexpr ShortrealPlace kShortrealPlaces[] = {
    {"module top;\n", "endmodule\n"},
    {"module top; d u(); endmodule\ninterface d;\n", "endinterface\n"},
    {"module top; d u(); endmodule\nprogram d;\n", "endprogram\n"},
    {"module top;\n  if (1) begin : g\n", "  end\nendmodule\n"},
};

TEST(ShortrealMemberSelectWrite, AMemberOfAStructureInEachDesignElement) {
  for (const ShortrealPlace& place : kShortrealPlaces) {
    const std::string kSource =
        std::string(
            "package pk; typedef struct { shortreal r; } st; "
            "endpackage\n") +
        place.open +
        "  typedef struct { shortreal r; } st;\n"
        "  struct { shortreal r; } s;\n"
        "  st t;\n"
        "  pk::st p;\n"
        "  real d = 2.5;\n"
        "  initial begin\n"
        "    s.r = d; t.r = 3; p.r = 1.5;\n"
        "    $display(\"%0.2f %0.2f %0.2f\", s.r, t.r, p.r);\n"
        "  end\n" +
        place.close;
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "2.50 3.00 1.50\n");
  }
}

TEST(ShortrealMemberSelectWrite,
     AMemberOfAPackageUnitHierarchicalOrSubroutineStructure) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  typedef struct { shortreal r; } st;\n"
                       "  st ps;\n"
                       "endpackage\n"
                       "typedef struct { shortreal r; } ust;\n"
                       "ust us;\n"
                       "module c;\n"
                       "  ust cs;\n"
                       "endmodule\n"
                       "module top;\n"
                       "  c u();\n"
                       "  real d = 2.5;\n"
                       "  shortreal o;\n"
                       "  function automatic shortreal fa(real x);\n"
                       "    ust l;\n"
                       "    l.r = x;\n"
                       "    return l.r;\n"
                       "  endfunction\n"
                       "  function shortreal fs(int x);\n"
                       "    ust l;\n"
                       "    l.r = x;\n"
                       "    return l.r;\n"
                       "  endfunction\n"
                       "  task automatic tw(output shortreal r);\n"
                       "    ust l;\n"
                       "    l.r = d;\n"
                       "    r = l.r;\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    pk::ps.r = d; us.r = 4; u.cs.r = 5.5; tw(o);\n"
                       "    $display(\"%0.2f %0.2f %0.2f %0.2f %0.2f %0.2f\", "
                       "pk::ps.r, us.r, u.cs.r, fa(6.5), fs(7), o);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "2.50 4.00 5.50 6.50 7.00 2.50\n");
}

std::string FillQueueAndDynamic(const std::string& s) {
  return "    " + s + ".q.push_back(4); " + s + ".q.push_back(5); " + s +
         ".d = new[3]; " + s + ".d[2] = 7;\n";
}

std::string ShowQueueAndDynamic(const std::string& s) {
  return "    $display(\"%0d %0d %0d %0d\", " + s + ".q.size(), " + s +
         ".q[1], " + s + ".d.size(), " + s + ".d[2]);\n";
}

TEST(UnpackedStructDynamicMember,
     AMemberReachedByAHierarchicalOrPackageNameHoldsItsElements) {
  SimFixture f;
  const std::string kSrc =
      "typedef struct {int q[$]; int d[];} h_t;\n"
      "h_t s;\n"
      "package p;\n  h_t s;\nendpackage\n"
      "module n;\n  h_t s;\nendmodule\n"
      "interface ifc;\n  h_t s;\nendinterface\n"
      "module t;\n"
      "  h_t s;\n"
      "  if (1) begin : g\n    h_t s;\n  end\n"
      "  n u();\n"
      "  ifc v();\n"
      "  initial begin\n" +
      FillQueueAndDynamic("g.s") + FillQueueAndDynamic("u.s") +
      FillQueueAndDynamic("v.s") + FillQueueAndDynamic("p::s") +
      FillQueueAndDynamic("$unit::s") + ShowQueueAndDynamic("g.s") +
      ShowQueueAndDynamic("u.s") + ShowQueueAndDynamic("v.s") +
      ShowQueueAndDynamic("p::s") + ShowQueueAndDynamic("$unit::s") +
      "    $display(\"%0d %0d\", s.q.size(), s.d.size());\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunCapture(kSrc, f),
            "2 5 3 7\n2 5 3 7\n2 5 3 7\n2 5 3 7\n2 5 3 7\n0 0\n")
      << kSrc;
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
