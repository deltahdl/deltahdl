#include <gtest/gtest.h>

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_set>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_class_object.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "simulator/class_object.h"
#include "simulator/evaluation.h"

using namespace delta;

namespace {

TEST(ClassAssignRenameSim, ShallowCopyCopiesRngState) {
  SimFixture f;
  auto* type = MakeClassType(f, "R", {"x"});
  auto [h, obj] = MakeObj(f, type);
  obj->rng_seed = 0xC0FFEEu;
  obj->rng_initialized = true;
  obj->rng.seed(obj->rng_seed);
  (void)obj->rng();
  (void)obj->rng();

  const std::unique_ptr<ClassObject> kCopy = obj->ShallowCopy(f.arena);
  EXPECT_EQ(kCopy->rng_seed, 0xC0FFEEu);
  EXPECT_TRUE(kCopy->rng_initialized);
  EXPECT_EQ(kCopy->rng, obj->rng);
}

TEST(ClassAssignRenameSim, E2eShallowCopyDoesNotRerunFieldInitializer) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int x = 7;\n"
      "endclass\n"
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    C p1, p2;\n"
      "    p1 = new;\n"
      "    p1.x = 42;\n"
      "    p2 = new p1;\n"
      "    result = p2.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"result", 42u}});
}

TEST(ClassAssignRenameSim, ShallowCopyPreservesDerivedType) {
  SimFixture f;
  auto* base = MakeClassType(f, "Base", {"j"});
  auto* ext = MakeClassType(f, "Ext", {"x"});
  ext->parent = base;

  auto [h, obj] = MakeObj(f, ext);
  obj->SetProperty("j", MakeLogic4VecVal(f.arena, 32, 5));
  obj->SetProperty("x", MakeLogic4VecVal(f.arena, 32, 9));

  const std::unique_ptr<ClassObject> kCopy = obj->ShallowCopy(f.arena);
  EXPECT_EQ(kCopy->type, ext);
  EXPECT_EQ(kCopy->GetProperty("j", f.arena).ToUint64(), 5u);
  EXPECT_EQ(kCopy->GetProperty("x", f.arena).ToUint64(), 9u);
}

TEST(ClassAssignRenameSim, ShallowCopyGivesEachPropertyItsOwnWords) {
  SimFixture f;
  auto* type = MakeClassType(f, "P", {"lo", "hi"});
  auto [h, obj] = MakeObj(f, type);
  obj->SetProperty("lo", MakeLogic4VecVal(f.arena, 32, 0xDEADBEEFu));
  Logic4Vec hi = MakeLogic4Vec(f.arena, 96);
  hi.words[0].aval = 0x0123456789ABCDEFull;
  hi.words[1].aval = 0x00000000FEEDFACEull;
  hi.words[1].bval = 0x00000000F0000000ull;
  obj->SetProperty("hi", hi);

  const std::unique_ptr<ClassObject> kCopy = obj->ShallowCopy(f.arena);
  ASSERT_EQ(kCopy->properties.size(), obj->properties.size());
  for (const auto& [kName, kVal] : obj->properties) {
    SCOPED_TRACE(kName);
    auto it = kCopy->properties.find(kName);
    ASSERT_NE(it, kCopy->properties.end());
    ASSERT_NO_FATAL_FAILURE(ExpectOwnWordsCopy(kVal, it->second));
  }
}

TEST(ClassAssignRenameSim, ShallowCopyPropertyDepositLeavesTheSourceIntact) {
  SimFixture f;
  auto* type = MakeClassType(f, "P", {"x"});
  auto [h, obj] = MakeObj(f, type);
  obj->SetProperty("x", MakeLogic4VecVal(f.arena, 32, 0xDEADBEEFu));

  const std::unique_ptr<ClassObject> kCopy = obj->ShallowCopy(f.arena);
  DepositBitField(kCopy->properties["x"], 0, MakeLogic4VecVal(f.arena, 8, 0),
                  8);
  EXPECT_EQ(kCopy->properties["x"].ToUint64(), 0xDEADBE00u);
  EXPECT_EQ(obj->properties["x"].ToUint64(), 0xDEADBEEFu);
}

TEST(ClassAssignRenameSim, E2eHandleAssignmentAliasesObject) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    C p1, p2;\n"
      "    p1 = new;\n"
      "    p1.x = 10;\n"
      "    p2 = p1;\n"
      "    p2.x = 42;\n"
      "    result = p1.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"result", 42u}});
}

TEST(ClassAssignRenameSim, E2eShallowCopyCopiesProperties) {
  EXPECT_EQ(RunAndGet("class C;\n"
                      "  int x;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    C p1, p2;\n"
                      "    p1 = new;\n"
                      "    p1.x = 42;\n"
                      "    p2 = new p1;\n"
                      "    result = p2.x;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            42u);
}

TEST(ClassAssignRenameSim, E2eShallowCopyCreatesIndependentObject) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    C p1, p2;\n"
      "    p1 = new;\n"
      "    p1.x = 10;\n"
      "    p2 = new p1;\n"
      "    p2.x = 99;\n"
      "    r1 = p1.x;\n"
      "    r2 = p2.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 10u}, {"r2", 99u}});
}

TEST(ClassAssignRenameSim, E2eShallowCopyDoesNotCallConstructor) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int x;\n"
      "  function new();\n"
      "    x = 999;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    C p1, p2;\n"
      "    p1 = new;\n"
      "    p1.x = 42;\n"
      "    p2 = new p1;\n"
      "    result = p2.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"result", 42u}});
}

TEST(ClassAssignRenameSim, E2eShallowCopySharesNestedHandle) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Inner;\n"
      "  int val;\n"
      "endclass\n"
      "class Outer;\n"
      "  int x;\n"
      "  Inner a;\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    Outer o1, o2;\n"
      "    o1 = new;\n"
      "    o1.a = new;\n"
      "    o1.a.val = 77;\n"
      "    o2 = new o1;\n"
      "    r1 = o2.a.val;\n"
      "    o2.a.val = 88;\n"
      "    r2 = o1.a.val;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 77u}, {"r2", 88u}});
}

TEST(ClassAssignRenameSim, E2eChainedMemberAccess) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class A;\n"
      "  int j;\n"
      "endclass\n"
      "class B;\n"
      "  int i;\n"
      "  A a;\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    B b1;\n"
      "    b1 = new;\n"
      "    b1.i = 1;\n"
      "    b1.a = new;\n"
      "    b1.a.j = 50;\n"
      "    r1 = b1.i;\n"
      "    r2 = b1.a.j;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 1u}, {"r2", 50u}});
}

TEST(ClassAssignRenameSim, E2eShallowCopyWithInheritance) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class Base;\n"
      "  int j;\n"
      "endclass\n"
      "class Ext extends Base;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    Ext e;\n"
      "    Base b;\n"
      "    Base b2;\n"
      "    e = new;\n"
      "    e.j = 5;\n"
      "    e.x = 9;\n"
      "    b = e;\n"
      "    b2 = new b;\n"
      "    r1 = b2.j;\n"
      "    r2 = b.j;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 5u}, {"r2", 5u}});
}

TEST(ClassAssignRenameSim, E2eShallowCopyMultipleProperties) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int a;\n"
      "  int b;\n"
      "  int c;\n"
      "endclass\n"
      "module t;\n"
      "  int ra, rb, rc;\n"
      "  initial begin\n"
      "    C p1, p2;\n"
      "    p1 = new;\n"
      "    p1.a = 1;\n"
      "    p1.b = 2;\n"
      "    p1.c = 3;\n"
      "    p2 = new p1;\n"
      "    ra = p2.a;\n"
      "    rb = p2.b;\n"
      "    rc = p2.c;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"ra", 1u}, {"rb", 2u}, {"rc", 3u}});
}

TEST(ClassAssignRenameSim, E2eShallowCopyCopiesStringProperty) {
  const char* src =
      "class C;\n"
      "  string s;\n"
      "endclass\n"
      "module t;\n"
      "  int copied;\n"
      "  int independent;\n"
      "  initial begin\n"
      "    C p1, p2;\n"
      "    p1 = new;\n"
      "    p1.s = \"hello\";\n"
      "    p2 = new p1;\n"
      "    copied = (p2.s == \"hello\") ? 1 : 0;\n"
      "    p1.s = \"world\";\n"
      "    independent = (p2.s == \"hello\") ? 1 : 0;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "copied"), 1u);
  EXPECT_EQ(RunAndGet(src, "independent"), 1u);
}

TEST(ClassAssignRenameSim, E2eShallowCopyCopiesRandModeStatus) {
  const char* src =
      "class C;\n"
      "  rand bit [7:0] x;\n"
      "endclass\n"
      "module t;\n"
      "  int copied;\n"
      "  int fresh;\n"
      "  initial begin\n"
      "    C p1, p2, p3;\n"
      "    p1 = new;\n"
      "    p1.x.rand_mode(0);\n"
      "    p2 = new p1;\n"
      "    copied = p2.x.rand_mode();\n"
      "    p3 = new;\n"
      "    fresh = p3.x.rand_mode();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "copied"), 0u);
  EXPECT_EQ(RunAndGet(src, "fresh"), 1u);
}

TEST(ClassAssignRenameSim, E2eShallowCopyCopiesConstraintModeStatus) {
  const char* src =
      "class C;\n"
      "  rand int x;\n"
      "  constraint c { x < 10; }\n"
      "endclass\n"
      "module t;\n"
      "  int copied;\n"
      "  int fresh;\n"
      "  initial begin\n"
      "    C p1, p2, p3;\n"
      "    p1 = new;\n"
      "    p1.c.constraint_mode(0);\n"
      "    p2 = new p1;\n"
      "    copied = p2.c.constraint_mode();\n"
      "    p3 = new;\n"
      "    fresh = p3.c.constraint_mode();\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "copied"), 0u);
  EXPECT_EQ(RunAndGet(src, "fresh"), 1u);
}

TEST(ClassAssignRenameSim, ShallowCopyCopiesRandcCyclicStateIndependently) {
  SimFixture f;
  auto* type = MakeClassType(f, "C", {"y"});
  auto [h, obj] = MakeObj(f, type);
  auto history = std::make_shared<std::unordered_set<int64_t>>();
  history->insert(0);
  history->insert(1);
  obj->randc_history["y"] = history;

  const std::unique_ptr<ClassObject> kCopy = obj->ShallowCopy(f.arena);

  ASSERT_TRUE(kCopy->randc_history.count("y"));
  EXPECT_EQ(kCopy->randc_history["y"]->size(), 2u);
  EXPECT_TRUE(kCopy->randc_history["y"]->count(0));
  EXPECT_TRUE(kCopy->randc_history["y"]->count(1));

  kCopy->randc_history["y"]->insert(2);
  EXPECT_EQ(obj->randc_history["y"]->size(), 2u);
  EXPECT_FALSE(obj->randc_history["y"]->count(2));
}

TEST(ClassAssignRenameSim, E2eDeclInitShallowCopyCopiesProperties) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    C c1;\n"
      "    c1 = new;\n"
      "    c1.x = 55;\n"
      "    begin\n"
      "      automatic C c2 = new c1;\n"
      "      result = c2.x;\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"result", 55u}});
}

TEST(ClassAssignRenameSim, E2eNewThisCopiesTheInvokingObjectsProperties) {
  EXPECT_EQ(RunAndGet("class C;\n"
                      "  int x;\n"
                      "  function new();\n"
                      "    x = 7;\n"
                      "  endfunction\n"
                      "  function int copied_x();\n"
                      "    C copy;\n"
                      "    copy = new this;\n"
                      "    return copy.x;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    C p;\n"
                      "    p = new;\n"
                      "    p.x = 42;\n"
                      "    result = p.copied_x();\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            42u);
}

TEST(ClassAssignRenameSim, E2eNewThisCopyIsADistinctObject) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int x;\n"
      "  function int copy_and_set();\n"
      "    C copy;\n"
      "    copy = new this;\n"
      "    copy.x = 99;\n"
      "    return copy.x;\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    C p;\n"
      "    p = new;\n"
      "    p.x = 10;\n"
      "    r2 = p.copy_and_set();\n"
      "    r1 = p.x;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 10u}, {"r2", 99u}});
}

TEST(ClassAssignRenameSim, E2eBareThisEvaluatesToTheInvokingObjectHandle) {
  EXPECT_EQ(RunAndGet("class C;\n"
                      "  int x;\n"
                      "  function C self();\n"
                      "    return this;\n"
                      "  endfunction\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    C p, q;\n"
                      "    p = new;\n"
                      "    p.x = 55;\n"
                      "    q = p.self();\n"
                      "    result = q.x;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            55u);
}

TEST(ClassAssignRenameSim, E2eDeclInitHandleAssignmentAliasesObject) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    C p1;\n"
      "    p1 = new;\n"
      "    p1.x = 33;\n"
      "    begin\n"
      "      automatic C p2 = p1;\n"
      "      p2.x = 77;\n"
      "      result = p1.x;\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"result", 77u}});
}

TEST(ClassAssignRenameSim, E2eShallowCopyCarriesRandcCyclicState) {
  const char* src =
      "class C;\n"
      "  randc bit [1:0] y;\n"
      "endclass\n"
      "module t;\n"
      "  int a, b, c, d, distinct;\n"
      "  int ok;\n"
      "  initial begin\n"
      "    C p1, p2;\n"
      "    p1 = new;\n"
      "    ok = p1.randomize();\n"
      "    a = p1.y;\n"
      "    ok = p1.randomize();\n"
      "    b = p1.y;\n"
      "    ok = p1.randomize();\n"
      "    c = p1.y;\n"
      "    p2 = new p1;\n"
      "    ok = p2.randomize();\n"
      "    d = p2.y;\n"
      "    distinct = (d != a && d != b && d != c) ? 1 : 0;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "distinct"), 1u);
}

TEST(ClassAssignRenameSim, E2eShallowCopyCarriesRngStream) {
  const char* src =
      "class C;\n"
      "  rand int x;\n"
      "endclass\n"
      "module t;\n"
      "  int r1, r2, same;\n"
      "  int ok;\n"
      "  initial begin\n"
      "    C p1, p2;\n"
      "    p1 = new;\n"
      "    ok = p1.randomize();\n"
      "    p2 = new p1;\n"
      "    ok = p1.randomize();\n"
      "    ok = p2.randomize();\n"
      "    r1 = p1.x;\n"
      "    r2 = p2.x;\n"
      "    same = (r1 == r2) ? 1 : 0;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(RunAndGet(src, "same"), 1u);
}

TEST(ClassAssignRenameSim, E2eShallowCopyCopiesQueueProperty) {
  EXPECT_EQ(RunAndGet("class C;\n"
                      "  int q[$];\n"
                      "endclass\n"
                      "module t;\n"
                      "  int out;\n"
                      "  initial begin\n"
                      "    static C a = new;\n"
                      "    C b;\n"
                      "    a.q.push_back(1);\n"
                      "    a.q.push_back(2);\n"
                      "    b = new a;\n"
                      "    b.q.push_back(3);\n"
                      "    out = b.q.size() * 100 + a.q.size() * 10 + b.q[$];\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            323u);
}

TEST(ClassAssignRenameSim, ShallowCopyCopiesADynamicArrayOfUntouchedQueues) {
  EXPECT_EQ(RunAndGet("class C;\n"
                      "  int d[][$];\n"
                      "endclass\n"
                      "module t;\n"
                      "  int out;\n"
                      "  initial begin\n"
                      "    static C a = new;\n"
                      "    C b;\n"
                      "    a.d = new[2];\n"
                      "    b = new a;\n"
                      "    b.d[1].push_back(4);\n"
                      "    out = b.d[0].size() * 100 + b.d[1].size() * 10 +\n"
                      "          a.d[1].size();\n"
                      "  end\n"
                      "endmodule\n",
                      "out"),
            10u);
}

TEST(ClassAssignRenameSim, ClassVariableIsNullUntilAnObjectIsCreated) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package pk;\n"
      "  class Q; int v; endclass\n"
      "  Q pv;\n"
      "  function int f(); Q l; return (pv == null) * 10 + (l == null); "
      "endfunction\n"
      "endpackage\n"
      "class P; int v; endclass\n"
      "class H; P p; static P sp; endclass\n"
      "P uv;\n"
      "module t;\n"
      "  P m;\n"
      "  H h = new;\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8, r9;\n"
      "  initial begin\n"
      "    automatic P a;\n"
      "    static P s;\n"
      "    r1 = m == null; r2 = h.p == null; r3 = H::sp == null;\n"
      "    r4 = a == null; r5 = s == null; r6 = pk::pv == null;\n"
      "    r7 = pk::f(); r8 = uv == null;\n"
      "    m = new;\n"
      "    r9 = m == null;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 1u},
                    {"r2", 1u},
                    {"r3", 1u},
                    {"r4", 1u},
                    {"r5", 1u},
                    {"r6", 1u},
                    {"r7", 11u},
                    {"r8", 1u},
                    {"r9", 0u}});
}

TEST(ClassAssignRenameSim, ShallowCopyCopiesEveryKindOfProperty) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class A; int j = 5; endclass\n"
      "class C;\n"
      "  real r; string s; int fa[3]; int da[]; int aa[string];\n"
      "  typedef struct { int x; byte y; } st_t;\n"
      "  st_t st;\n"
      "  enum {E0, E1, E2} e;\n"
      "  A a = new;\n"
      "endclass\n"
      "module t;\n"
      "  C c = new, d;\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11;\n"
      "  initial begin\n"
      "    c.r = 2.5; c.s = \"hi\"; c.fa = '{1, 2, 3}; c.da = new[2];\n"
      "    c.da[1] = 4; c.aa[\"k\"] = 5; c.st = '{6, 7}; c.e = C::E2;\n"
      "    c.a.j = 11;\n"
      "    d = new c;\n"
      "    r1 = d.r * 10; r2 = d.s == \"hi\"; r3 = d.fa[2]; r4 = d.da[1];\n"
      "    r5 = d.aa[\"k\"]; r6 = d.st.y; r7 = d.e;\n"
      "    d.r = 1.5; d.s = \"x\"; d.fa[0] = 9; d.da[1] = 8; d.aa[\"k\"] = 1;\n"
      "    d.st.x = 0; d.e = C::E0;\n"
      "    r8 = c.r * 10 + c.fa[0] * 100 + c.da[1] * 1000 + c.aa[\"k\"] * "
      "10000;\n"
      "    r9 = c.st.x * 10 + c.e + (c.s == \"hi\") * 100;\n"
      "    d.a.j = 50;\n"
      "    r10 = c.a.j;\n"
      "    r11 = d.a == c.a;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 25u},
                    {"r2", 1u},
                    {"r3", 3u},
                    {"r4", 4u},
                    {"r5", 5u},
                    {"r6", 7u},
                    {"r7", 2u},
                    {"r8", 54125u},
                    {"r9", 162u},
                    {"r10", 50u},
                    {"r11", 1u}});
}

TEST(ClassAssignRenameSim, ShallowCopyRunsInEveryPlaceAndFromAnyHandle) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C; int i = 1; endclass\n"
      "package pk;\n"
      "  class K; int i = 1; endclass\n"
      "  function int f(K c); K d; d = new c; d.i = 9; return c.i * 10 + "
      "d.i; endfunction\n"
      "endpackage\n"
      "function int uf(C c); C d; d = new c; d.i = 8; return c.i * 10 + "
      "d.i; endfunction\n"
      "class O;\n"
      "  function int g(C c); C d; d = new c; d.i = 7; return c.i * 10 + "
      "d.i; endfunction\n"
      "endclass\n"
      "class Q; static C proto = new; C mine = new proto; endclass\n"
      "interface ifc;\n"
      "  int r;\n"
      "  C c = new;\n"
      "  initial begin C d; #1 d = new c; d.i = 6; r = c.i * 10 + d.i; end\n"
      "endinterface\n"
      "module t;\n"
      "  C c = new;\n"
      "  C arr[2];\n"
      "  O o = new;\n"
      "  ifc i();\n"
      "  int r1, r2, r3, r4, r5, r6, r7, r8;\n"
      "  function C get(); return c; endfunction\n"
      "  initial begin\n"
      "    C e, g;\n"
      "    Q q;\n"
      "    automatic pk::K k = new;\n"
      "    r1 = pk::f(k); r2 = uf(c); r3 = o.g(c);\n"
      "    arr[1] = c;\n"
      "    e = new arr[1];\n"
      "    g = new get();\n"
      "    e.i = 4; g.i = 5;\n"
      "    r4 = (e != c) * 10 + c.i; r5 = (g != c) * 10 + c.i;\n"
      "    q = new;\n"
      "    Q::proto.i = 3;\n"
      "    r6 = (q.mine != Q::proto) * 10 + q.mine.i;\n"
      "    #2 r7 = i.r;\n"
      "    r8 = e.i * 10 + g.i;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design,
                   {{"r1", 19u},
                    {"r2", 18u},
                    {"r3", 17u},
                    {"r4", 11u},
                    {"r5", 11u},
                    {"r6", 11u},
                    {"r7", 16u},
                    {"r8", 45u}});
}

TEST(ClassAssignRenameSim,
     DISABLED_ShallowCopySetsEveryEmbeddedCovergroupHandleToNull) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C;\n"
      "  int v;\n"
      "  covergroup cg; coverpoint v; endgroup\n"
      "  covergroup cg2; coverpoint v; endgroup\n"
      "  function new(); cg = new; cg2 = new; endfunction\n"
      "endclass\n"
      "class D extends C; int w; endclass\n"
      "module t;\n"
      "  C a = new, b;\n"
      "  D d1 = new, d2;\n"
      "  int r1, r2, r3, r4, r5, r6;\n"
      "  initial begin\n"
      "    a.v = 3;\n"
      "    b = new a;\n"
      "    d2 = new d1;\n"
      "    r1 = b.cg == null; r2 = a.cg == null; r3 = b.cg2 == null;\n"
      "    r4 = d2.cg == null; r5 = d1.cg == null; r6 = b.v;\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(
      f, design,
      {{"r1", 1u}, {"r2", 0u}, {"r3", 1u}, {"r4", 1u}, {"r5", 0u}, {"r6", 3u}});
}

TEST(ClassAssignRenameSim,
     ShallowCopyKeepsTheSourcesCoverageAndSharesAnOutsideCovergroup) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "covergroup cg_t with function sample(int x);\n"
      "  coverpoint x;\n"
      "endgroup\n"
      "class C;\n"
      "  int v;\n"
      "  cg_t h;\n"
      "  covergroup cg; coverpoint v { bins z = {0}; } endgroup\n"
      "  function new(); cg = new; endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C a = new, b;\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    a.h = new;\n"
      "    b = new a;\n"
      "    r1 = b.h == a.h;\n"
      "    a.v = 0; b.v = 1;\n"
      "    a.cg.sample();\n"
      "    r2 = a.cg.get_inst_coverage();\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 1u}, {"r2", 100u}});
}

TEST(ClassAssignRenameSim, ShallowCopyKeepsTheClassOfAnAssociativeHandleArray) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  class D;\n"
                 "    int v;\n"
                 "    function int twice(); return 2 * v; endfunction\n"
                 "  endclass\n"
                 "  class C;\n"
                 "    D m [int];\n"
                 "  endclass\n"
                 "  C a, b;\n"
                 "  D d;\n"
                 "  initial begin\n"
                 "    a = new; d = new; d.v = 21;\n"
                 "    a.m[1] = d;\n"
                 "    b = new a;\n"
                 "    d.v = 23;\n"
                 "    $display(\"%0d %0d %0d\", b.m[1].v, b.m[1].twice(), "
                 "b.m.num());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "23 46 1\n");
  EXPECT_FALSE(f.has_errors);
}

constexpr const char* kCountedClass =
    "class C;\n"
    "  static int made;\n"
    "  int id;\n"
    "  C p;\n"
    "  function new(); made++; id = made; endfunction\n"
    "endclass\n";

TEST(ClassAssignRenameSim, AMemberAnElementAndACallAreCopiedIntoAVariable) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kCountedClass) +
                           "module t;\n"
                           "  C h, arr[2], a, b, c;\n"
                           "  function C held(); return h.p; endfunction\n"
                           "  initial begin\n"
                           "    h = new; h.p = new; arr[1] = new;\n"
                           "    a = new h.p;\n"
                           "    b = new arr[1];\n"
                           "    c = new held();\n"
                           "    $display(\"%0d %0d %0d %0d\", a.id, b.id, "
                           "c.id, C::made);\n"
                           "    $display(\"%0d %0d\", a == h.p, c == h.p);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "2 3 2 3\n0 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ClassAssignRenameSim, ACopyIsMadeIntoAnElementOfEachArrayOfHandles) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kCountedClass) +
                           "class H; C own[2]; endclass\n"
                           "module t;\n"
                           "  C h, s, arr[2], aa[string];\n"
                           "  H o;\n"
                           "  initial begin\n"
                           "    h = new; h.p = new; s = new; o = new;\n"
                           "    arr[0] = new s;\n"
                           "    arr[1] = new h.p;\n"
                           "    aa[\"k\"] = new h.p;\n"
                           "    o.own[1] = new h.p;\n"
                           "    $display(\"%0d %0d %0d %0d %0d\", arr[0].id, "
                           "arr[1].id, aa[\"k\"].id, o.own[1].id, C::made);\n"
                           "    $display(\"%0d %0d\", arr[0] == s, "
                           "arr[1] == h.p);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "3 2 2 2 3\n0 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ClassAssignRenameSim, ACopyIsMadeIntoEachKindOfProperty) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::string(kCountedClass) +
                     "class K;\n"
                     "  C own;\n"
                     "  static C shared;\n"
                     "  function void take(C o);\n"
                     "    own = new o;\n"
                     "    shared = new o.p;\n"
                     "  endfunction\n"
                     "endclass\n"
                     "module t;\n"
                     "  C a, h, s;\n"
                     "  K k;\n"
                     "  initial begin\n"
                     "    a = new; a.p = new; h = new; k = new;\n"
                     "    h.p = new a;\n"
                     "    k.take(a);\n"
                     "    s = K::shared;\n"
                     "    $display(\"%0d %0d %0d %0d\", h.p.id, k.own.id, "
                     "s.id, C::made);\n"
                     "    $display(\"%0d %0d\", h.p == a, k.own == a);\n"
                     "  end\n"
                     "endmodule\n",
                 f),
      "1 1 2 3\n0 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ClassAssignRenameSim, ACopyIsMadeByTheInitializerOfEachDeclaration) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string("package pk;\n") + kCountedClass +
                           "  C first = new;\n"
                           "  C second = new first;\n"
                           "endpackage\n"
                           "module t;\n"
                           "  import pk::*;\n"
                           "  C a = new;\n"
                           "  C b = new a;\n"
                           "  function automatic int local_id(C o);\n"
                           "    C c = new o;\n"
                           "    return c == o ? 0 : c.id;\n"
                           "  endfunction\n"
                           "  initial begin\n"
                           "    automatic C d = new a;\n"
                           "    automatic C p = pk::first, q = pk::second;\n"
                           "    $display(\"%0d %0d %0d\", q.id == p.id, "
                           "b.id == a.id, d.id == a.id);\n"
                           "    $display(\"%0d %0d\", local_id(a) == a.id, "
                           "C::made);\n"
                           "    $display(\"%0d %0d %0d\", q == p, b == a, "
                           "d == a);\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "1 1 1\n1 2\n0 0 0\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ClassAssignRenameSim, ACopyThroughABaseVariableKeepsTheDerivedClass) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class B; virtual function int f(); return 1; "
                       "endfunction endclass\n"
                       "class D extends B;\n"
                       "  int x;\n"
                       "  virtual function int f(); return x; endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  B b, arr[1];\n"
                       "  D d;\n"
                       "  initial begin\n"
                       "    d = new; d.x = 7; b = d;\n"
                       "    arr[0] = new b;\n"
                       "    d.x = 8;\n"
                       "    $display(\"%0d %0d\", arr[0].f(), b.f());\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "7 8\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ClassAssignRenameSim, ACopyThroughANullHandleIsReportedAndGivesNull) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; int x = 4; endclass\n"
                       "module t;\n"
                       "  C a, b;\n"
                       "  initial begin\n"
                       "    b = new;\n"
                       "    b = new a;\n"
                       "    $display(\"%0d\", b == null);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "shallow copy made through a null handle", 6,
                            "8.4"));
}

}  // namespace
