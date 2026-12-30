#include <gtest/gtest.h>

#include <string>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_class_object.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "helpers_weak_reference_places.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"

using namespace delta;

namespace {

TEST(ClassSim, WeakRefE2eGetQueriesReferentNotCleared) {
  EXPECT_EQ(RunAndGet("class obj;\n"
                      "  int x;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    obj strong_obj;\n"
                      "    weak_reference #(obj) wr;\n"
                      "    strong_obj = new();\n"
                      "    wr = new(strong_obj);\n"
                      "    result = (wr.get() == strong_obj);\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            1u);
}

TEST(ClassSim, WeakRefE2eGetQueriesReferentBuiltInDeclInit) {
  EXPECT_EQ(RunAndGet("class obj;\n"
                      "  int x;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    static obj strong_obj = new();\n"
                      "    static weak_reference #(obj) wr = new(strong_obj);\n"
                      "    result = (wr.get() == strong_obj);\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            1u);
}

TEST(ClassSim, WeakRefE2eGetResultIsUsableReferent) {
  EXPECT_EQ(RunAndGet("class obj;\n"
                      "  int x;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    obj strong_obj;\n"
                      "    obj got;\n"
                      "    weak_reference #(obj) wr;\n"
                      "    strong_obj = new();\n"
                      "    strong_obj.x = 42;\n"
                      "    wr = new(strong_obj);\n"
                      "    got = wr.get();\n"
                      "    result = got.x;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            42u);
}

TEST(ClassSim, WeakRefE2eGetReturnsNullAfterCleared) {
  EXPECT_EQ(RunAndGet("class obj;\n"
                      "  int x;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    obj strong_obj;\n"
                      "    weak_reference #(obj) wr;\n"
                      "    strong_obj = new();\n"
                      "    wr = new(strong_obj);\n"
                      "    wr.clear();\n"
                      "    result = (wr.get() == null);\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            1u);
}

TEST(ClassSim, WeakRefE2eGetInWaitDetectsCleared) {
  EXPECT_EQ(RunAndGet("class obj;\n"
                      "  int x;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    obj strong_obj;\n"
                      "    weak_reference #(obj) wr;\n"
                      "    strong_obj = new();\n"
                      "    wr = new(strong_obj);\n"
                      "    wr.clear();\n"
                      "    wait (wr.get() == null);\n"
                      "    result = 1;\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            1u);
}

TEST(ClassSim, WeakRefE2eGetNullInitQueriesNull) {
  EXPECT_EQ(RunAndGet("class obj;\n"
                      "  int x;\n"
                      "endclass\n"
                      "module t;\n"
                      "  int result;\n"
                      "  initial begin\n"
                      "    weak_reference #(obj) wr;\n"
                      "    wr = new(null);\n"
                      "    result = (wr.get() == null);\n"
                      "  end\n"
                      "endmodule\n",
                      "result"),
            1u);
}

TEST(ClassSim, WeakRefGetReturnsNullAfterGc) {
  SimFixture f;
  auto* type = MakeClassType(f, "obj", {"x"});
  auto [handle, obj] = MakeObj(f, type);

  auto wr_handle = f.ctx.AllocateWeakReference(handle, f.arena);
  auto* wr = f.ctx.FindWeakReferenceByHandle(wr_handle);
  ASSERT_NE(wr, nullptr);
  EXPECT_EQ(wr->Get(), handle);

  f.ctx.CollectGarbage();
  EXPECT_EQ(wr->Get(), kNullClassHandle);
}

TEST(ClassSim, WeakRefGetReturnsReferentWhenGcSparesReachable) {
  SimFixture f;
  auto* type = MakeClassType(f, "obj", {"x"});
  auto [handle, obj] = MakeObj(f, type);

  auto* strong = f.ctx.CreateVariable("strong", 64);
  f.ctx.SetVariableClassType("strong", "obj");
  strong->value = MakeLogic4VecVal(f.arena, 64, handle);

  auto wr_handle = f.ctx.AllocateWeakReference(handle, f.arena);
  auto* wr = f.ctx.FindWeakReferenceByHandle(wr_handle);
  ASSERT_NE(wr, nullptr);

  f.ctx.CollectGarbage();
  EXPECT_EQ(wr->Get(), handle);
  auto* retrieved = f.ctx.GetClassObject(wr->Get());
  ASSERT_NE(retrieved, nullptr);
  EXPECT_EQ(retrieved, obj);
}

TEST(ClassSim, GetThroughAWeakReferenceArrayElement) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C; int x = 7; endclass\n"
      "module m;\n"
      "  C o;\n"
      "  weak_reference #(C) t;\n"
      "  weak_reference #(C) wa[2];\n"
      "  weak_reference #(C) wq[$];\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    o = new;\n"
      "    t = new(o);\n"
      "    wa[0] = t;\n"
      "    wq.push_back(t);\n"
      "    r1 = (wa[0].get() == o);\n"
      "    r2 = (wq[0].get() == o);\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 1u}, {"r2", 1u}});
}

TEST(ClassSim, GetThroughAWeakReferenceCopiedFromAnArrayElement) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class C; int x = 7; endclass\n"
      "module m;\n"
      "  C o;\n"
      "  weak_reference #(C) t, u;\n"
      "  weak_reference #(C) wa[2];\n"
      "  int r1, r2;\n"
      "  initial begin\n"
      "    o = new;\n"
      "    t = new(o);\n"
      "    wa[0] = t;\n"
      "    u = wa[0];\n"
      "    r1 = (t.get() == o);\n"
      "    r2 = (u.get() == o);\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"r1", 1u}, {"r2", 1u}});
}

TEST(ClassSim, GetAndClearThroughANullWeakReferenceAreReported) {
  SimFixture f;
  const std::string kOut = RunCapture(
      "class C; endclass\n"
      "module t;\n"
      "  C c = new;\n"
      "  weak_reference #(C) wr;\n"
      "  initial begin\n"
      "    $display(\"%0d\", wr.get_id(c) == weak_reference#(C)::get_id(c));\n"
      "    if (wr.get() == c) $display(\"found\");\n"
      "    wr.clear();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_EQ(kOut, "1\n");
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags, "method 'get' called through a null handle",
                            7, "8.4"));
  EXPECT_TRUE(ReportedError(
      diags, "method 'clear' called through a null handle", 8, "8.4"));
  EXPECT_FALSE(ErrorOnLine(diags, 6));
}

TEST(ClassSim, GetReachesTheWeakReferenceWhereverItIsHeld) {
  for (const WeakReferencePlace& place : WeakReferencePlacesAndTypes()) {
    const std::string kSource = AtPlace(
        place,
        "    {w} = t;\n"
        "    $display(\"%0d %0d\", {w}.get() == o, {w}.get() == null);\n");
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1 0\n") << kSource;
    EXPECT_FALSE(f.diag.HasErrors()) << kSource;
  }
}

TEST(ClassSim, GetThroughANullWeakReferenceIsReportedWhereverItIsHeld) {
  for (const WeakReferencePlace& place : WeakReferencePlacesAndTypes()) {
    const std::string kUse = "o = " + place.path + ".get();";
    const std::string kSource = AtPlace(place, "    " + kUse + "\n");
    SimFixture f;
    RunCapture(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "method 'get' called through a null handle",
                              LineHolding(kSource, kUse), "8.4"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
  }
}

TEST(ClassSim, GetReachesAWeakReferenceAnExpressionGives) {
  const std::string kDecls =
      "function automatic weak_reference #(C) f(); return t; endfunction\n"
      "  class K; function weak_reference #(C) m(); return t; endfunction "
      "endclass\n"
      "  K k = new;\n  weak_reference #(C) u;\n"
      "  weak_reference #(weak_reference #(C)) tt;";
  for (const std::string kPath :
       {"f()", "k.m()", "(o != null ? t : u)", "tt.get()"}) {
    const std::string kSource = AtPlace(
        {.before = "", .inside = kDecls, .path = kPath},
        "    tt = new(t);\n"
        "    $display(\"%0d %0d\", {w}.get() == o, {w}.get() == null);\n");
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1 0\n") << kSource;
    EXPECT_FALSE(f.diag.HasErrors()) << kSource;
  }
}

TEST(ClassSim, GetThroughANullWeakReferenceAnExpressionGivesIsReported) {
  const std::string kDecls =
      "function automatic weak_reference #(C) f(); return null; endfunction\n"
      "  weak_reference #(C) q [$] = '{null};\n"
      "  weak_reference #(weak_reference #(C)) tt = new(null);\n"
      "  bit c;\n  weak_reference #(C) u;\n  typedef weak_reference #(C) r_t;";
  const std::string kUse = "o = {w}.get();";
  for (const std::string kPath : {"f()", "q.pop_front()", "tt.get()",
                                  "(c ? t : u)", "(c ? r_t'(null) : u)"}) {
    const std::string kSource = AtPlace(
        {.before = "", .inside = kDecls, .path = kPath}, "    " + kUse + "\n");
    SimFixture f;
    RunCapture(kSource, f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(), "method 'get' called through a null handle",
        LineHolding(kSource, WithPath(kUse, kPath)), "8.4"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
  }
}

TEST(ClassSim, GetReachesTheWeakReferenceOfAPropertyNamedInAMethod) {
  const std::string kDesign =
      "class C; endclass\n"
      "class J; weak_reference #(C) w; endclass\n"
      "class K extends J;\n"
      "  weak_reference #(C) h [2];\n"
      "  static weak_reference #(C) s;\n"
      "  function void run(C o, weak_reference #(C) t);\n"
      "    {w} = t;\n"
      "    $display(\"%0d %0d\", {w}.get() == o, {w}.get() == null);\n"
      "  endfunction\n"
      "  function void fail();\n"
      "    void'({w}.get());\n"
      "  endfunction\n"
      "endclass\n"
      "module top;\n"
      "  C o = new;\n"
      "  weak_reference #(C) t;\n"
      "  K k = new;\n"
      "  initial begin k.fail(); t = new(o); k.run(o, t); end\n"
      "endmodule\n";
  for (const std::string kPath : {"w", "this.w", "super.w", "h[1]", "s"}) {
    const std::string kSource = WithPath(kDesign, kPath);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1 0\n") << kSource;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "method 'get' called through a null handle",
                              LineHolding(kSource, "void'("), "8.4"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
  }
}

TEST(ClassSim, AnotherGetIsNotTakenForThatOfAWeakReference) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; endclass\n"
                       "class K; function int get(); return 5; endfunction\n"
                       "  static function int clear(); return 6; endfunction\n"
                       "endclass\n"
                       "module leaf;\n"
                       "  function int get(); return 7; endfunction\n"
                       "endmodule\n"
                       "module top;\n"
                       "  C o = new;\n"
                       "  weak_reference #(C) t = new(o);\n"
                       "  K k [2];\n"
                       "  mailbox #(int) m [2];\n"
                       "  int n;\n"
                       "  leaf i ();\n"
                       "  initial begin\n"
                       "    k[1] = new;\n"
                       "    m[1] = new;\n"
                       "    m[1].put(8);\n"
                       "    m[1].get(n);\n"
                       "    $display(\"%0d %0d %0d %0d\", k[1].get(), "
                       "K::clear(), i.get(), n);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "5 6 7 8\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
