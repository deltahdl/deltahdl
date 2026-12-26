#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"
#include "helpers_weak_reference_places.h"

using namespace delta;

namespace {

TEST(ClassSim, WeakRefE2eNewRecordsReferentProcedural) {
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

TEST(ClassSim, WeakRefE2eNewRecordsReferentDeclInit) {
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

TEST(ClassSim, WeakRefE2eNewNullReferentGetsNull) {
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

TEST(ClassSim, WeakRefE2eNewNullNoWarning) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class obj;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  initial begin\n"
      "    weak_reference #(obj) wr;\n"
      "    wr = new(null);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(ClassSim, WeakRefE2eNewNullReferentDeclInit) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class obj;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  int result;\n"
      "  initial begin\n"
      "    static weak_reference #(obj) wr = new(null);\n"
      "    result = (wr.get() == null);\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"result", 1u}});
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(WarningCount(f.diag), 0u);
}

TEST(ClassSim, WeakRefE2eInstancesUniqueButSameReferent) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "class obj;\n"
      "  int x;\n"
      "endclass\n"
      "module t;\n"
      "  int distinct;\n"
      "  int same_referent;\n"
      "  initial begin\n"
      "    obj strong_obj;\n"
      "    weak_reference #(obj) wref1, wref2;\n"
      "    strong_obj = new();\n"
      "    wref1 = new(strong_obj);\n"
      "    wref2 = new(strong_obj);\n"
      "    distinct = (wref1 != wref2);\n"
      "    same_referent = (wref1.get() == wref2.get());\n"
      "  end\n"
      "endmodule\n",
      f);
  LowerRunAndCheck(f, design, {{"distinct", 1u}, {"same_referent", 1u}});
}

TEST(ClassSim, WeakRefE2eModuleScopeDeclaratorListRunsEveryMethod) {
  SimFixture f;
  std::string out = RunCapture(
      "class obj; int v = 9; endclass\n"
      "class ex_obj extends obj; endclass\n"
      "module t;\n"
      "  obj strong_obj, got;\n"
      "  ex_obj ex;\n"
      "  weak_reference#(obj) wref1, wref2;\n"
      "  initial begin\n"
      "    ex = new;\n"
      "    strong_obj = ex;\n"
      "    wref1 = new(strong_obj); wref2 = new(strong_obj);\n"
      "    $display(\"neq %0d\", wref1 != wref2);\n"
      "    $display(\"same %0d\", wref1.get() == wref2.get());\n"
      "    got = wref1.get();\n"
      "    $display(\"v %0d\", got.v);\n"
      "    wref1.clear();\n"
      "    $display(\"cleared %0d\", wref1.get() == null);\n"
      "    $display(\"id0 %0d\", weak_reference#(obj)::get_id(null));\n"
      "    $display(\"idsame %0d\", weak_reference#(obj)::get_id(strong_obj) "
      "== weak_reference#(ex_obj)::get_id(ex));\n"
      "    $display(\"idnz %0d\", weak_reference#(obj)::get_id(strong_obj) "
      "!= 0);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(out, "neq 1\nsame 1\nv 9\ncleared 1\nid0 0\nidsame 1\nidnz 1\n");
}

TEST(ClassSim, ATypedConstructorCallMakesAWeakReference) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C; endclass\n"
                 "module t;\n"
                 "  C c = new;\n"
                 "  weak_reference #(C) wr;\n"
                 "  initial begin\n"
                 "    automatic weak_reference #(C) own = "
                 "weak_reference#(C)::new(c);\n"
                 "    wr = weak_reference#(C)::new(null);\n"
                 "    $write(\"%0d %0d \", own.get() == c, wr.get() == null);\n"
                 "    wr = weak_reference#(C)::new(c);\n"
                 "    $display(\"%0d %0d\", wr.get() == c, wr != own);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassSim, ALocalWeakReferenceTakesTheHandleItIsInitializedWith) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class C; endclass\n"
                 "module t;\n"
                 "  C c = new;\n"
                 "  weak_reference #(C) wr;\n"
                 "  initial begin\n"
                 "    wr = new(c);\n"
                 "    begin\n"
                 "      automatic weak_reference #(C) copy = wr;\n"
                 "      $write(\"%0d %0d \", copy == wr, copy.get() == c);\n"
                 "      copy.clear();\n"
                 "    end\n"
                 "    $display(\"%0d\", wr.get() == null);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "1 1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassSim, EachCallOfAnAutomaticTaskHoldsItsOwnWeakReference) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; endclass\n"
                       "module t;\n"
                       "  C a = new, b = new;\n"
                       "  task automatic hold(C o, int wait_for);\n"
                       "    weak_reference #(C) own = new(o);\n"
                       "    #wait_for $write(\"%0d\", own.get() == o);\n"
                       "    own.clear();\n"
                       "  endtask\n"
                       "  initial begin\n"
                       "    fork\n"
                       "      hold(a, 2);\n"
                       "      hold(b, 1);\n"
                       "    join\n"
                       "    $display;\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "11\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassSim, NewIsStoredInAWeakReferenceWhereverItIsHeld) {
  for (const WeakReferencePlace& place : WeakReferencePlacesAndTypes()) {
    const std::string kSource =
        AtPlace(place,
                "    {w} = new(o);\n"
                "    t = {w};\n"
                "    $display(\"%0d\", t != null && t.get() == o);\n");
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1\n") << kSource;
    EXPECT_FALSE(f.diag.HasErrors()) << kSource;
  }
}

TEST(ClassSim, NewInAFunctionIsStoredInAWeakReferenceWhereverItIsHeld) {
  for (WeakReferencePlace place : WeakReferencePlacesAndTypes()) {
    place.inside += WithPath(
        "\n  function void fill(); {w} = new(o); endfunction", place.path);
    const std::string kSource =
        AtPlace(place,
                "    fill();\n"
                "    t = {w};\n"
                "    $display(\"%0d\", t != null && t.get() == o);\n");
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1\n") << kSource;
    EXPECT_FALSE(f.diag.HasErrors()) << kSource;
  }
}

TEST(ClassSim, NewIsStoredInAWeakReferencePropertyNamedInAMethod) {
  const std::string kDesign =
      "class C; endclass\n"
      "class J; weak_reference #(C) w; endclass\n"
      "class K extends J;\n"
      "  weak_reference #(C) h [2];\n"
      "  static weak_reference #(C) s;\n"
      "  function weak_reference #(C) run(C o);\n"
      "    {w} = new(o);\n"
      "    return {w};\n"
      "  endfunction\n"
      "endclass\n"
      "module top;\n"
      "  C o = new;\n"
      "  weak_reference #(C) t;\n"
      "  K k = new;\n"
      "  initial begin\n"
      "    t = k.run(o);\n"
      "    $display(\"%0d\", t != null && t.get() == o);\n"
      "  end\n"
      "endmodule\n";
  for (const std::string kPath : {"w", "this.w", "super.w", "h[1]", "s"}) {
    const std::string kSource = WithPath(kDesign, kPath);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1\n") << kSource;
    EXPECT_FALSE(f.diag.HasErrors()) << kSource;
  }
}

TEST(ClassSim, NewInitializesAWeakReferenceProperty) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; endclass\n"
                       "class K;\n"
                       "  static C d = new;\n"
                       "  static weak_reference #(C) s = new(d);\n"
                       "  C c = new;\n"
                       "  weak_reference #(C) w = new(c);\n"
                       "endclass\n"
                       "module top;\n"
                       "  K k = new;\n"
                       "  weak_reference #(C) t, u;\n"
                       "  initial begin\n"
                       "    t = k.w;\n"
                       "    u = K::s;\n"
                       "    $display(\"%0d %0d\", t != null && t.get() == k.c, "
                       "u != null && u.get() == K::d);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "1 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassSim, NewOfAnArrayOfWeakReferencesIsNoConstructor) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C; endclass\n"
                       "module top;\n"
                       "  C o = new;\n"
                       "  weak_reference #(C) t;\n"
                       "  weak_reference #(C) d [2][];\n"
                       "  initial begin\n"
                       "    d[1] = new[3];\n"
                       "    d[1][2] = new(o);\n"
                       "    t = d[1][2];\n"
                       "    $display(\"%0d %0d\", d[1].size(), "
                       "t != null && t.get() == o);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "3 1\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(ClassSim, NewIsStoredInTheNameOfAFunctionThatReturnsAWeakReference) {
  const std::string kDesign =
      "class C; endclass\n"
      "typedef weak_reference #(C) r_t;\n"
      "class G; typedef weak_reference #(C) own_t; endclass\n"
      "class K #(type P = int) extends G;\n"
      "  function P typed(C c); typed = new(c); endfunction\n"
      "  function own_t owned(C c); owned = new(c); endfunction\n"
      "endclass\n"
      "module top;\n"
      "  C o = new;\n"
      "  K #(weak_reference #(C)) k = new;\n"
      "  function automatic weak_reference #(C) local_f(C c);\n"
      "    local_f = new(c);\n"
      "  endfunction\n"
      "  function r_t static_f(C c); static_f = new(c); endfunction\n"
      "  initial $display(\"%0d\", {w}(o).get() == o);\n"
      "endmodule\n";
  for (const std::string kName :
       {"local_f", "static_f", "k.typed", "k.owned"}) {
    const std::string kSource = WithPath(kDesign, kName);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f), "1\n") << kSource;
    EXPECT_FALSE(f.diag.HasErrors()) << kSource;
  }
}

}  // namespace
