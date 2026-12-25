#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"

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

}  // namespace
