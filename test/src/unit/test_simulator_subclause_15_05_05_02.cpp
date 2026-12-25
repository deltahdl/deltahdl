#include <gtest/gtest.h>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(IpcSync, NullEventInitialization) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  event ev = null;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* var = f.ctx.FindVariable("ev");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->is_null_event);
}

TEST(IpcSync, TriggerNullEventHasNoEffect) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev = null;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    -> ev;\n"
      "    result = 42;\n"
      "  end\n"
      "  initial #1 $finish;\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 42u);
}

TEST(IpcSync, NonblockingTriggerNullEventHasNoEffect) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev = null;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    ->> ev;\n"
      "    result = 64;\n"
      "  end\n"
      "  initial #1 $finish;\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 64u);
}

TEST(IpcSync, ImperativeNullAssignmentBreaksAssociation) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  initial begin\n"
      "    ev = null;\n"
      "    $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "ev");
  ASSERT_NE(var, nullptr);
  EXPECT_TRUE(var->is_null_event);
}

TEST(IpcSync, TriggerAfterImperativeNullHasNoEffect) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    ev = null;\n"
      "    -> ev;\n"
      "    result = 99;\n"
      "  end\n"
      "  initial #1 $finish;\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 99u);
}

TEST(IpcSync, NonblockingTriggerAfterImperativeNullHasNoEffect) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event ev;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    result = 0;\n"
      "    ev = null;\n"
      "    ->> ev;\n"
      "    result = 55;\n"
      "  end\n"
      "  initial #1 $finish;\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 55u);
}

TEST(IpcSync, NullAssignmentDoesNotAffectOtherAliases) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event a, b;\n"
      "  logic [31:0] result;\n"
      "  initial begin\n"
      "    a = b;\n"
      "    a = null;\n"
      "    fork\n"
      "      begin @b; result = 77; end\n"
      "      begin #1 -> b; end\n"
      "    join\n"
      "    #1 $finish;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 77u);
}

TEST(IpcSync, AnInvalidIndexOfAQueueOfEventsTriggersNothing) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event e, q[$], d[];\n"
      "  logic [1:0] ix;\n"
      "  int at;\n"
      "  initial begin\n"
      "    q.push_back(e);\n"
      "    #1 -> q[1]; #1 -> q[ix]; #1 -> d[0]; #1 -> q[0];\n"
      "  end\n"
      "  initial begin @e; at = $time; end\n"
      "endmodule\n",
      f, "at");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 4u);
}

TEST(IpcSync, ANullElementOfAQueueOfEventsIsTriggeredWithoutEffect) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event e, q[$];\n"
      "  int at;\n"
      "  initial begin\n"
      "    q.push_back(null); q.push_back(e);\n"
      "    #1 -> q[0]; #1 -> q[1];\n"
      "  end\n"
      "  initial begin @e; at = $time; end\n"
      "endmodule\n",
      f, "at");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

TEST(IpcSync, AnAbsentEntryOfAnAssociativeArrayIsTriggeredWithoutEffect) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  event e, m[string];\n"
      "  int at;\n"
      "  initial begin\n"
      "    m[\"k\"] = e;\n"
      "    fork begin @(m[\"k\"]); at = $time; end join_none\n"
      "    #1 -> m[\"none\"]; #1 -> m[\"k\"];\n"
      "  end\n"
      "endmodule\n",
      f, "at");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 2u);
}

}  // namespace
