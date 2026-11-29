#include <gtest/gtest.h>

#include "common/types.h"
#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(ChandleDataType, ChandleNullDefault) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  chandle h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    if (h == null) result = 1;\n"
      "    else result = 0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ChandleDataType, ChandleBooleanTestNull) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  chandle h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    if (h) result = 1;\n"
      "    else result = 0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(ChandleDataType, ChandleBooleanTestNonNull) {
  LowerFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  chandle h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    if (h) result = 1;\n"
      "    else result = 0;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);

  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);

  auto* handle = f.ctx.FindVariable("h");
  ASSERT_NE(handle, nullptr);
  handle->value = MakeLogic4VecVal(f.arena, 64, 0x1234u);

  f.scheduler.Run();

  auto* var = f.ctx.FindVariable("result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ChandleDataType, ChandleCaseEqualityNullSim) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  chandle h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    if (h === null) result = 1;\n"
      "    else result = 0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ChandleDataType, ChandleInequalityNullSim) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  chandle h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    if (h != null) result = 1;\n"
      "    else result = 0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(ChandleDataType, ChandleCaseInequalityNullSim) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  chandle h;\n"
      "  int result;\n"
      "  initial begin\n"
      "    if (h !== null) result = 1;\n"
      "    else result = 0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(ChandleDataType, ChandleChandleAssignSim) {
  LowerFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  chandle a, b;\n"
      "  int result;\n"
      "  initial begin\n"
      "    b = a;\n"
      "    if (b == null) result = 1;\n"
      "    else result = 0;\n"
      "  end\n"
      "endmodule\n",
      f, "result");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 1u);
}

TEST(ChandleDataType, AChandleIsNullUntilAssignedInEveryPlace) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package k;\n  chandle h;\nendpackage\n"
                 "chandle uh;\n"
                 "class C;\n  chandle h;\n  static chandle sh;\nendclass\n"
                 "interface ifc;\n  chandle h;\nendinterface\n"
                 "module t;\n  chandle h;\n  chandle a[2];\n"
                 "  struct { chandle h; } s;\n  C c = new;\n  ifc i();\n"
                 "  if (1) begin : g\n    chandle h;\n  end\n"
                 "  function automatic int f();\n    chandle l;\n"
                 "    return l == null;\n  endfunction\n"
                 "  initial $display(\"%0d %0d %0d %0d %0d %0d %0d %0d "
                 "%0d %0d %0d\", h == null, k::h == null, uh == null, "
                 "c.h == null, C::sh == null, i.h == null, "
                 "a[1] == null, s.h == null, g.h == null, f(), "
                 "h === null);\n"
                 "endmodule\n",
                 f),
      "1 1 1 1 1 1 1 1 1 1 1\n");
}

}  // namespace
