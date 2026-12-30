#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "common/types.h"
#include "fixture_vpi_run.h"
#include "simulator/class_object.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiHandleReleaseSim : public ::testing::Test {
 protected:
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

TEST_F(VpiHandleReleaseSim, RemovingACallbackReleasesItsHandle) {
  s_cb_data data = {};
  data.reason = cbEndOfSimulation;
  data.cb_rtn = nullptr;
  vpiHandle cb = vpi_register_cb(&data);
  ASSERT_NE(cb, nullptr);
  EXPECT_FALSE(VpiObjectOf(cb)->released);

  EXPECT_EQ(vpi_remove_cb(cb), 1);
  EXPECT_TRUE(VpiObjectOf(cb)->released);

  EXPECT_EQ(vpi_remove_cb(cb), 0);
}

TEST_F(VpiHandleReleaseSim, RemovingOneCallbackLeavesAnotherHandleLive) {
  s_cb_data first = {};
  first.reason = cbEndOfSimulation;
  vpiHandle removed = vpi_register_cb(&first);
  ASSERT_NE(removed, nullptr);

  s_cb_data second = {};
  second.reason = cbEndOfSimulation;
  vpiHandle kept = vpi_register_cb(&second);
  ASSERT_NE(kept, nullptr);

  EXPECT_EQ(vpi_remove_cb(removed), 1);

  EXPECT_TRUE(VpiObjectOf(removed)->released);
  EXPECT_FALSE(VpiObjectOf(kept)->released);
}

struct GrabbedHandles {
  vpiHandle frame = nullptr;
  vpiHandle thread = nullptr;
  vpiHandle automatic = nullptr;
  vpiHandle static_local = nullptr;
  vpiHandle object = nullptr;
  vpiHandle member = nullptr;
  vpiHandle static_member = nullptr;
  vpiHandle callback = nullptr;
  vpiHandle method = nullptr;
  vpiHandle class_var = nullptr;
  vpiHandle class_typespec = nullptr;
  vpiHandle class_defn = nullptr;
  vpiHandle spawned = nullptr;
  bool thread_released_while_spawned_ran = false;
  bool spawned_released_while_it_ran = true;
};
GrabbedHandles g_grabbed;

PLI_INT32 NoteCallback(s_cb_data*) { return 0; }

vpiHandle PlaceCallback(int reason, vpiHandle on) {
  s_cb_data data{};
  data.reason = reason;
  data.cb_rtn = &NoteCallback;
  data.obj = on;
  return vpi_register_cb(&data);
}

PLI_INT32 GrabFrameCalltf(PLI_BYTE8*) {
  g_grabbed.frame = vpi_handle(vpiFrame, nullptr);
  if (g_grabbed.frame == nullptr) return 0;
  g_grabbed.thread = vpi_handle(vpiThread, g_grabbed.frame);
  vpiHandle it = vpi_iterate(vpiAutomatics, g_grabbed.frame);
  g_grabbed.automatic = it == nullptr ? nullptr : vpi_scan(it);
  if (g_grabbed.automatic != nullptr) vpi_release_handle(it);
  g_grabbed.static_local = vpi_handle_by_name(VpiText("t.tk.s"), nullptr);
  g_grabbed.callback = PlaceCallback(cbEndOfFrame, g_grabbed.frame);
  return 0;
}

PLI_INT32 GrabObjectCalltf(PLI_BYTE8*) {
  g_grabbed.object =
      vpi_handle(vpiClassObj, vpi_handle_by_name(VpiText("t.c"), nullptr));
  vpiHandle it = vpi_iterate(vpiVariables, g_grabbed.object);
  while (vpiHandle var = it == nullptr ? nullptr : vpi_scan(it)) {
    const std::string kName = vpi_get_str(vpiName, var);
    if (kName == "x") g_grabbed.member = var;
    if (kName == "s") g_grabbed.static_member = var;
    if (kName == "b") g_grabbed.class_var = var;
  }
  return 0;
}

PLI_INT32 GrabObjectPartsCalltf(PLI_BYTE8* data) {
  GrabObjectCalltf(data);
  vpiHandle it = vpi_iterate(vpiMethods, g_grabbed.object);
  while (vpiHandle method = it == nullptr ? nullptr : vpi_scan(it)) {
    if (std::string(vpi_get_str(vpiName, method)) == "f") {
      g_grabbed.method = method;
    }
  }
  g_grabbed.class_typespec = vpi_handle(vpiTypespec, g_grabbed.class_var);
  g_grabbed.class_defn = vpi_handle(vpiClassDefn, g_grabbed.class_typespec);
  return 0;
}

PLI_INT32 GrabSpawnedCalltf(PLI_BYTE8*) {
  vpiHandle it = vpi_iterate(vpiThread, nullptr);
  while (vpiHandle thread = it == nullptr ? nullptr : vpi_scan(it)) {
    if (vpi_handle(vpiParent, thread) != nullptr) g_grabbed.spawned = thread;
  }
  g_grabbed.thread = vpi_handle(vpiParent, g_grabbed.spawned);
  return 0;
}

bool ObjectReleased(vpiHandle handle) {
  const VpiObject* object = VpiObjectOf(handle);
  return object != nullptr && object->released;
}

PLI_INT32 CheckSpawnedCalltf(PLI_BYTE8*) {
  g_grabbed.thread_released_while_spawned_ran =
      ObjectReleased(g_grabbed.thread);
  g_grabbed.spawned_released_while_it_ran = ObjectReleased(g_grabbed.spawned);
  return 0;
}

class HandleReleaseInARun : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    g_grabbed = {};
    Register("$grab_frame", &GrabFrameCalltf);
    Register("$grab_object", &GrabObjectCalltf);
    Register("$grab_object_parts", &GrabObjectPartsCalltf);
    Register("$grab_spawned", &GrabSpawnedCalltf);
    Register("$check_spawned", &CheckSpawnedCalltf);
  }

  static void Register(const char* name, PLI_INT32 (*calltf)(PLI_BYTE8*)) {
    s_vpi_systf_data data{};
    data.type = vpiSysTask;
    data.tfname = VpiText(name);
    data.calltf = calltf;
    ASSERT_NE(vpi_register_systf(&data), nullptr);
  }

  void RunTaskWithLocals() {
    Run("module t;\n"
        "  task automatic tk();\n"
        "    int x;\n"
        "    static int s;\n"
        "    $grab_frame;\n"
        "  endtask\n"
        "  initial tk();\n"
        "endmodule\n");
  }

  static bool Released(vpiHandle handle) { return ObjectReleased(handle); }

  void RunObjectWithParts() {
    Run("module t;\n"
        "  class B; endclass\n"
        "  class C;\n"
        "    int x;\n"
        "    static int s;\n"
        "    B b;\n"
        "    function void f(); endfunction\n"
        "  endclass\n"
        "  C c;\n"
        "  initial begin\n"
        "    c = new;\n"
        "    c.b = new;\n"
        "    $grab_object_parts;\n"
        "    c = null;\n"
        "  end\n"
        "endmodule\n");
    f_.ctx.CollectGarbage();
  }
};

TEST_F(HandleReleaseInARun, ReleasingOneHandedOutHandleLeavesTheOtherLive) {
  Run("module t; initial $noop; endmodule\n");
  PLI_BYTE8 name[] = "t";
  vpiHandle first = vpi_handle_by_name(name, nullptr);
  vpiHandle second = vpi_handle_by_name(name, nullptr);
  ASSERT_NE(first, nullptr);
  ASSERT_NE(second, nullptr);

  EXPECT_EQ(vpi_release_handle(first), 1);
  EXPECT_FALSE(Released(second));
  EXPECT_EQ(vpi_release_handle(second), 1);
  EXPECT_TRUE(Released(second));

  vpiHandle again = vpi_handle_by_name(name, nullptr);
  ASSERT_NE(again, nullptr);
  EXPECT_FALSE(Released(again));
  EXPECT_EQ(vpi_release_handle(again), 1);
}

TEST_F(HandleReleaseInARun, AReturningTaskReleasesItsFrameAndItsCallbacks) {
  RunTaskWithLocals();

  ASSERT_NE(g_grabbed.frame, nullptr);
  ASSERT_NE(g_grabbed.callback, nullptr);
  EXPECT_TRUE(Released(g_grabbed.frame));
  EXPECT_TRUE(Released(g_grabbed.callback));
  EXPECT_FALSE(vpi_.HandleValid(VpiObjectOf(g_grabbed.frame)));
}

TEST_F(HandleReleaseInARun, DISABLED_AReturningTaskReleasesItsAutomatics) {
  RunTaskWithLocals();

  ASSERT_NE(g_grabbed.automatic, nullptr);
  EXPECT_TRUE(Released(g_grabbed.automatic));
}

TEST_F(HandleReleaseInARun, AReturningTaskKeepsItsStaticLocal) {
  RunTaskWithLocals();

  ASSERT_NE(g_grabbed.static_local, nullptr);
  EXPECT_FALSE(Released(g_grabbed.static_local));
}

TEST_F(HandleReleaseInARun, AnEndingThreadReleasesItsHandle) {
  Run("module t;\n"
      "  task automatic tk();\n"
      "    $grab_frame;\n"
      "  endtask\n"
      "  initial tk();\n"
      "endmodule\n");

  ASSERT_NE(g_grabbed.thread, nullptr);
  EXPECT_TRUE(Released(g_grabbed.thread));
  EXPECT_FALSE(vpi_.HandleValid(VpiObjectOf(g_grabbed.thread)));
}

TEST_F(HandleReleaseInARun, AnEndingThreadLeavesTheThreadItSpawnedLive) {
  Run("module t;\n"
      "  initial begin\n"
      "    fork #5; join_none\n"
      "    $grab_spawned;\n"
      "  end\n"
      "  initial #1 $check_spawned;\n"
      "endmodule\n");

  ASSERT_NE(g_grabbed.spawned, nullptr);
  ASSERT_NE(g_grabbed.thread, nullptr);
  EXPECT_TRUE(g_grabbed.thread_released_while_spawned_ran);
  EXPECT_FALSE(g_grabbed.spawned_released_while_it_ran);
}

TEST_F(HandleReleaseInARun, ReclaimingAnObjectReleasesItsAutomaticMembers) {
  Run("module t;\n"
      "  class C;\n"
      "    int x;\n"
      "    static int s;\n"
      "  endclass\n"
      "  C c;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    $grab_object;\n"
      "    c = null;\n"
      "  end\n"
      "endmodule\n");
  f_.ctx.CollectGarbage();

  ASSERT_NE(g_grabbed.object, nullptr);
  ASSERT_NE(g_grabbed.member, nullptr);
  ASSERT_NE(g_grabbed.static_member, nullptr);
  EXPECT_TRUE(Released(g_grabbed.object));
  EXPECT_TRUE(Released(g_grabbed.member));
  EXPECT_FALSE(Released(g_grabbed.static_member));
  EXPECT_FALSE(vpi_.HandleValid(VpiObjectOf(g_grabbed.object)));
  EXPECT_TRUE(vpi_.HandleValid(VpiObjectOf(g_grabbed.static_member)));
}

TEST_F(HandleReleaseInARun, AStaticMembersHandleReadsAndWritesAfterItsObject) {
  Run("module t;\n"
      "  class C;\n"
      "    int x;\n"
      "    local static rand int s = 5;\n"
      "  endclass\n"
      "  C c;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    $grab_object;\n"
      "    c = null;\n"
      "  end\n"
      "endmodule\n");
  f_.ctx.CollectGarbage();
  ASSERT_NE(g_grabbed.static_member, nullptr);
  ASSERT_TRUE(Released(g_grabbed.object));
  const ClassTypeInfo* type = f_.ctx.FindClassType("C");
  ASSERT_NE(type, nullptr);
  Logic4Vec& stored = type->static_properties["s"];
  EXPECT_EQ(IntegerOf(g_grabbed.static_member), 5);

  stored = MakeLogic4VecVal(f_.arena, 32, 12);
  EXPECT_EQ(IntegerOf(g_grabbed.static_member), 12);

  bool notified = false;
  type->AddStaticWatcher([&notified] { return notified = true; });
  s_vpi_value value = {};
  value.format = vpiIntVal;
  value.value.integer = 9;
  vpi_put_value(g_grabbed.static_member, &value, nullptr, vpiNoDelay);
  EXPECT_EQ(stored.ToUint64(), 9u);
  EXPECT_TRUE(notified);

  EXPECT_EQ(vpi_get(vpiVisibility, g_grabbed.static_member), vpiLocalVis);
  EXPECT_EQ(vpi_get(vpiIsRandomized, g_grabbed.static_member), 1);
  type->static_rand_active["s"] = false;
  EXPECT_EQ(vpi_get(vpiIsRandomized, g_grabbed.static_member), 0);
}

TEST_F(HandleReleaseInARun, ReclaimingAnObjectLeavesNoHandleReachingIt) {
  Run("module t;\n"
      "  class C; int x; constraint k { x > 0; } endclass\n"
      "  C c;\n"
      "  initial c = new;\n"
      "endmodule\n");
  vpiHandle var = vpi_handle_by_name(VpiText("t.c"), nullptr);
  vpiHandle object = vpi_handle(vpiClassObj, var);
  ASSERT_NE(object, nullptr);
  ASSERT_EQ(vpi_handle(vpiClassObj, var), object);
  const uint64_t kHandle = f_.ctx.FindVariable("c")->value.ToUint64();

  vpi_.NoteObjectReclaimed(*f_.ctx.GetClassObject(kHandle));
  for (const VpiObject* member : VpiObjectOf(object)->children) {
    EXPECT_EQ(member->property_of, nullptr);
    EXPECT_EQ(member->constraint_of, nullptr);
  }
  EXPECT_NE(vpi_handle(vpiClassObj, var), object);
}

TEST_F(HandleReleaseInARun, ReclaimingAnObjectKeepsItsMethods) {
  RunObjectWithParts();

  ASSERT_NE(g_grabbed.object, nullptr);
  ASSERT_NE(g_grabbed.method, nullptr);
  EXPECT_TRUE(Released(g_grabbed.object));
  EXPECT_FALSE(Released(g_grabbed.method));
}

TEST_F(HandleReleaseInARun, ReclaimingAnObjectKeepsTheClassItsMemberNames) {
  RunObjectWithParts();

  ASSERT_NE(g_grabbed.class_var, nullptr);
  ASSERT_NE(g_grabbed.class_typespec, nullptr);
  ASSERT_NE(g_grabbed.class_defn, nullptr);
  EXPECT_TRUE(Released(g_grabbed.class_var));
  EXPECT_TRUE(Released(g_grabbed.class_typespec));
  EXPECT_FALSE(Released(g_grabbed.class_defn));
}

TEST_F(HandleReleaseInARun, DISABLED_AScanThatRunsOutReleasesItsIterator) {
  Run("module sub(input p); endmodule\n"
      "module t; wire w; sub u(w); endmodule\n");
  vpiHandle it = vpi_iterate(vpiPort, By("t.u"));
  ASSERT_NE(it, nullptr);
  ASSERT_NE(vpi_scan(it), nullptr);
  ASSERT_EQ(vpi_scan(it), nullptr);

  EXPECT_TRUE(Released(it));
  EXPECT_FALSE(vpi_.HandleValid(VpiObjectOf(it)));
}

}  // namespace
}  // namespace delta
