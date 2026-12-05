#include <gtest/gtest.h>

#include <string>

#include "fixture_vpi_run.h"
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
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext vpi_ctx_;
};

TEST_F(VpiHandleReleaseSim, ReleasingHandleMarksItReleased) {
  auto* mod = vpi_ctx_.CreateModule("top", "top");

  EXPECT_FALSE(mod->released);
  vpi_ctx_.ReleaseHandle(mod);
  EXPECT_TRUE(mod->released);
}

TEST_F(VpiHandleReleaseSim, ReleasingOneHandedOutHandleLeavesTheOtherLive) {
  vpi_ctx_.CreateModule("top", "top");
  PLI_BYTE8 name[] = "top";
  vpiHandle first = vpi_handle_by_name(name, nullptr);
  vpiHandle second = vpi_handle_by_name(name, nullptr);
  ASSERT_NE(first, nullptr);

  EXPECT_EQ(vpi_release_handle(first), 1);
  EXPECT_FALSE(VpiObjectOf(second)->released);
  EXPECT_EQ(vpi_release_handle(second), 1);
  EXPECT_TRUE(VpiObjectOf(second)->released);

  vpiHandle again = vpi_handle_by_name(name, nullptr);
  EXPECT_FALSE(VpiObjectOf(again)->released);
  EXPECT_EQ(vpi_release_handle(again), 1);
}

TEST_F(VpiHandleReleaseSim, ReleasingNullIsHarmlessAndReleaseIsIdempotent) {
  vpi_ctx_.ReleaseHandle(nullptr);

  auto* mod = vpi_ctx_.CreateModule("top", "top");
  vpi_ctx_.ReleaseHandle(mod);
  vpi_ctx_.ReleaseHandle(mod);
  EXPECT_TRUE(mod->released);
}

TEST_F(VpiHandleReleaseSim, FreeingFrameObjectReleasesSubelementsAndCallbacks) {
  auto* frame_obj = vpi_ctx_.CreateModule("f", "f");
  auto* subelement = vpi_ctx_.CreateModule("f.s", "f.s");
  frame_obj->children.push_back(subelement);

  s_cb_data cb_data{};
  cb_data.reason = cbValueChange;
  cb_data.obj = VpiHandleOf(subelement);
  auto* cb = vpi_ctx_.RegisterCb(&cb_data);

  vpi_ctx_.ReleaseFrameOrThreadObject(frame_obj);

  EXPECT_TRUE(frame_obj->released);
  EXPECT_TRUE(subelement->released);
  EXPECT_TRUE(cb->released);
}

TEST_F(VpiHandleReleaseSim, EndingAThreadLeavesTheThreadsItSpawnedLive) {
  auto* parent = vpi_ctx_.CreateModule("p", "p");
  auto* child = vpi_ctx_.CreateModule("c", "c");
  parent->type = vpiThread;
  child->type = vpiThread;
  parent->children.push_back(child);

  vpi_ctx_.ReleaseFrameOrThreadObject(parent);

  EXPECT_TRUE(parent->released);
  EXPECT_FALSE(child->released);
}

TEST_F(VpiHandleReleaseSim, ReclaimingClassObjectReleasesAutomaticNotStatic) {
  auto* class_obj = vpi_ctx_.CreateModule("obj", "obj");

  auto* automatic_member = vpi_ctx_.CreateModule("obj.a", "obj.a");
  automatic_member->automatic = true;
  auto* automatic_subelement = vpi_ctx_.CreateModule("obj.a.s", "obj.a.s");
  automatic_member->children.push_back(automatic_subelement);

  auto* static_member = vpi_ctx_.CreateModule("obj.st", "obj.st");
  static_member->automatic = false;

  auto* method = vpi_ctx_.CreateModule("C::f", "C::f");
  method->type = vpiFunction;
  method->automatic = true;

  class_obj->children.push_back(automatic_member);
  class_obj->children.push_back(static_member);
  class_obj->children.push_back(method);

  s_cb_data cb_data{};
  cb_data.reason = cbStmt;
  cb_data.obj = VpiHandleOf(automatic_member);
  auto* cb = vpi_ctx_.RegisterCb(&cb_data);

  vpi_ctx_.ReleaseClassObject(class_obj);

  EXPECT_TRUE(class_obj->released);
  EXPECT_TRUE(automatic_member->released);
  EXPECT_TRUE(automatic_subelement->released);
  EXPECT_TRUE(cb->released);
  EXPECT_FALSE(static_member->released);
  EXPECT_FALSE(method->released);
}

TEST_F(VpiHandleReleaseSim, ReclaimingClassObjectKeepsAClassVarsClassDefn) {
  auto* class_obj = vpi_ctx_.CreateModule("obj", "obj");
  auto* class_var = vpi_ctx_.CreateModule("obj.b", "obj.b");
  class_var->type = vpiClassVar;
  class_var->automatic = true;
  auto* typespec = vpi_ctx_.CreateModule("B", "B");
  typespec->type = vpiClassTypespec;
  auto* defn = vpi_ctx_.CreateModule("B", "B");
  defn->type = vpiClassDefn;
  typespec->children.push_back(defn);
  class_var->children.push_back(typespec);
  class_obj->children.push_back(class_var);

  vpi_ctx_.ReleaseClassObject(class_obj);

  EXPECT_TRUE(class_var->released);
  EXPECT_TRUE(typespec->released);
  EXPECT_FALSE(defn->released);
}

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
  }
  return 0;
}

class HandleReleaseInARun : public VpiDesignRun {
 protected:
  void SetUp() override {
    VpiDesignRun::SetUp();
    g_grabbed = {};
    Register("$grab_frame", &GrabFrameCalltf);
    Register("$grab_object", &GrabObjectCalltf);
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

  static bool Released(vpiHandle handle) {
    const VpiObject* object = VpiObjectOf(handle);
    return object != nullptr && object->released;
  }
};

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
