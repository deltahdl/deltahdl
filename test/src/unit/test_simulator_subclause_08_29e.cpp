#include <gtest/gtest.h>

#include <cstdint>
#include <memory>
#include <string_view>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_class_object.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/process.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

std::weak_ptr<int> StorageOf(ClassObject& obj) {
  auto held = std::make_shared<int>(0);
  std::weak_ptr<int> storage = held;
  obj.AddWatcher([held] { return *held != 0; });
  return storage;
}

ClassObject& ObjectIn(SimFixture& f, std::string_view variable) {
  const uint64_t kHandle = f.ctx.FindVariable(variable)->value.ToUint64();
  return *f.ctx.GetClassObject(kHandle);
}

void Drop(SimFixture& f, std::string_view variable) {
  f.ctx.FindVariable(variable)->value =
      MakeLogic4VecVal(f.arena, 64, kNullClassHandle);
}

TEST(ClassStorageSim, ADroppedObjectAndADroppedCopyGiveTheirStorageBack) {
  SimFixture f;
  RunCapture(
      "class C; int x = 7; endclass\n"
      "module t;\n"
      "  C made, copied;\n"
      "  initial begin made = new; copied = new made; end\n"
      "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors());
  const std::weak_ptr<int> kMade = StorageOf(ObjectIn(f, "made"));
  const std::weak_ptr<int> kCopied = StorageOf(ObjectIn(f, "copied"));

  f.ctx.CollectGarbage();
  EXPECT_FALSE(kMade.expired());
  EXPECT_FALSE(kCopied.expired());

  Drop(f, "made");
  f.ctx.CollectGarbage();
  EXPECT_TRUE(kMade.expired());
  EXPECT_FALSE(kCopied.expired());

  Drop(f, "copied");
  f.ctx.CollectGarbage();
  EXPECT_TRUE(kCopied.expired());
}

TEST(ClassStorageSim, AnObjectSampledAtABlockEventKeepsItsStorage) {
  SimFixture f;
  RunCapture(
      "module t;\n"
      "  class C;\n"
      "    int x = 1;\n"
      "    covergroup cov @@(begin tk);\n"
      "      coverpoint x { bins one = {1}; }\n"
      "    endgroup\n"
      "    function new(); cov = new; endfunction\n"
      "  endclass\n"
      "  task tk; endtask\n"
      "  C sampled;\n"
      "  initial begin sampled = new; tk(); end\n"
      "endmodule\n",
      f);
  ASSERT_FALSE(f.diag.HasErrors());
  const std::weak_ptr<int> kSampled = StorageOf(ObjectIn(f, "sampled"));

  Drop(f, "sampled");
  f.ctx.CollectGarbage();
  EXPECT_FALSE(kSampled.expired());
}

TEST(ClassStorageSim, OnlyAProcessThatHasNotEndedKeepsTheObjectItRanIn) {
  SimFixture f;
  auto* type = MakeClassType(f, "C", {"x"});
  ClassObject* obj = MakeObj(f, type).second;
  const std::weak_ptr<int> kStorage = StorageOf(*obj);
  Process killed;
  killed.saved_this_stack = {obj};
  killed.sv_state = ProcessState::kKilled;
  Process waiting;
  waiting.saved_this_stack = {obj};
  waiting.sv_state = ProcessState::kWaiting;
  f.scheduler.NoteCarrier(&killed);
  f.scheduler.NoteCarrier(&waiting);

  f.ctx.CollectGarbage();
  EXPECT_FALSE(kStorage.expired());
  EXPECT_TRUE(killed.saved_this_stack.empty());

  waiting.sv_state = ProcessState::kFinished;
  f.ctx.CollectGarbage();
  EXPECT_TRUE(kStorage.expired());
  EXPECT_TRUE(waiting.saved_this_stack.empty());
}

}  // namespace
