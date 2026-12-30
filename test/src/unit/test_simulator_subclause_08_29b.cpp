#include <gtest/gtest.h>

#include <cstdint>
#include <memory>
#include <unordered_map>
#include <unordered_set>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/assoc_index.h"
#include "simulator/class_gc_roots.h"
#include "simulator/class_handle.h"
#include "simulator/class_object.h"
#include "simulator/process.h"
#include "simulator/scheduler.h"
#include "simulator/scope.h"
#include "simulator/sim_context_name_tables.h"
#include "simulator/sim_context_types.h"
#include "simulator/sync_objects.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

constexpr uint64_t kOne = kClassHandleMark | 1U;
constexpr uint64_t kTwo = kClassHandleMark | 2U;
constexpr uint64_t kThree = kClassHandleMark | 3U;
constexpr uint64_t kMissing = kClassHandleMark | 9U;

class ClassGcMarking : public ::testing::Test {
 protected:
  Logic4Vec Holding(uint64_t handle, uint32_t width = 64) {
    Logic4Vec value = MakeLogic4Vec(arena_, width);
    value.words[0].aval = handle;
    return value;
  }

  Arena arena_;
  ClassObject& Keep(uint64_t handle) {
    auto& object = objects_[handle];
    object = std::make_unique<ClassObject>();
    return *object;
  }

  std::unordered_map<uint64_t, std::unique_ptr<ClassObject>> objects_;
  ClassObject& one_ = Keep(kOne);
  ClassObject& two_ = Keep(kTwo);
  ClassObject& three_ = Keep(kThree);
  std::unordered_set<uint64_t> live_;
  ClassGcMarker mark_{objects_, live_};
};

TEST_F(ClassGcMarking, NothingIsMarkedThroughAnEmptyStore) {
  mark_.Var(nullptr);
  mark_.Queue(nullptr);
  mark_.Assoc(nullptr);
  mark_.Mailbox(nullptr);
  mark_.Value(Logic4Vec{});
  mark_.Handle(kNullClassHandle);
  mark_.Handle(kMissing);
  mark_.Value(Holding(kMissing, 96));
  EXPECT_TRUE(live_.empty());
}

TEST_F(ClassGcMarking, AStructuresClassMembersAreMarkedWhereTheyStand) {
  Logic4Vec value = MakeLogic4Vec(arena_, 232);
  value.words[0].aval = 3U | kOne << 32U;
  value.words[1].aval = kOne >> 32U | kTwo << 40U;
  value.words[2].aval = kTwo >> 24U;
  value.words[3].aval = 9;
  mark_.Value(value);
  EXPECT_EQ(live_, (std::unordered_set<uint64_t>{kOne, kTwo}));
}

TEST_F(ClassGcMarking, ANumberWithoutTheMarkOfAHandleMarksNothing) {
  Keep(4);
  mark_.Value(Holding(4));
  mark_.Value(Holding(4, 96));
  EXPECT_TRUE(live_.empty());
}

TEST_F(ClassGcMarking, AMarkThatLeavesNoRoomForItsHandleMarksNothing) {
  constexpr uint64_t kMark = kClassHandleMark >> kClassHandleMarkAt;
  mark_.Value(Holding(kMark | kMark << 49U));
  EXPECT_TRUE(live_.empty());
}

TEST_F(ClassGcMarking, AVariablesValueAndPendingValueAreMarked) {
  Variable var;
  var.value = Holding(kOne);
  var.pending_nba = Holding(kTwo);
  var.has_pending_nba = true;
  mark_.Var(&var);
  EXPECT_EQ(live_, (std::unordered_set<uint64_t>{kOne, kTwo}));
}

TEST_F(ClassGcMarking, AQueuesElementsAndNestedQueuesAreMarked) {
  QueueObject inner;
  inner.elements.push_back(Holding(kTwo));
  QueueObject outer;
  outer.elements.push_back(Holding(kOne));
  outer.element_queues[0] = &inner;
  mark_.Queue(&outer);
  EXPECT_EQ(live_, (std::unordered_set<uint64_t>{kOne, kTwo}));
}

TEST_F(ClassGcMarking, AnAssocArraysKeysValuesDefaultAndNestedAreMarked) {
  QueueObject queue;
  queue.elements.push_back(Holding(kThree));
  AssocArrayObject nested;
  nested.str_data["k"] = Holding(kThree);
  AssocArrayObject assoc;
  assoc.int_data[AssocIndex(static_cast<int64_t>(kOne))] =
      Holding(kNullClassHandle);
  assoc.str_data["s"] = Holding(kTwo);
  assoc.default_value = Holding(kNullClassHandle);
  assoc.int_element_queues[AssocIndex(0)] = &queue;
  assoc.str_element_queues["q"] = &queue;
  assoc.int_element_assocs[AssocIndex(0)] = &nested;
  assoc.str_element_assocs["a"] = &nested;
  mark_.Assoc(&assoc);
  EXPECT_EQ(live_, (std::unordered_set<uint64_t>{kOne, kTwo, kThree}));
}

TEST_F(ClassGcMarking, AMailboxsMessagesAreMarked) {
  MailboxObject mailbox;
  Logic4Snapshot message;
  message.Capture(Holding(kThree));
  mailbox.messages.push_back(message);
  mark_.Mailbox(&mailbox);
  EXPECT_EQ(live_, (std::unordered_set<uint64_t>{kThree}));
}

TEST_F(ClassGcMarking, OnlyALiveProcesssStacksAreMarked) {
  Variable var;
  var.value = Holding(kOne);
  QueueObject queue;
  queue.elements.push_back(Holding(kTwo));
  AssocArrayObject assoc;
  assoc.str_data["s"] = Holding(kTwo);
  Scope scope;
  scope.vars["v"] = &var;
  scope.queues["q"] = &queue;
  scope.assoc_arrays["a"] = &assoc;
  three_.handle = kThree;

  Process ended;
  ended.saved_scope_stack.push_back(scope);
  ended.sv_state = ProcessState::kFinished;
  mark_.Stacks(ended);
  ended.sv_state = ProcessState::kKilled;
  mark_.Stacks(ended);
  EXPECT_TRUE(live_.empty());

  Process assigning;
  assigning.saved_scope_stack.push_back(scope);
  assigning.saved_this_stack = {&three_};
  assigning.outlives_frames = true;
  mark_.Stacks(assigning);
  EXPECT_EQ(live_, (std::unordered_set<uint64_t>{kThree}));

  Process waiting;
  waiting.saved_scope_stack.push_back(scope);
  waiting.saved_this_stack = {nullptr, &three_};
  mark_.Stacks(waiting);
  EXPECT_EQ(live_, (std::unordered_set<uint64_t>{kOne, kTwo, kThree}));
}

TEST_F(ClassGcMarking, AClasssStaticPropertiesAreMarked) {
  QueueObject queue;
  queue.elements.push_back(Holding(kTwo));
  AssocArrayObject assoc;
  assoc.str_data["s"] = Holding(kTwo);
  MailboxObject mailbox;
  Logic4Snapshot message;
  message.Capture(Holding(kThree));
  mailbox.messages.push_back(message);
  ClassTypeInfo type;
  type.static_properties["p"] = Holding(kOne);
  type.static_queue_properties["q"] = &queue;
  type.static_assoc_properties["a"] = &assoc;
  type.static_mailbox_properties["m"] = &mailbox;
  mark_.Statics(type);
  EXPECT_EQ(live_, (std::unordered_set<uint64_t>{kOne, kTwo, kThree}));
}

TEST_F(ClassGcMarking, AnObjectsReferencesArePropagated) {
  QueueObject queue;
  queue.elements.push_back(Holding(kTwo));
  AssocArrayObject assoc;
  MailboxObject mailbox;
  Variable cell;
  cell.value = Holding(kThree);
  one_.properties["self"] = Holding(kOne);
  one_.queue_properties["q"] = &queue;
  one_.assoc_properties["a"] = &assoc;
  one_.mailbox_properties["m"] = &mailbox;
  one_.ref_cells["r"].var = &cell;
  mark_.Handle(kOne);
  mark_.Propagate();
  EXPECT_EQ(live_, (std::unordered_set<uint64_t>{kOne, kTwo, kThree}));
}

TEST(ClassGcPins, AHandlePinnedTwiceStaysPinnedUntilBothAreReleased) {
  Arena arena;
  Scheduler scheduler{arena};
  scheduler.PinHandle(4);
  scheduler.PinHandle(4);
  scheduler.UnpinHandle(4);
  EXPECT_TRUE(scheduler.PinnedHandles().contains(4));
  scheduler.UnpinHandle(4);
  scheduler.UnpinHandle(5);
  EXPECT_TRUE(scheduler.PinnedHandles().empty());
}

TEST(ClassGcHeldMailboxes, HandleAndContainerMailboxesAreHeld) {
  DeclaredNameTables tables;
  MailboxObject by_handle;
  MailboxObject contained;
  Variable var;
  tables.BindMailboxHandle(&var, &by_handle);
  tables.RecordContainedMailbox(&contained);
  EXPECT_EQ(tables.HeldMailboxes().size(), 2u);
}

}  // namespace
