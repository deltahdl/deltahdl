#include <gtest/gtest.h>

#include <memory>
#include <type_traits>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "simulator/net.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiReleaseHandleSim : public ::testing::Test {
 protected:
  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  GuardedDiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

TEST(VpiReleaseHandleSignature, TakesAHandleAndReturnsAPliInt32) {
  static_assert(
      std::is_same_v<decltype(vpi_release_handle), PLI_INT32(vpiHandle)>);
  EXPECT_EQ(vpi_release_handle(nullptr), 0);
}

TEST_F(VpiReleaseHandleSim, ReleasesAValidHandleAndReportsSuccess) {
  VpiObject obj;
  obj.type = vpiModule;
  ASSERT_FALSE(obj.released);

  EXPECT_EQ(vpi_release_handle(VpiHandleOf(&obj)), 1);
  EXPECT_TRUE(obj.released);
}

TEST_F(VpiReleaseHandleSim, FailsWhenTheHandleIsAlreadyInvalid) {
  VpiObject obj;
  obj.type = vpiModule;

  EXPECT_EQ(vpi_release_handle(VpiHandleOf(&obj)), 1);
  ASSERT_TRUE(obj.released);
  EXPECT_EQ(vpi_release_handle(VpiHandleOf(&obj)), 0);
}

TEST_F(VpiReleaseHandleSim, FailsOnANullHandle) {
  EXPECT_EQ(vpi_release_handle(nullptr), 0);
}

TEST_F(VpiReleaseHandleSim, FreesAnIteratorReleasedBeforeExhaustion) {
  VpiObject first_child;
  first_child.type = vpiModule;
  VpiObject second_child;
  second_child.type = vpiModule;

  VpiObject scope;
  scope.type = vpiModule;
  scope.children = {&first_child, &second_child};

  vpiHandle iter = vpi_iterate(vpiModule, VpiHandleOf(&scope));
  ASSERT_NE(iter, nullptr);

  ASSERT_EQ(VpiObjectOf(vpi_scan(iter)), &first_child);

  EXPECT_EQ(vpi_release_handle(iter), 1);
}

TEST_F(VpiReleaseHandleSim,
       ReleasingAnIteratorLeavesTheObjectsItWalkedInPlace) {
  VpiObject first_child;
  first_child.type = vpiModule;
  VpiObject second_child;
  second_child.type = vpiModule;

  VpiObject scope;
  scope.type = vpiModule;
  scope.children = {&first_child, &second_child};

  vpiHandle iter = vpi_iterate(vpiModule, VpiHandleOf(&scope));
  ASSERT_NE(iter, nullptr);
  ASSERT_EQ(VpiObjectOf(vpi_scan(iter)), &first_child);
  ASSERT_EQ(vpi_release_handle(iter), 1);

  EXPECT_FALSE(first_child.released);
  EXPECT_FALSE(second_child.released);
  EXPECT_FALSE(scope.released);
  EXPECT_EQ(vpi_get(vpiType, VpiHandleOf(&first_child)), vpiModule);

  vpiHandle again = vpi_iterate(vpiModule, VpiHandleOf(&scope));
  ASSERT_NE(again, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_scan(again)), &first_child);
  EXPECT_EQ(VpiObjectOf(vpi_scan(again)), &second_child);
  EXPECT_EQ(vpi_scan(again), nullptr);
}

TEST_F(VpiReleaseHandleSim, AnExhaustedIteratorIsFreedWithoutARelease) {
  VpiObject first_child;
  first_child.type = vpiModule;
  VpiObject second_child;
  second_child.type = vpiModule;

  VpiObject scope;
  scope.type = vpiModule;
  scope.children = {&first_child, &second_child};

  vpiHandle iter = vpi_iterate(vpiModule, VpiHandleOf(&scope));
  ASSERT_NE(iter, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_scan(iter)), &first_child);
  EXPECT_EQ(VpiObjectOf(vpi_scan(iter)), &second_child);
  EXPECT_EQ(vpi_scan(iter), nullptr);

  vpiHandle again = vpi_iterate(vpiModule, VpiHandleOf(&scope));
  ASSERT_NE(again, nullptr);
  EXPECT_EQ(VpiObjectOf(vpi_scan(again)), &first_child);
  EXPECT_EQ(vpi_release_handle(again), 1);
}

std::weak_ptr<bool> HeldBy(vpiHandle iterator) {
  auto held = std::make_shared<bool>(true);
  VpiObjectOf(iterator)->put_superseded = held;
  return held;
}

TEST_F(VpiReleaseHandleSim, AnIteratorLeftOpenIsFreedWithItsContext) {
  VpiObject first_child;
  first_child.type = vpiModule;
  VpiObject second_child;
  second_child.type = vpiModule;

  VpiObject scope;
  scope.type = vpiModule;
  scope.children = {&first_child, &second_child};

  std::weak_ptr<bool> unread;
  std::weak_ptr<bool> read_once;
  {
    VpiContext context;
    VpiContextInstallation installed(context);
    unread = HeldBy(vpi_iterate(vpiModule, VpiHandleOf(&scope)));
    vpiHandle left = vpi_iterate(vpiModule, VpiHandleOf(&scope));
    read_once = HeldBy(left);
    EXPECT_EQ(VpiObjectOf(vpi_scan(left)), &first_child);
    EXPECT_FALSE(unread.expired());
    EXPECT_FALSE(read_once.expired());
  }
  EXPECT_TRUE(unread.expired());
  EXPECT_TRUE(read_once.expired());
}

TEST_F(VpiReleaseHandleSim, AnIteratorIsFreedByItsReleaseOrByItsLastScan) {
  VpiObject only_child;
  only_child.type = vpiModule;

  VpiObject scope;
  scope.type = vpiModule;
  scope.children = {&only_child};

  vpiHandle released = vpi_iterate(vpiModule, VpiHandleOf(&scope));
  const std::weak_ptr<bool> kOfReleased = HeldBy(released);
  EXPECT_FALSE(kOfReleased.expired());
  EXPECT_EQ(vpi_release_handle(released), 1);
  EXPECT_TRUE(kOfReleased.expired());

  vpiHandle ended = vpi_iterate(vpiModule, VpiHandleOf(&scope));
  const std::weak_ptr<bool> kOfEnded = HeldBy(ended);
  EXPECT_EQ(VpiObjectOf(vpi_scan(ended)), &only_child);
  EXPECT_FALSE(kOfEnded.expired());
  EXPECT_EQ(vpi_scan(ended), nullptr);
  EXPECT_TRUE(kOfEnded.expired());
}

TEST_F(VpiReleaseHandleSim, AHandleThatIsNeverReleasedStaysValid) {
  VpiObject obj;
  obj.type = vpiModule;

  EXPECT_TRUE(vpi_ctx_.HandleValid(&obj));
  EXPECT_EQ(vpi_get(vpiType, VpiHandleOf(&obj)), vpiModule);

  EXPECT_EQ(vpi_release_handle(VpiHandleOf(&obj)), 1);
}

}  // namespace
}  // namespace delta
