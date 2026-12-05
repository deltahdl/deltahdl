#include <gtest/gtest.h>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "simulator/net.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiHandleMultiSim : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiHandle SharedObject(int type, VpiHandle ref1, VpiHandle ref2) {
    VpiHandle obj = vpi_ctx_.CreateModule("shared", "shared");
    obj->type = type;
    ref1->children.push_back(obj);
    ref2->children.push_back(obj);
    return obj;
  }

  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  DiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
};

TEST_F(VpiHandleMultiSim, HandleMultiBothNullReturnsNull) {
  vpiHandle h = vpi_handle_multi(vpiPort, nullptr, nullptr);
  EXPECT_EQ(h, nullptr);
}

TEST_F(VpiHandleMultiSim, SizeMismatchIgnoredForNonInterModPathType) {
  auto* mod1 = vpi_ctx_.CreateModule("u1", "u1");
  mod1->size = 8;
  auto* mod2 = vpi_ctx_.CreateModule("u2", "u2");
  mod2->size = 4;
  VpiHandle shared = SharedObject(vpiPort, mod1, mod2);

  EXPECT_EQ(VpiObjectOf(vpi_handle_multi(vpiPort, VpiHandleOf(mod1),
                                         VpiHandleOf(mod2))),
            shared);
  EXPECT_EQ(vpi_ctx_.LastError().level, 0);
}

}  // namespace
}  // namespace delta
