#include <gtest/gtest.h>

#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiHandleMultiSim : public ::testing::Test {
 protected:
  void SetUp() override { SetGlobalVpiContext(&vpi_ctx_); }
  void TearDown() override { SetGlobalVpiContext(nullptr); }

  VpiContext vpi_ctx_;
};

TEST_F(VpiHandleMultiSim, HandleMultiBothNullReturnsNull) {
  vpiHandle h = vpi_handle_multi(vpiPort, nullptr, nullptr);
  EXPECT_EQ(h, nullptr);
}

}  // namespace
}  // namespace delta
