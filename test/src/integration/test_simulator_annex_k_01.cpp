#include <gtest/gtest.h>

#include "helpers_c_compiler.h"

using namespace delta;

namespace {

TEST(VpiUserHeaderProvided, ASecondInclusionAddsNothing) {
  CompilerResult run = CompileAsCxx(R"(#include <stdint.h>
#include "simulator/vpi_user.h"
#include "simulator/vpi_user.h"
vpiHandle first;
)");
  EXPECT_TRUE(run.succeeded) << run.output;
}

TEST(VpiUserHeaderProvided, ACApplicationCompilesAgainstTheFile) {
  CompilerResult run = CompileAsC(R"(#include <stdint.h>
#include "simulator/vpi_user.h"
static PLI_INT32 on_call(PLI_BYTE8* data) { return data != 0; }
void register_tasks(void);
void register_tasks(void) {
  s_vpi_systf_data task = {0};
  task.type = vpiSysTask;
  task.calltf = on_call;
  vpi_register_systf(&task);
}
void (*vlog_startup_routines[])(void) = {register_tasks, 0};
)");
  EXPECT_TRUE(run.succeeded) << run.output;
}

}  // namespace
