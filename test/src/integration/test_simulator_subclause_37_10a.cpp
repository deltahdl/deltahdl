#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/rtlir.h"
#include "elaborator/separate_compilation_bind.h"
#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "helpers_bound_from_library.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class InstanceObjectsOfARun : public VpiDesignRun {};

TEST_F(InstanceObjectsOfARun, AnEscapedNameInALibraryCellIsOneObject) {
  ScratchDir tmp;
  SeparateCompilationBinder binder(f_.mgr, f_.arena, f_.diag);
  RtlirDesign* design = BoundFromALibrary(
      tmp, {"module t; logic \\a.b ; endmodule\n"}, "", binder);
  ASSERT_NE(design, nullptr);
  ASSERT_FALSE(f_.diag.HasErrors());
  LowerAndRun(design, f_);
  EXPECT_EQ(NamesOf(vpiVariables, By("t")), (std::vector<std::string>{"a.b"}));
}

}  // namespace
}  // namespace delta
