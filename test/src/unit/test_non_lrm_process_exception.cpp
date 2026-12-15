#include <gtest/gtest.h>

#include <stdexcept>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/lowerer.h"

using namespace delta;

namespace {

struct DesignCallingAThrowingImport {
  SimFixture f;

  explicit DesignCallingAThrowingImport(const std::string& items) {
    auto* design = ElaborateSrc(
        "module t;\n"
        "  import \"DPI-C\" function int c_fail();\n"
        "  int x;\n" +
            items + "endmodule\n",
        f);
    Lowerer lowerer(f.ctx, f.arena, f.diag);
    lowerer.Lower(design);
    for (DpiRtFunction& import : f.ctx.GetDpiRuntime()->Imports()) {
      import.arg_impl = [](std::vector<DpiArgValue>&) -> DpiArgValue {
        throw std::runtime_error("the import failed");
      };
    }
  }

  ~DesignCallingAThrowingImport() { EXPECT_FALSE(f.has_errors); }
};

TEST(ProcessException, LeavesTheRunFromAnInitialProcedure) {
  DesignCallingAThrowingImport run("  initial x = c_fail();\n");
  EXPECT_THROW(run.f.scheduler.Run(), std::runtime_error);
}

TEST(ProcessException, LeavesTheRunFromAContinuousAssignment) {
  DesignCallingAThrowingImport run(
      "  wire [31:0] w;\n"
      "  assign w = c_fail();\n");
  EXPECT_THROW(run.f.scheduler.Run(), std::runtime_error);
}

TEST(ProcessException, LeavesTheRunFromARandsequenceInAFunction) {
  DesignCallingAThrowingImport run(
      "  function void generate_one();\n"
      "    randsequence(main)\n"
      "      main : { x = c_fail(); };\n"
      "    endsequence\n"
      "  endfunction\n"
      "  initial generate_one();\n");
  EXPECT_THROW(run.f.scheduler.Run(), std::runtime_error);
}

TEST(ProcessException, LeavesTheRunFromANamedBlockWokenByAnEvent) {
  DesignCallingAThrowingImport run(
      "  event go;\n"
      "  initial begin : waiting\n"
      "    @go;\n"
      "    x = c_fail();\n"
      "  end\n"
      "  initial #1 -> go;\n");
  EXPECT_THROW(run.f.scheduler.Run(), std::runtime_error);
}

}  // namespace
