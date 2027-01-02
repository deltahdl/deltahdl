#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

void ExpectAccepted(const std::string& src) {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

void ExpectReported(const std::string& src, const char* report, uint32_t line,
                    const char* subclause) {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), report, line, subclause));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(FunctionCalledByAlwaysComb,
     OneDeclaredFurtherDownInTheOuterBlockWritesForIt) {
  ExpectReported(R"(module t;
  if (1) begin : g
    logic v;
    if (1) begin : k
      always_comb f();
    end
    function void f(); v = 1; endfunction
    always_comb v = 0;
  end
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 8, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysLatch,
     OneDeclaredFurtherDownInTheOuterBlockWritesForIt) {
  ExpectReported(R"(module t(input logic c);
  if (1) begin : g
    logic v;
    if (1) begin : k
      always_latch if (c) f();
    end
    function void f(); v = 1; endfunction
    initial v = 0;
  end
endmodule
)",
                 "variable 'v' driven by always_latch and another process", 5,
                 "9.2.2.2");
}

TEST(FunctionCalledByAlwaysFF,
     OneDeclaredFurtherDownInTheOuterBlockWritesForIt) {
  ExpectReported(R"(module t(input logic c);
  if (1) begin : g
    logic v;
    if (1) begin : k
      always_ff @(posedge c) f();
    end
    function void f(); v = 1; endfunction
    initial v = 0;
  end
endmodule
)",
                 "variable 'v' driven by always_ff and another process", 5,
                 "9.2.2.4");
}

TEST(FunctionCalledByAlwaysComb, OneOfTheOutermostOfThreeBlocksWritesForIt) {
  ExpectReported(R"(module t;
  if (1) begin : g
    if (1) begin : h
      if (1) begin : k
        always_comb f();
      end
    end
    logic v;
    function void f(); v = 1; endfunction
    always_comb v = 0;
  end
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 10, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, TheOuterBlocksStandsBeforeTheModules) {
  ExpectAccepted(R"(module t;
  logic w;
  function void f(); w = 1; endfunction
  if (1) begin : g
    logic v;
    if (1) begin : k
      always_comb f();
    end
    function void f(); v = 1; endfunction
  end
  always_comb w = 0;
endmodule
)");
}

TEST(FunctionCalledByAlwaysComb, OneOfTheOuterBlockWritesAnotherElement) {
  ExpectAccepted(R"(module t;
  if (1) begin : g
    logic v [2];
    if (1) begin : k
      always_comb f();
    end
    function void f(); v[0] = 1; endfunction
    always_comb v[1] = 0;
  end
endmodule
)");
}

TEST(OutputPortOfAnInstance, OneOfEachSiblingBlockDrivesItsOwnVariable) {
  ExpectAccepted(R"(module low(output logic o);
  assign o = 1;
endmodule
module t;
  if (1) begin : g
    logic v;
    low u(v);
  end
  if (1) begin : h
    logic v;
    low u(v);
  end
endmodule
)");
}

TEST(FunctionCalledByAlwaysComb, OneCalledByTheModulesFunctionIsTheModules) {
  ExpectReported(R"(module t;
  logic v, w;
  function void s(); v = 1; endfunction
  function void f(); s(); endfunction
  if (1) begin : g
    function void s(); w = 1; endfunction
    always_comb f();
  end
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 9, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, OneOfItsBlockIsNotCalledByTheModulesFunction) {
  ExpectAccepted(R"(module t;
  logic v, w;
  function void s(); v = 1; endfunction
  function void f(); s(); endfunction
  if (1) begin : g
    function void s(); w = 1; endfunction
    always_comb f();
  end
  always_comb w = 0;
endmodule
)");
}

TEST(FunctionCalledByAlwaysComb, OneItsBlockImportsWritesForIt) {
  ExpectReported(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
endpackage
module t;
  logic w, x;
  function logic f(); w = 1; return 0; endfunction
  if (1) begin : g
    import p::f;
    always_comb x = f();
  end
  always_comb p::v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 12, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, TheModulesStandsBehindOneItsBlockImports) {
  ExpectAccepted(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
endpackage
module t;
  logic w, x;
  function logic f(); w = 1; return 0; endfunction
  if (1) begin : g
    import p::f;
    always_comb x = f();
  end
  always_comb w = 0;
endmodule
)");
}

TEST(FunctionCalledByAlwaysComb, OneOfAWildcardImportOfItsBlockWritesForIt) {
  ExpectReported(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
endpackage
module t;
  logic w, x;
  function logic f(); w = 1; return 0; endfunction
  if (1) begin : g
    import p::*;
    always_comb x = f();
  end
  always_comb p::v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 12, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb,
     AWildcardImportAfterTheCallLeavesItTheModules) {
  ExpectReported(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
endpackage
module t;
  logic w, x;
  function logic f(); w = 1; return 0; endfunction
  if (1) begin : g
    always_comb x = f();
    import p::*;
  end
  always_comb w = 0;
endmodule
)",
                 "variable 'w' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 12, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, AWildcardImportAfterTheCallLeavesItTheUnits) {
  ExpectReported(R"(package p;
  function logic f(); return 1; endfunction
endpackage
logic w;
function logic f(); w = 1; return 0; endfunction
module t;
  logic x;
  always_comb x = f();
  import p::*;
  always_comb w = 0;
endmodule
)",
                 "variable 'w' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 10, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, AForeignOneOfItsBlockWritesNothing) {
  ExpectAccepted(R"(module t;
  logic w, x;
  function logic f(); w = 1; return 0; endfunction
  if (1) begin : g
    import "DPI-C" function logic f();
    always_comb x = f();
  end
  always_comb w = 0;
endmodule
)");
}

TEST(FunctionCalledByAlwaysComb, OneOfTheModuleAboveWritesForIt) {
  ExpectReported(R"(module low;
  logic x;
  always_comb x = f();
endmodule
module t;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  low u();
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 9, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, OneTwoModulesAboveWritesForIt) {
  ExpectReported(R"(module low;
  logic x;
  always_comb x = f();
endmodule
module mid;
  low u();
endmodule
module t;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  mid u();
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 12, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, OneOfTheModuleAroundWritesForIt) {
  ExpectReported(R"(module t;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  module low;
    logic x;
    always_comb x = f();
  endmodule
  low u();
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 9, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, TheUnitsStandsBeforeThatOfTheModuleAbove) {
  ExpectAccepted(R"(function logic f(); return 0; endfunction
module low;
  logic x;
  always_comb x = f();
endmodule
module t;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  low u();
  always_comb v = 0;
endmodule
)");
}

TEST(FunctionCalledByAlwaysComb, ThatOfTheModuleAroundStandsBeforeTheUnits) {
  ExpectReported(R"(function logic f(); return 0; endfunction
module t;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  module low;
    logic x;
    always_comb x = f();
  endmodule
  low u();
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 10, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, AForeignOneStandsBeforeThatOfTheModuleAbove) {
  ExpectAccepted(R"(module low;
  import "DPI-C" pure function real sin(real x);
  real y;
  always_comb y = sin(0.0);
endmodule
module t;
  logic v;
  function real sin(real x); v = 1; return x; endfunction
  low u();
  always_comb v = 0;
endmodule
)");
}

TEST(FunctionCalledByAlwaysComb, ALetStandsBeforeThatOfTheModuleAbove) {
  ExpectAccepted(R"(module low;
  let f() = 1'b1;
  logic x;
  always_comb x = f();
endmodule
module t;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  low u();
  always_comb v = 0;
endmodule
)");
}

TEST(FunctionCalledByAlwaysComb, OneCalledWithoutParenthesesWritesForIt) {
  ExpectReported(R"(module t;
  logic v;
  function void f(); v = 1; endfunction
  always_comb f;
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 5, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb,
     OneOfAnInstanceCalledWithoutParenthesesWritesForIt) {
  ExpectReported(R"(module low;
  logic v;
  function void f(); v = 1; endfunction
endmodule
module t;
  low u();
  always_comb u.f;
  always_comb u.v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 8, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb,
     OneCalledWithoutParenthesesByAnotherWritesForIt) {
  ExpectReported(R"(module t;
  logic v;
  function void s(); v = 1; endfunction
  function void f(); s; endfunction
  always_comb f();
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 6, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb,
     OneCalledWithoutParenthesesWritesAnotherElement) {
  ExpectAccepted(R"(module t;
  logic v [2];
  function void f(); v[0] = 1; endfunction
  always_comb f;
  always_comb v[1] = 0;
endmodule
)");
}

}  // namespace
