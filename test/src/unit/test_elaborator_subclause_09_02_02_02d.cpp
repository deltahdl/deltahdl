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

TEST(DefaultOfAnOmittedArgument, WritesWhatItsFunctionDoes) {
  ExpectReported(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g()); return a; endfunction
  always_comb x = f();
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 6, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument, WritesOnceForTwoCalls) {
  ExpectReported(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g()); return a; endfunction
  always_comb x = f() & f();
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 6, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument, WritesNothingWhenTheArgumentIsGiven) {
  ExpectAccepted(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g()); return a; endfunction
  always_comb x = f(0);
  always_comb v = 0;
endmodule
)");
}

TEST(DefaultOfAnOmittedArgument, ServesAnEmptyPlace) {
  ExpectReported(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g(), logic b); return a & b; endfunction
  always_comb x = f(, 0);
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 6, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument, ServesAnEmptyName) {
  ExpectReported(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g(), logic b); return a & b; endfunction
  always_comb x = f(.a(), .b(0));
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 6, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument, ServesANameLeftOut) {
  ExpectReported(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g(), logic b); return a & b; endfunction
  always_comb x = f(.b(0));
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 6, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument, WritesNothingWhenTheArgumentIsGivenByName) {
  ExpectAccepted(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g(), logic b); return a & b; endfunction
  always_comb x = f(.b(0), .a(0));
  always_comb v = 0;
endmodule
)");
}

TEST(DefaultOfAnOmittedArgument, ServesACallWithoutParentheses) {
  ExpectReported(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function void f(logic a = g()); w = a; endfunction
  always_comb f;
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 6, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument, IsLookedUpWhereTheFunctionIsDeclared) {
  ExpectReported(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g()); return a; endfunction
  if (1) begin : b
    function logic g(); w = 1; return 1; endfunction
    always_comb x = f();
  end
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 9, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument, IsNotLookedUpWhereTheCallIs) {
  ExpectAccepted(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g()); return a; endfunction
  if (1) begin : b
    function logic g(); w = 1; return 1; endfunction
    always_comb x = f();
  end
  always_comb w = 0;
endmodule
)");
}

TEST(DefaultOfAnOmittedArgument, ServesACallThroughAnInstance) {
  ExpectReported(R"(module low;
  logic v;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g()); return a; endfunction
endmodule
module t;
  logic x;
  low u();
  always_comb x = u.f();
  always_comb u.v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 10, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument,
     WritesNothingWhenACallThroughAnInstanceGivesIt) {
  ExpectAccepted(R"(module low;
  logic v;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g()); return a; endfunction
endmodule
module t;
  logic x;
  low u();
  always_comb x = u.f(0);
  always_comb u.v = 0;
endmodule
)");
}

TEST(DefaultOfAnOmittedArgument, ServesALet) {
  ExpectReported(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  let l(a = g()) = a;
  always_comb x = l();
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 6, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument, WritesNothingWhenALetIsGivenTheArgument) {
  ExpectAccepted(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  let l(a = g()) = a;
  always_comb x = l(0);
  always_comb v = 0;
endmodule
)");
}

TEST(DefaultOfAnOmittedArgument, ServesALetOfABlock) {
  ExpectReported(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  always_comb begin
    let l(a = f()) = a;
    x = l();
  end
  always_comb v = 0;
endmodule
)",
                 "variable 'v' driven by multiple "
                 "always_comb/always_latch/always_ff processes",
                 8, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument,
     WritesNothingWhenALetOfABlockIsGivenTheArgument) {
  ExpectAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  always_comb begin
    let l(a = f()) = a;
    x = l(0);
  end
  always_comb v = 0;
endmodule
)");
}

}  // namespace
