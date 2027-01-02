#include <gtest/gtest.h>

#include "helpers_design_judged.h"

namespace {

TEST(DefaultOfAnOmittedArgument, WritesWhatItsFunctionDoes) {
  ExpectOnlyError(R"(module t;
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
  ExpectOnlyError(R"(module t;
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
  ExpectDesignAccepted(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g()); return a; endfunction
  always_comb x = f(0);
  always_comb v = 0;
endmodule
)");
}

TEST(DefaultOfAnOmittedArgument, ServesAnEmptyPlace) {
  ExpectOnlyError(R"(module t;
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
  ExpectOnlyError(R"(module t;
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
  ExpectOnlyError(R"(module t;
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
  ExpectDesignAccepted(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  function logic f(logic a = g(), logic b); return a & b; endfunction
  always_comb x = f(.b(0), .a(0));
  always_comb v = 0;
endmodule
)");
}

TEST(DefaultOfAnOmittedArgument, ServesACallWithoutParentheses) {
  ExpectOnlyError(R"(module t;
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
  ExpectOnlyError(R"(module t;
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
                  7, "9.2.2.2");
}

TEST(DefaultOfAnOmittedArgument, IsNotLookedUpWhereTheCallIs) {
  ExpectDesignAccepted(R"(module t;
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
  ExpectOnlyError(R"(module low;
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
  ExpectDesignAccepted(R"(module low;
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
  ExpectOnlyError(R"(module t;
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
  ExpectDesignAccepted(R"(module t;
  logic v, w, x;
  function logic g(); v = 1; return 1; endfunction
  let l(a = g()) = a;
  always_comb x = l(0);
  always_comb v = 0;
endmodule
)");
}

TEST(DefaultOfAnOmittedArgument, ServesALetOfABlock) {
  ExpectOnlyError(R"(module t;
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
  ExpectDesignAccepted(R"(module t;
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

TEST(InstanceInAGenerateLoop, DrivesTheVariableOfItsIteration) {
  ExpectDesignAccepted(R"(module drv(output logic o);
  assign o = 1;
endmodule
module t;
  logic [1:0] v;
  for (genvar i = 0; i < 2; i++) begin : g
    logic w;
    drv d(.o(w));
    always_comb v[i] = w;
  end
endmodule
)");
}

}  // namespace
