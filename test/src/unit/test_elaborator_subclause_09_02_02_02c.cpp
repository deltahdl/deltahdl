#include <gtest/gtest.h>

#include "helpers_design_judged.h"

namespace {

TEST(FunctionCalledByAlwaysComb,
     OneDeclaredFurtherDownInTheOuterBlockWritesForIt) {
  ExpectOnlyError(R"(module t;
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
  ExpectOnlyError(R"(module t(input logic c);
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
  ExpectOnlyError(R"(module t(input logic c);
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
  ExpectOnlyError(R"(module t;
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
  ExpectDesignAccepted(R"(module t;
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
  ExpectDesignAccepted(R"(module t;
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
  ExpectDesignAccepted(R"(module low(output logic o);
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
  ExpectOnlyError(R"(module t;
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
                  7, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, OneOfItsBlockIsNotCalledByTheModulesFunction) {
  ExpectDesignAccepted(R"(module t;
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
  ExpectOnlyError(R"(package p;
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
                  "variable 'p.v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  10, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, TheModulesStandsBehindOneItsBlockImports) {
  ExpectDesignAccepted(R"(package p;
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
  ExpectOnlyError(R"(package p;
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
                  "variable 'p.v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  10, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb,
     AWildcardImportAfterTheCallLeavesItTheModules) {
  ExpectOnlyError(R"(package p;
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
                  9, "9.2.2.2");
}

TEST(FunctionCalledByAlwaysComb, AWildcardImportAfterTheCallLeavesItTheUnits) {
  ExpectOnlyError(R"(package p;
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
  ExpectDesignAccepted(R"(module t;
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
  ExpectOnlyError(R"(module low;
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
  ExpectOnlyError(R"(module low;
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
  ExpectOnlyError(R"(module t;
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
  ExpectDesignAccepted(R"(function logic f(); return 0; endfunction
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
  ExpectOnlyError(R"(function logic f(); return 0; endfunction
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
  ExpectDesignAccepted(R"(module low;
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
  ExpectDesignAccepted(R"(module low;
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
  ExpectOnlyError(R"(module t;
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
  ExpectOnlyError(R"(module low;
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
  ExpectOnlyError(R"(module t;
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
  ExpectDesignAccepted(R"(module t;
  logic v [2];
  function void f(); v[0] = 1; endfunction
  always_comb f;
  always_comb v[1] = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, OneOfTheModuleWritesWhatItsFunctionDoes) {
  ExpectOnlyError(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l() = f();
  always_comb x = l();
  always_comb v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  6, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, OneOfItsBlockWritesWhatItsFunctionDoes) {
  ExpectOnlyError(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  always_comb begin
    let l() = f();
    x = l();
  end
  always_comb v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  8, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, OneWithoutParenthesesWritesWhatItsFunctionDoes) {
  ExpectOnlyError(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  always_comb x = l;
  always_comb v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  6, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, OneOfItsBlockStandsBeforeTheModulesFunction) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  always_comb begin
    let f() = 1'b0;
    x = f();
  end
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, AVariableOfItsBlockStandsBeforeOneOfTheModule) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  always_comb begin
    logic l;
    l = 0;
    x = l;
  end
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, ALoopsVariableStandsBeforeOneOfTheModule) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  always_comb begin
    x = 0;
    for (int l = 0; l < 2; l++) x = l[0];
  end
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, AForeachVariableStandsBeforeOneOfTheModule) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  logic a [2];
  always_comb begin
    x = 0;
    foreach (a[l]) x = a[l];
  end
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, AFormalOfAFunctionStandsBeforeOneOfTheModule) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  function logic g(logic l); return l; endfunction
  always_comb x = g(0);
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, AFormalOfAnotherStandsBeforeOneOfTheModule) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  let k(l) = l;
  always_comb x = k(1'b0);
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, APatternsVariableStandsBeforeOneOfTheModule) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  union tagged { void none; logic l; } u;
  always_comb begin
    x = 0;
    if (u matches tagged l .l &&& l) x = l;
  end
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb,
     APatternsVariableInAConditionStandsBeforeOneOfTheModule) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  union tagged { void none; logic l; } u;
  always_comb x = u matches tagged l .l ? l : 0;
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, AnIteratorStandsBeforeOneOfTheModule) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  logic a [2];
  always_comb x = a.or(l) with (l);
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, AMembersNameInAPatternIsNoUse) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  struct { logic l; } s;
  always_comb s = '{l: 1'b0};
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, ATagIsNoUse) {
  ExpectDesignAccepted(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  union tagged { void none; logic l; } u;
  always_comb u = tagged l 1'b0;
  always_comb v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, OneOfItsBlockWritesWhatAnEarlierOneDoes) {
  ExpectOnlyError(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  always_comb begin
    let k = f();
    let l = k;
    x = l;
  end
  always_comb v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  9, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, TheNameInItsBodyIsThatOfItsPlace) {
  ExpectOnlyError(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let k = f();
  let l = k;
  always_comb begin
    logic k;
    k = 0;
    x = l;
  end
  always_comb v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  11, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, TheNameInTheBodyOfItsBlocksOneIsThatOfItsPlace) {
  ExpectOnlyError(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  always_comb begin
    let k = f();
    let l = k;
    begin
      logic k;
      k = 0;
      x = l;
    end
  end
  always_comb v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  13, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, OneOfAPackageWritesWhatItsFunctionDoes) {
  ExpectOnlyError(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
endpackage
module t;
  import p::*;
  logic x;
  always_comb x = l;
  always_comb p::v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  10, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, OneNamedByItsPackageWritesWhatItsFunctionDoes) {
  ExpectOnlyError(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
endpackage
module t;
  import p::*;
  logic x;
  always_comb x = p::l;
  always_comb p::v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  10, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, OneOfAPackageServesAheadOfALocalName) {
  ExpectOnlyError(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
endpackage
module t;
  import p::*;
  logic x;
  if (1) begin : g
    always_comb x = l;
    logic l;
  end
  always_comb p::v = 0;
endmodule
)",
                  "variable 'p.v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  10, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, AVariableStandsBeforeOneOfAPackage) {
  ExpectDesignAccepted(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
endpackage
module t;
  import p::*;
  logic l, x;
  always_comb x = l;
  always_comb p::v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, APortStandsBeforeOneOfAPackage) {
  ExpectDesignAccepted(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
endpackage
module t(input logic l);
  import p::*;
  logic x;
  always_comb x = l;
  always_comb p::v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, AParameterStandsBeforeOneOfAPackage) {
  ExpectDesignAccepted(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
endpackage
module t #(parameter logic l = 0);
  import p::*;
  logic x;
  always_comb x = l;
  always_comb p::v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, AnEnumerationConstantStandsBeforeOneOfAPackage) {
  ExpectDesignAccepted(R"(package p;
  logic v;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
endpackage
module t;
  import p::*;
  enum logic { l, h } x;
  always_comb x = l;
  always_comb p::v = 0;
endmodule
)");
}

TEST(LetUsedByAlwaysComb, OneOfTheModuleServesAheadOfALocalName) {
  ExpectOnlyError(R"(module t;
  logic v, x;
  function logic f(); v = 1; return 1; endfunction
  let l = f();
  if (1) begin : g
    always_comb x = l;
    logic l;
  end
  always_comb v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  6, "9.2.2.2");
}

TEST(LetUsedByAlwaysComb, OneOfTheUnitWritesWhatItsFunctionDoes) {
  ExpectOnlyError(R"(logic v;
function logic f(); v = 1; return 1; endfunction
let l = f();
module t;
  logic x, y;
  always_comb begin x = l; y = $unit::l; end
  always_comb v = 0;
endmodule
)",
                  "variable 'v' driven by multiple "
                  "always_comb/always_latch/always_ff processes",
                  7, "9.2.2.2");
}

}  // namespace
