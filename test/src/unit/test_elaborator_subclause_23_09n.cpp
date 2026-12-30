#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"

using namespace delta;

namespace {

void ExpectNonConstantBoundOnlyAt(const std::string& src,
                                  const std::vector<uint32_t>& lines) {
  ElabFixture f;
  ElaborateSrc(src, f, "top");
  const DiagnosticView kDiags = f.diag.Diagnostics();
  std::vector<uint32_t> reported;
  for (const size_t kIndex : kDiags.Matching([](const Diagnostic& diag) {
         return diag.severity == DiagSeverity::kError;
       })) {
    const Diagnostic& diag = kDiags[kIndex];
    EXPECT_NE(diag.message.find("is not an elaboration-time constant"),
              std::string::npos)
        << diag.message;
    EXPECT_EQ(diag.subclause, "16.8") << diag.message;
    reported.push_back(diag.loc.line);
  }
  std::ranges::sort(reported);
  EXPECT_EQ(reported, lines);
}

TEST(HiddenSequenceName, AModulesDeclarationHidesAUnitsSequence) {
  ExpectNonConstantBoundOnlyAt(
      "bit clk;\n"
      "int z;\n"
      "sequence w(n = z); @(posedge clk) 1 ##[1:n] 1; endsequence module "
      "plain; initial @(w) $display(\"w\"); endmodule\n"
      "sequence h(n); @(posedge clk) 1 ##[1:n] 1; endsequence\n"
      "module by_variable;\n"
      "  bit w, x;\n"
      "  always @(posedge clk) x = w;\n"
      "  initial @(w) $display(\"w\");\n"
      "endmodule\n"
      "module by_net;\n"
      "  wire w;\n"
      "  bit x;\n"
      "  always @(posedge clk) x = w;\n"
      "endmodule\n"
      "module by_parameter;\n"
      "  parameter bit w = 1;\n"
      "  bit x;\n"
      "  always @(posedge clk) x = w;\n"
      "endmodule\n"
      "module by_header_parameter #(parameter bit w = 1);\n"
      "  bit x;\n"
      "  always @(posedge clk) x = w;\n"
      "endmodule\n"
      "module by_port(input var bit w);\n"
      "  bit x;\n"
      "  always @(posedge clk) x = w;\n"
      "endmodule\n"
      "module by_enum_constant;\n"
      "  enum {v, w} e;\n"
      "  int x;\n"
      "  always @(posedge clk) x = w;\n"
      "endmodule\n"
      "module by_function;\n"
      "  int y;\n"
      "  function bit h(int q); return q > 0; endfunction\n"
      "  initial @(h(y)) $display(\"h\");\n"
      "endmodule\n"
      "module by_nothing;\n"
      "  int y;\n"
      "  initial @(h(y)) $display(\"h\");\n"
      "endmodule\n"
      "module top;\n"
      "  plain m0();\n"
      "  by_variable m1();\n"
      "  by_net m2();\n"
      "  by_parameter m3();\n"
      "  by_header_parameter m4();\n"
      "  by_port m5(.w(1'b1));\n"
      "  by_enum_constant m6();\n"
      "  by_function m7();\n"
      "  by_nothing m8();\n"
      "endmodule\n",
      {3, 40});
}

TEST(HiddenSequenceName, AModulesDeclarationHidesAnImportedSequence) {
  ExpectNonConstantBoundOnlyAt(
      "package pk;\n"
      "  bit clk;\n"
      "  int z;\n"
      "  sequence h(n); @(posedge clk) 1 ##[1:n] 1; endsequence\n"
      "  sequence w(n = z); @(posedge clk) 1 ##[1:n] 1; endsequence endpackage "
      "module plain; import pk::*; initial @(w) $display(\"w\"); endmodule\n"
      "module by_variable;\n"
      "  import pk::*;\n"
      "  bit w, x;\n"
      "  always @(posedge clk) x = w;\n"
      "  initial @(w) $display(\"w\");\n"
      "endmodule\n"
      "module by_net;\n"
      "  import pk::*;\n"
      "  wire w;\n"
      "  bit x;\n"
      "  always @(posedge clk) x = w;\n"
      "endmodule\n"
      "module by_parameter;\n"
      "  import pk::*;\n"
      "  parameter bit w = 1;\n"
      "  bit x;\n"
      "  always @(posedge clk) x = w;\n"
      "endmodule\n"
      "module by_port import pk::*; (input var bit w);\n"
      "  bit x;\n"
      "  always @(posedge clk) x = w;\n"
      "endmodule\n"
      "module by_enum_constant;\n"
      "  import pk::*;\n"
      "  enum {v, w} e;\n"
      "  int x;\n"
      "  always @(posedge clk) x = w;\n"
      "endmodule\n"
      "module by_function;\n"
      "  import pk::*;\n"
      "  int y;\n"
      "  function bit h(int q); return q > 0; endfunction\n"
      "  initial @(h(y)) $display(\"h\");\n"
      "endmodule\n"
      "module by_nothing;\n"
      "  import pk::*;\n"
      "  int y;\n"
      "  initial @(h(y)) $display(\"h\");\n"
      "endmodule\n"
      "module top;\n"
      "  plain m0();\n"
      "  by_variable m1();\n"
      "  by_net m2();\n"
      "  by_parameter m3();\n"
      "  by_port m4(.w(1'b1));\n"
      "  by_enum_constant m5();\n"
      "  by_function m6();\n"
      "  by_nothing m7();\n"
      "endmodule\n",
      {5, 43});
}

TEST(HiddenSequenceName, ABlocksDeclarationHidesItsModulesSequence) {
  ExpectNonConstantBoundOnlyAt(R"(module top;
  bit clk;
  int z;
  sequence w(n = z); @(posedge clk) 1 ##[1:n] 1; endsequence initial @(w) $display("w");
  sequence h(n); @(posedge clk) 1 ##[1:n] 1; endsequence
  if (1) begin : by_variable
    bit w, x;
    always @(posedge clk) x = w;
    initial @(w) $display("w");
  end
  if (1) begin : by_net
    wire w;
    bit x;
    always @(posedge clk) x = w;
  end
  if (1) begin : by_parameter
    localparam bit w = 1;
    bit x;
    always @(posedge clk) x = w;
  end
  if (1) begin : by_enum_constant
    enum {v, w} e;
    int x;
    always @(posedge clk) x = w;
  end
  if (1) begin : by_genvar
    for (genvar w = 0; w < 2; w++) begin : loop
      int x;
      always @(posedge clk) x = w;
      if (1) begin : inner
        int y;
        always @(posedge clk) y = w;
      end
    end
  end
  if (1) begin : by_function
    function bit h(int q); return q > 0; endfunction
    initial @(h(z)) $display("h");
    if (1) begin : inner
      initial @(h(z)) $display("h");
    end
  end
  if (1) begin : by_nothing
    initial @(h(z)) $display("h");
  end
endmodule
)",
                               {4, 44});
}

TEST(HiddenSequenceName, ABareNameIsTheNearestDeclarations) {
  ExpectNonConstantBoundOnlyAt(R"(module top;
  bit clk;
  int z;
  bit w, x;
  always @(posedge clk) x = w;
  if (1) begin : inner
    sequence w(n = z); @(posedge clk) 1 ##[1:n] 1; endsequence initial @(w) $display("w");
    if (1) begin : deepest
      bit w, y;
      always @(posedge clk) y = w;
    end
  end
  if (1) begin : other
    sequence w(n = 2); @(posedge clk) 1 ##[1:n] 1; endsequence
    initial @(w) $display("w");
  end
  initial @(w) $display("w");
endmodule
)",
                               {7});
}

TEST(HiddenSequenceName,
     DISABLED_ASequenceWithActualsNearerThanAVariableIsFound) {
  ExpectNonConstantBoundOnlyAt(R"(bit clk;
sequence s(n); @(posedge clk) 1 ##[1:n] 1; endsequence
module top;
  int z;
  bit s, x;
  sequence h(n); @(posedge clk) 1 ##[1:n] 1; endsequence
  always @(posedge clk) x = s;
  if (1) begin : outer
    bit h, y;
    always @(posedge clk) y = h;
    if (1) begin : inner
      sequence h(n); @(posedge clk) 1 ##[1:n] 1; endsequence
      sequence s(n); @(posedge clk) 1 ##1 n; endsequence
      initial @(h(z)) $display("h");
      initial @(s(z)) $display("s");
    end
    if (1) begin : other
      sequence s(n); @(posedge clk) 1 ##[1:n] 1; endsequence
      initial @(s(z)) $display("s");
      initial @(s(2)) $display("s");
    end
    always @(posedge clk) y = h;
  end
  initial @(h(z)) $display("h");
endmodule
)",
                               {14, 19, 24});
}

TEST(HiddenSequenceName, ABodysNameIsFoundFromItsDeclaration) {
  ExpectNonConstantBoundOnlyAt(R"(bit clk;
sequence h(n); @(posedge clk) 1 ##[1:n] 1; endsequence
sequence through_the_unit(n); @(posedge clk) h(n) ##1 1; endsequence
sequence k(n); @(posedge clk) 1 ##[1:n] 1; endsequence
module top;
  int z;
  function automatic bit h(int q); return q > 0; endfunction
  class C;
    extern function bit k(int q);
  endclass
  function bit C::k(int q); return q > 0; endfunction
  sequence through_the_module(n); @(posedge clk) h(n) ##1 1; endsequence
  initial @(through_the_module(z)) $display("module");
  initial @(through_the_unit(z)) $display("unit");
  initial @(through_the_unit(2)) $display("unit");
  initial @(k(z)) $display("k");
endmodule
)",
                               {14, 16});
}

TEST(HiddenSequenceName, AnEnclosingModulesDeclarationHidesAUnitsSequence) {
  ExpectNonConstantBoundOnlyAt(
      "bit clk;\n"
      "int z;\n"
      "sequence w(n = z); @(posedge clk) 1 ##[1:n] 1; endsequence module "
      "plain; initial @(w) $display(\"w\"); endmodule\n"
      "module top;\n"
      "  bit w;\n"
      "  plain p();\n"
      "  module inner;\n"
      "    bit x;\n"
      "    always @(posedge clk) x = w;\n"
      "  endmodule\n"
      "endmodule\n",
      {3});
}

TEST(HiddenSequenceName, AnImportedSequenceIsTakenBeforeTheUnits) {
  ExpectNonConstantBoundOnlyAt(R"(package bounded;
  bit bclk;
  sequence h(n); @(posedge bclk) 1 ##[1:n] 1; endsequence
endpackage
package unbounded;
  bit pclk;
  sequence g(n); @(posedge pclk) 1 ##1 n; endsequence
endpackage
package subroutine;
  function automatic bit g(int q); return q > 0; endfunction
endpackage
bit clk;
sequence h(n); @(posedge clk) 1 ##1 n; endsequence
sequence g(n); @(posedge clk) 1 ##[1:n] 1; endsequence
module by_nothing;
  int z;
  initial @(h(z)) $display("h");
  initial @(g(z)) $display("g");
endmodule
module by_name;
  import bounded::h;
  import unbounded::g;
  int z;
  initial @(h(z)) $display("h");
  initial @(g(z)) $display("g");
endmodule
module by_wildcard;
  import bounded::*;
  import unbounded::*;
  int z;
  initial @(h(z)) $display("h");
  initial @(g(z)) $display("g");
endmodule
module function_by_name;
  import subroutine::g;
  int z;
  initial @(g(z)) $display("g");
endmodule
module function_by_wildcard;
  import subroutine::*;
  int z;
  initial @(g(z)) $display("g");
endmodule
module name_before_wildcard;
  import bounded::*;
  import unbounded::g;
  import subroutine::*;
  int z;
  initial @(g(z)) $display("g");
  initial @(h(z)) $display("h");
endmodule
module below_and_above;
  int z;
  initial @(h(z)) $display("h");
  initial @(g(z)) $display("g");
  import bounded::*;
  import unbounded::*;
  initial @(h(z)) $display("h");
  initial @(g(z)) $display("g");
endmodule
module top;
  by_nothing m0();
  by_name m1();
  by_wildcard m2();
  function_by_name m3();
  function_by_wildcard m4();
  name_before_wildcard m5();
  below_and_above m6();
endmodule
)",
                               {18, 24, 31, 50, 55, 58});
}

TEST(HiddenSequenceName, ABlocksImportIsTakenBeforeItsModulesSequence) {
  ExpectNonConstantBoundOnlyAt(R"(package bounded;
  bit bclk;
  sequence h(n); @(posedge bclk) 1 ##[1:n] 1; endsequence
  sequence s(n); @(posedge bclk) 1 ##[1:n] 1; endsequence
endpackage
package unbounded;
  bit pclk;
  sequence g(n); @(posedge pclk) 1 ##1 n; endsequence
endpackage
package subroutine;
  function automatic bit g(int q); return q > 0; endfunction
endpackage
module top;
  bit clk;
  int z;
  sequence h(n); @(posedge clk) 1 ##1 n; endsequence
  sequence g(n); @(posedge clk) 1 ##[1:n] 1; endsequence
  if (1) begin : by_nothing
    initial @(h(z)) $display("h");
    initial @(g(z)) $display("g");
  end
  if (1) begin : by_name
    import bounded::h;
    import unbounded::g;
    initial @(h(z)) $display("h");
    initial @(g(z)) $display("g");
  end
  if (1) begin : by_wildcard
    initial @(h(z)) $display("h");
    initial @(g(z)) $display("g");
    import bounded::*;
    import unbounded::*;
    initial @(h(z)) $display("h");
    initial @(g(z)) $display("g");
    initial @(s(z)) $display("s");
    initial @(s(2)) $display("s");
  end
  if (1) begin : by_function
    import subroutine::*;
    initial @(g(z)) $display("g");
  end
  if (1) begin : beside_a_sequence_of_its_own
    import bounded::*;
    sequence h(n); @(posedge clk) 1 ##1 n; endsequence
    initial @(h(z)) $display("h");
  end
endmodule
)",
                               {20, 25, 30, 33, 35});
}

TEST(UnnamedExpression, OneIsNoInstanceOfTheLastSequence) {
  ExpectNonConstantBoundOnlyAt(R"(module top;
  bit clk;
  int z;
  bit y;
  sequence w(n = z); @(posedge clk) 1 ##[1:n] 1; endsequence
  initial @(w(2)) y = 1;
  initial $display("nothing");
  initial y = clk && y;
  initial y = 1;
  initial @(w) y = 1;
  if (1) begin : g
    bit x;
    sequence v(n = z); @(posedge clk) 1 ##[1:n] 1; endsequence
    initial x = !x;
    initial $display("nothing");
    initial @(v) x = 1;
  end
endmodule
)",
                               {10, 16});
}

}  // namespace
