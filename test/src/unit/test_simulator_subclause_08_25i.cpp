#include <gtest/gtest.h>

#include <span>
#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

struct Design {
  std::string source;
  std::string output;
};

void ExpectOutputs(std::span<const Design> designs) {
  for (const Design& design : designs) {
    SCOPED_TRACE(design.source);
    SimFixture f;
    EXPECT_EQ(RunCapture(design.source, f), design.output);
    EXPECT_FALSE(f.has_errors);
  }
}

TEST(TypedefArgumentRangeSim, TheUnitsConstantBoundsItsTypedef) {
  const Design kDesigns[] = {
      {"localparam int N = 6;\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "typedef K #(logic [N:0]) kp;\n"
       "module top;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AnInterfacesConstantBoundsItsTypedef) {
  const Design kDesigns[] = {
      {"interface i;\n"
       "  localparam int N = 6;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endinterface\n"
       "module top;\n"
       "  i u();\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, APackagesConstantBoundsItsTypedef) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  localparam int N = 6;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  class G;\n"
       "    static function int f();\n"
       "      return kp::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  initial $display(\"%0d %0d\", q::kp::w(), q::G::f());\n"
       "endmodule\n",
       "7 7\n"},
      {"package q;\n"
       "  localparam int N = 6;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  class G;\n"
       "    static function int f();\n"
       "      return kp::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  localparam int N = 2;\n"
       "  initial $display(\"%0d %0d %0d\", q::kp::w(), q::G::f(), N);\n"
       "endmodule\n",
       "7 7 2\n"},
      {"package q;\n"
       "  localparam int N = 6;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [$clog2(N * 8) - 1:0]) kp;\n"
       "  class G;\n"
       "    static function int f();\n"
       "      return kp::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  initial $display(\"%0d %0d\", q::kp::w(), q::G::f());\n"
       "endmodule\n",
       "6 6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, APackagesConstantBoundsATypedefOfItsClass) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  localparam int N = 6;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class H;\n"
       "    typedef K #(logic [N:0]) kp;\n"
       "    static function int f();\n"
       "      return kp::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  initial $display(\"%0d\", q::H::f());\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, EachInstancesParameterBoundsItsTypedef) {
  const Design kDesigns[] = {
      {"module m #(int N = 1);\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  initial #N $display(\"%0d\", kp::w());\n"
       "endmodule\n"
       "module top;\n"
       "  m #(2) a();\n"
       "  m #(4) b();\n"
       "endmodule\n",
       "3\n5\n"},
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module m #(int N = 1);\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  initial #N $display(\"%0d\", kp::w());\n"
       "endmodule\n"
       "module top;\n"
       "  m #(2) a();\n"
       "  m #(4) b();\n"
       "endmodule\n",
       "3\n5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AnInstancesParameterComesBeforeTheTopModules) {
  const Design kDesigns[] = {
      {"module m #(int N = 1);\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  initial #N $display(\"%0d\", kp::w());\n"
       "endmodule\n"
       "module top;\n"
       "  localparam int N = 9;\n"
       "  m #(2) a();\n"
       "  m #(4) b();\n"
       "endmodule\n",
       "3\n5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AModulesConstantBoundsItsTypedef) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  localparam int N = 6;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "7\n"},
      {"module top;\n"
       "  localparam int N = 6;\n"
       "  class V #(int N = 1, type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef V #(9, logic [N:0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AClassesConstantBoundsItsTypedef) {
  const Design kDesigns[] = {
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "class H;\n"
       "  localparam int N = 6;\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  static function int f();\n"
       "    return kp::w();\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  localparam int N = 2;\n"
       "  initial $display(\"%0d %0d\", H::f(), N);\n"
       "endmodule\n",
       "7 2\n"},
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "class H #(int N = 1);\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  static function int f();\n"
       "    return kp::w();\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial $display(\"%0d %0d\", H #(6)::f(), H #(3)::f());\n"
       "endmodule\n",
       "7 4\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, TypedefsOfTwoRangesAreTwoSpecializations) {
  const Design kDesigns[] = {
      {"localparam int N = 6;\n"
       "localparam int M = 2;\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "typedef K #(logic [N:0]) kp;\n"
       "typedef K #(logic [M:0]) mp;\n"
       "module top;\n"
       "  initial $display(\"%0d %0d\", kp::w(), mp::w());\n"
       "endmodule\n",
       "7 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, APathNamesTheConstantInTheRange) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  localparam int N = 6;\n"
       "endpackage\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "typedef K #(logic [q::N:0]) kp;\n"
       "module top;\n"
       "  typedef K #(logic [q::N:0]) mp;\n"
       "  initial $display(\"%0d %0d\", kp::w(), mp::w());\n"
       "endmodule\n",
       "7 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AFunctionIsCalledInTheRange) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  function automatic int up(int n);\n"
       "    return n + 1;\n"
       "  endfunction\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [up(3):0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "5\n"},
      {"localparam int N = 3;\n"
       "function automatic int up(int n);\n"
       "  return n + 1;\n"
       "endfunction\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "typedef K #(logic [up(N):0]) kp;\n"
       "module top;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, ATypesWidthIsReadInTheRange) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  typedef logic [2:0] T;\n"
       "endpackage\n"
       "typedef logic [2:0] T;\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "typedef K #(logic [$bits(T):0]) kp;\n"
       "typedef K #(logic [$bits(q::T):0]) qp;\n"
       "module top;\n"
       "  initial $display(\"%0d %0d\", kp::w(), qp::w());\n"
       "endmodule\n",
       "4 4\n"},
      {"module top;\n"
       "  logic [5:0] v;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [$bits(type(v)):0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AFunctionKnownLaterIsCalledInTheRange) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  localparam int N = 3;\n"
       "  function automatic int up(int n);\n"
       "    return n + 1;\n"
       "  endfunction\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class H;\n"
       "    typedef K #(logic [up(N):0]) kp;\n"
       "    static function int f();\n"
       "      return kp::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "  initial $display(\"%0d\", H::f());\n"
       "endmodule\n",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AnEnumerationsMethodIsCalledInTheRange) {
  const Design kDesigns[] = {
      {"typedef enum int {A = 3, C = 6} e_t;\n"
       "localparam e_t E = A;\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "class H;\n"
       "  typedef K #(logic [E.next():0]) kp;\n"
       "  static function int f();\n"
       "    return kp::w();\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial $display(\"%0d\", H::f());\n"
       "endmodule\n",
       "7\n"},
      {"module top;\n"
       "  typedef enum int {A = 3, C = 6} e_t;\n"
       "  localparam e_t E = A;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [E.next():0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "7\n"},
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w(); return $bits(P); endfunction\n"
       "endclass\n"
       "module top;\n"
       "  typedef enum int {A = 3, C = 6} e_t;\n"
       "  localparam e_t E = A;\n"
       "  typedef K #(logic [E.next():0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AnImportedTypeCastsInTheRange) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  typedef int i_t;\n"
       "  localparam int N = 6;\n"
       "endpackage\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  import q::*;\n"
       "  typedef K #(logic [i_t'(N):0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "7\n"},
      {"package q;\n"
       "  typedef int i_t;\n"
       "  localparam int N = 6;\n"
       "endpackage\n"
       "import q::*;\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "typedef K #(logic [i_t'(N):0]) kp;\n"
       "module top;\n"
       "  localparam int N = 2;\n"
       "  initial $display(\"%0d\", kp::w() + N - 2);\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AnInstancesImportsAreReadInTheRange) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  typedef logic [2:0] b_t;\n"
       "  localparam int N = 13;\n"
       "endpackage\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module m;\n"
       "  import q::*;\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n"
       "module top;\n"
       "  m a();\n"
       "endmodule\n",
       "14\n"},
      {"package q;\n"
       "  typedef logic [2:0] b_t;\n"
       "  localparam int N = 13;\n"
       "endpackage\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module m;\n"
       "  import q::*;\n"
       "  typedef K #(logic [b_t'(N):0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n"
       "module top;\n"
       "  m a();\n"
       "endmodule\n",
       "6\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim,
     TypedefsOfAnInstanceAreSpecializationsOfTheirOwn) {
  const Design kDesigns[] = {
      {"class K #(type P = int);\n"
       "  static int c;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module m;\n"
       "  localparam int N = 3;\n"
       "  typedef K #(logic [N:0]) ka;\n"
       "  typedef K #(logic [0:N+4]) kb;\n"
       "  typedef K #(logic [N:0][2:0]) kc;\n"
       "  initial begin\n"
       "    ka::c = 1;\n"
       "    kb::c = 2;\n"
       "    kc::c = 3;\n"
       "    $display(\"%0d %0d %0d %0d %0d %0d\",\n"
       "             ka::w(), kb::w(), kc::w(), ka::c, kb::c, kc::c);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  m a();\n"
       "endmodule\n",
       "4 8 12 1 2 3\n"},
      {"class K #(type P = int);\n"
       "  static int c;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module m;\n"
       "  localparam int N = 3;\n"
       "  localparam int M = 7;\n"
       "  logic [5:0] v;\n"
       "  typedef K #(logic [$bits(type(v))+N:0]) ka;\n"
       "  typedef K #(logic [$bits(type(v))+M:0]) kb;\n"
       "  initial begin\n"
       "    ka::c = 1;\n"
       "    kb::c = 2;\n"
       "    $display(\"%0d %0d %0d %0d\",\n"
       "             ka::w(), kb::w(), ka::c, kb::c);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  m a();\n"
       "endmodule\n",
       "10 14 1 2\n"},
      {"class K #(type P = int);\n"
       "  static int c;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module m;\n"
       "  typedef struct packed {\n"
       "    logic [7:0] a;\n"
       "    logic [7:0] b;\n"
       "  } s_t;\n"
       "  localparam s_t R = '{a: 8'd3, b: 8'd6};\n"
       "  typedef K #(logic [R.a:0]) ka;\n"
       "  typedef K #(logic [R.b:0]) kb;\n"
       "  initial begin\n"
       "    ka::c = 1;\n"
       "    kb::c = 2;\n"
       "    $display(\"%0d %0d %0d %0d\",\n"
       "             ka::w(), kb::w(), ka::c, kb::c);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  m a();\n"
       "endmodule\n",
       "4 7 1 2\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, ANegativeBoundIsReadInTheRange) {
  const Design kDesigns[] = {
      {"class K #(type P = int);\n"
       "  static int c;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  localparam int N = 3;\n"
       "  typedef K #(logic [N-4:-N]) ka;\n"
       "  typedef K #(logic [-1:-3]) kb;\n"
       "  initial begin\n"
       "    ka::c = 1;\n"
       "    kb::c = 2;\n"
       "    $display(\"%0d %0d %0d %0d\",\n"
       "             ka::w(), kb::w(), ka::c, kb::c);\n"
       "  end\n"
       "endmodule\n",
       "3 3 2 2\n"},
      {"class K #(type P = int);\n"
       "  static int c;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module m;\n"
       "  localparam int N = 3;\n"
       "  typedef K #(logic [-N:0]) ka;\n"
       "  typedef K #(logic [-N-4:0]) kb;\n"
       "  initial begin\n"
       "    ka::c = 1;\n"
       "    kb::c = 2;\n"
       "    $display(\"%0d %0d %0d %0d\",\n"
       "             ka::w(), kb::w(), ka::c, kb::c);\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  m a();\n"
       "endmodule\n",
       "4 8 1 2\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AClassesMembersAreReadInTheRange) {
  const Design kDesigns[] = {
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "class H;\n"
       "  static function int own();\n"
       "    return 6;\n"
       "  endfunction\n"
       "  typedef K #(logic [own():0]) kp;\n"
       "  static function int f();\n"
       "    return kp::w();\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  initial $display(\"%0d\", H::f());\n"
       "endmodule\n",
       "7\n"},
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "class J;\n"
       "  localparam int N = 6;\n"
       "  static function int f();\n"
       "    return 4;\n"
       "  endfunction\n"
       "endclass\n"
       "typedef K #(logic [J::N:0]) kp;\n"
       "typedef K #(logic [J::f():0]) kf;\n"
       "module top;\n"
       "  initial $display(\"%0d %0d\", kp::w(), kf::w());\n"
       "endmodule\n",
       "7 5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, ALetIsExpandedInTheRange) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  let up(n) = n + 1;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [up(3):0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "5\n"},
      {"package q;\n"
       "  let up(n) = n + 1;\n"
       "endpackage\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w(); return $bits(P); endfunction\n"
       "endclass\n"
       "module top;\n"
       "  import q::*;\n"
       "  typedef K #(logic [up(3):0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, DISABLED_ALetOfTheUnitIsExpandedInTheRange) {
  const Design kDesigns[] = {
      {"let up(n) = n + 1;\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w(); return $bits(P); endfunction\n"
       "endclass\n"
       "module top;\n"
       "  typedef K #(logic [up(3):0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AStructuresMemberIsReadInTheRange) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  typedef struct packed {\n"
       "    logic [7:0] a;\n"
       "    logic [7:0] b;\n"
       "  } s_t;\n"
       "  localparam s_t R = '{a: 8'd3, b: 8'd6};\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [R.b:0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "7\n"},
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w(); return $bits(P); endfunction\n"
       "endclass\n"
       "module top;\n"
       "  typedef struct packed {\n"
       "    logic [7:0] a;\n"
       "    logic [7:0] b;\n"
       "  } s_t;\n"
       "  localparam s_t R = '{a: 8'd3, b: 8'd6};\n"
       "  typedef K #(logic [R.b:0]) kp;\n"
       "  initial $display(\"%0d\", kp::w());\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, ANestedClassesTypedefReadsTheUnitsConstant) {
  const Design kDesigns[] = {
      {"localparam int N = 6;\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "class Z;\n"
       "  class H;\n"
       "    typedef K #(logic [N:0]) kp;\n"
       "    static function int f();\n"
       "      return kp::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endclass\n"
       "module top;\n"
       "  initial $display(\"%0d\", Z::H::f());\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AModulesTypedefIsABaseClass) {
  const Design kDesigns[] = {
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  localparam int N = 6;\n"
       "  typedef K #(logic [N:0]) kp;\n"
       "  class X extends kp;\n"
       "  endclass\n"
       "  initial $display(\"%0d\", X::w());\n"
       "endmodule\n",
       "7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AModulesVariableIsMeasuredInTheRange) {
  const Design kDesigns[] = {
      {"class K #(type P = int);\n"
       "  P held;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  logic [5:0] v;\n"
       "  typedef K #(logic [$bits(v):0]) kp;\n"
       "  typedef kp kq;\n"
       "  initial $display(\"%0d %0d\", kp::w(), kq::w());\n"
       "endmodule\n",
       "7 7\n"},
      {"module top;\n"
       "  logic [5:0] v;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  typedef K #(logic [$bits(v):0]) kp;\n"
       "  typedef kp kq;\n"
       "  initial $display(\"%0d %0d\", kp::w(), kq::w());\n"
       "endmodule\n",
       "7 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AnElementOfAModulesArrayIsReadInTheRange) {
  const Design kDesigns[] = {
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  localparam int A [2] = '{3, 6};\n"
       "  typedef K #(logic [A[1]:0]) kp;\n"
       "  class X extends kp;\n"
       "  endclass\n"
       "  initial $display(\"%0d %0d\", kp::w(), X::w());\n"
       "endmodule\n",
       "7 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim,
     DISABLED_AVariableNamedAsAPropertyIsMeasuredInTheRange) {
  const Design kDesigns[] = {
      {"class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module top;\n"
       "  logic [5:0] v;\n"
       "  typedef K #(logic [$bits(v):0]) kp;\n"
       "  typedef kp kq;\n"
       "  initial $display(\"%0d %0d\", kp::w(), kq::w());\n"
       "endmodule\n",
       "7 7\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, AFunctionTakesTheInstancesParameterInTheRange) {
  const Design kDesigns[] = {
      {"function automatic int up(int n);\n"
       "  return n + 1;\n"
       "endfunction\n"
       "class K #(type P = int);\n"
       "  P v;\n"
       "  static function int w();\n"
       "    return $bits(P);\n"
       "  endfunction\n"
       "endclass\n"
       "module m #(int N = 1);\n"
       "  typedef K #(logic [up(N):0]) kp;\n"
       "  initial begin\n"
       "    #N;\n"
       "    $write(\"%0d%s\", kp::w(), N == 3 ? \" \" : \"\\n\");\n"
       "  end\n"
       "endmodule\n"
       "module top;\n"
       "  m #(3) a();\n"
       "  m #(7) b();\n"
       "endmodule\n",
       "5 9\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(TypedefArgumentRangeSim, ATypedefOfANestedClassReadsItsOwnScopesConstant) {
  const Design kDesigns[] = {
      {"localparam int N = 6;\n"
       "class H;\n"
       "  localparam int N = 1;\n"
       "  class K #(type P = int);\n"
       "    static int c;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "endclass\n"
       "typedef H::K #(logic [N:0]) ka;\n"
       "module top;\n"
       "  localparam int N = 2;\n"
       "  initial begin\n"
       "    ka::c = 1;\n"
       "    $display(\"%0d %0d\",\n"
       "             ka::w(), ka::c);\n"
       "  end\n"
       "endmodule\n",
       "7 1\n"},
      {"package q;\n"
       "  localparam int N = 6;\n"
       "  class H;\n"
       "    class K #(type P = int);\n"
       "      static int c;\n"
       "      static function int w();\n"
       "        return $bits(P);\n"
       "      endfunction\n"
       "    endclass\n"
       "  endclass\n"
       "  typedef H::K #(logic [N:0]) ka;\n"
       "  typedef H::K #(logic [2:0]) kb;\n"
       "endpackage\n"
       "module top;\n"
       "  localparam int N = 2;\n"
       "  initial begin\n"
       "    q::ka::c = 1;\n"
       "    q::kb::c = 2;\n"
       "    $display(\"%0d %0d %0d %0d\",\n"
       "             q::ka::w(), q::kb::w(), q::ka::c, q::kb::c);\n"
       "  end\n"
       "endmodule\n",
       "7 3 1 2\n"},
  };
  ExpectOutputs(kDesigns);
}

}  // namespace
