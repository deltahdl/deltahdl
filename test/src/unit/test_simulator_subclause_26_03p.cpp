#include <gtest/gtest.h>

#include <span>
#include <string>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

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

TEST(PackageTypeArgumentSim, ARangeOfThePackagesTypeCounts) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  typedef logic [0:7] b_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(b_t) b = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial begin\n"
       "    g.b.w = 8'h80;\n"
       "    $display(\"%0d %0d\", g.b.w[0], g.b.w[7]);\n"
       "  end\n"
       "endmodule\n",
       "1 0\n"},
      {"package q;\n"
       "  typedef logic [11:4] o_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class G;\n"
       "    static K #(o_t) s = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  initial begin\n"
       "    q::G::s.w = 8'h80;\n"
       "    $display(\"%0d %0d\", q::G::s.w[11], q::G::s.w[4]);\n"
       "  end\n"
       "endmodule\n",
       "1 0\n"},
      {"package q;\n"
       "  typedef logic [0:7] b_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  K #(b_t) v = new;\n"
       "endpackage\n"
       "module top;\n"
       "  initial begin\n"
       "    q::v.w = 8'h80;\n"
       "    $display(\"%0d %0d\", q::v.w[0], q::v.w[7]);\n"
       "  end\n"
       "endmodule\n",
       "1 0\n"},
      {"package q;\n"
       "  typedef logic [0:7] b_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class G;\n"
       "    function int bit_of(int i);\n"
       "      K #(b_t) k = new;\n"
       "      k.w = 8'h80;\n"
       "      return k.w[i];\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", g.bit_of(0), g.bit_of(7));\n"
       "endmodule\n",
       "1 0\n"},
      {"package q;\n"
       "  typedef logic [0:7] b_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class D extends K #(b_t);\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::D d = new;\n"
       "  initial begin\n"
       "    d.w = 8'h80;\n"
       "    $display(\"%0d %0d\", d.w[0], d.w[7]);\n"
       "  end\n"
       "endmodule\n",
       "1 0\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, MembersAndDimensionsOfThePackagesTypeAreFound) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } s_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(s_t) s = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial begin\n"
       "    g.s.w = 8'h5a;\n"
       "    $display(\"%0d %0d\", g.s.w.hi, g.s.w.lo);\n"
       "  end\n"
       "endmodule\n",
       "5 10\n"},
      {"package q;\n"
       "  typedef struct { int a; byte b; } u_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(u_t) u = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial begin\n"
       "    g.u.w.a = 300;\n"
       "    g.u.w.b = 300;\n"
       "    $display(\"%0d %0d\", g.u.w.a, g.u.w.b);\n"
       "  end\n"
       "endmodule\n",
       "300 44\n"},
      {"package q;\n"
       "  typedef byte a_t [2:4];\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(a_t) a = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial begin\n"
       "    g.a.w[4] = 5;\n"
       "    $display(\"%0d %0d %0d\", g.a.w[4], $left(g.a.w), $size(g.a.w));\n"
       "  end\n"
       "endmodule\n",
       "5 2 3\n"},
      {"package q;\n"
       "  typedef logic [0:7] b_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "    function int first();\n"
       "      w = 8'h80;\n"
       "      return w[0];\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    struct {\n"
       "      struct {\n"
       "        K #(b_t) k;\n"
       "      } inner;\n"
       "    } s;\n"
       "    function int first();\n"
       "      s.inner.k = new;\n"
       "      return s.inner.k.first();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d\", g.first());\n"
       "endmodule\n",
       "1\n"},
      {"package q;\n"
       "  typedef logic [0:7] b_t;\n"
       "  class K #(type P = int);\n"
       "    class N;\n"
       "      P v;\n"
       "      function int bits();\n"
       "        return $bits(v);\n"
       "      endfunction\n"
       "    endclass\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(b_t)::N n = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d\", g.n.bits());\n"
       "endmodule\n",
       "8\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, TheWritingPackagesTypeCounts) {
  const Design kDesigns[] = {
      {"package p;\n"
       "  typedef logic [7:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "endpackage\n"
       "package q;\n"
       "  typedef logic [0:7] b_t;\n"
       "  class G;\n"
       "    p::K #(b_t) b = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial begin\n"
       "    g.b.w = 8'h80;\n"
       "    $display(\"%0d %0d\", g.b.w[0], g.b.w[7]);\n"
       "  end\n"
       "endmodule\n",
       "1 0\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, AnImportedTypeIsTheArgument) {
  const Design kDesigns[] = {
      {"package p;\n"
       "  typedef logic [0:7] b_t;\n"
       "endpackage\n"
       "package q;\n"
       "  import p::b_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(b_t) b = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial begin\n"
       "    g.b.w = 8'h80;\n"
       "    $display(\"%0d %0d\", g.b.w[0], g.b.w[7]);\n"
       "  end\n"
       "endmodule\n",
       "1 0\n"},
      {"package p;\n"
       "  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } s_t;\n"
       "endpackage\n"
       "package q;\n"
       "  import p::*;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(s_t) s = new;\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial begin\n"
       "    g.s.w = 8'h5a;\n"
       "    $display(\"%0d %0d\", g.s.w.hi, g.s.w.lo);\n"
       "  end\n"
       "endmodule\n",
       "5 10\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, ACastInTheArgumentIsToThePackagesType) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(logic [b_t'(6):0]) k = new;\n"
       "    static function int one();\n"
       "      return K #(logic [b_t'(6):0])::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "3 3\n"},
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(logic [type(b_t)'(6):0]) k = new;\n"
       "    static function int one();\n"
       "      return K #(logic [type(b_t)'(6):0])::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "3 3\n"},
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(struct packed {logic [b_t'(6):0] m; b_t n;}) k = new;\n"
       "    static function int one();\n"
       "      return K #(struct packed {logic [b_t'(6):0] m; b_t n;})::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "5 5\n"},
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(logic [$bits({b_t'(6), 1'b0}):0]) k = new;\n"
       "    static function int one();\n"
       "      return K #(logic [$bits({b_t'(6), 1'b0}):0])::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "4 4\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, AMembersRangeInTheArgumentReadsThePackagesType) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(struct packed {logic [b_t'(6):0] m; struct packed {logic "
       "[$bits(b_t):0][b_t'(5):0] n;} s;}) k = new;\n"
       "    static function int one();\n"
       "      return K #(struct packed {logic [b_t'(6):0] m; struct packed "
       "{logic [$bits(b_t):0][b_t'(5):0] n;} s;})::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "9 9\n"},
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(union packed {logic [b_t'(6):0] m; logic [$bits(b_t):0] n;}) k "
       "= new;\n"
       "    static function int one();\n"
       "      return K #(union packed {logic [b_t'(6):0] m; logic "
       "[$bits(b_t):0] n;})::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "3 3\n"},
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(struct packed {logic [b_t'(2):0] m;}) k = new;\n"
       "    static function int one();\n"
       "      return K #(struct packed {logic [b_t'(2):0] m;})::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "3 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim,
     AMembersDimensionInTheArgumentReadsThePackagesType) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(struct {int a [b_t'(6)]; byte b;}) k = new;\n"
       "    static function int one();\n"
       "      return K #(struct {int a [b_t'(6)]; byte b;})::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "72 72\n"},
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(struct {int a [b_t'(6):0]; byte b;}) k = new;\n"
       "    static function int one();\n"
       "      return K #(struct {int a [b_t'(6):0]; byte b;})::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "104 104\n"},
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(struct {int a [b_t'(6) + 1][1:$bits(b_t) - 1]; int c "
       "[b_t'(6)];}) k = new;\n"
       "    static function int one();\n"
       "      return K #(struct {int a [b_t'(6) + 1][1:$bits(b_t) - 1]; int c "
       "[b_t'(6)];})::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "160 160\n"},
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "  endclass\n"
       "  class G;\n"
       "    static function void show();\n"
       "      K #(struct {int d []; int q [$:b_t'(6)]; int s [string]; int a "
       "[b_t'(6)]; byte b;}) k = new;\n"
       "      k.v.d = new[3];\n"
       "      k.v.q.push_back(6);\n"
       "      k.v.q.push_back(7);\n"
       "      $display(\"%0d %0d %0d %0d %0d\", k.v.d.size(), k.v.q.size(), "
       "k.v.q[1], $bits(k.v.a), $bits(k.v.b));\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  initial q::G::show();\n"
       "endmodule\n",
       "3 2 7 64 8\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, EachInstancesParameterSizesAMemberInTheArgument) {
  const Design kDesigns[] = {
      {"module m #(int N = 1);\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "  endclass\n"
       "  K #(struct packed {logic [N:0] a; struct packed {logic [N-1:0] b;} "
       "s;}) k = new;\n"
       "endmodule\n"
       "module top;\n"
       "  m #(3) a();\n"
       "  m #(2) b();\n"
       "  initial $display(\"%0d %0d\", $bits(a.k.v), $bits(b.k.v));\n"
       "endmodule\n",
       "7 5\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, ASizeInTheArgumentIsThePackagesTypes) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  typedef logic [1:0] b_t;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(logic [$bits(b_t):0]) k = new;\n"
       "    static function int one();\n"
       "      return K #(logic [$bits(b_t):0])::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "3 3\n"},
      {"package p;\n"
       "  typedef logic [1:0] b_t;\n"
       "endpackage\n"
       "package q;\n"
       "  import p::*;\n"
       "  class K #(type P = int);\n"
       "    P v;\n"
       "    static function int w();\n"
       "      return $bits(P);\n"
       "    endfunction\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(logic [b_t'(6):0]) k = new;\n"
       "    static function int one();\n"
       "      return K #(logic [$bits(b_t):0])::w();\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", $bits(g.k.v), q::G::one());\n"
       "endmodule\n",
       "3 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, ABlocksTypeIsReadInsideTheArgument) {
  const Design kDesigns[] = {
      {"module top;\n"
       "  typedef logic [2:0] b_t;\n"
       "  if (1) begin : one\n"
       "    typedef logic [1:0] b_t;\n"
       "    class K #(type P = int);\n"
       "      P v;\n"
       "      static function int w();\n"
       "        return $bits(P);\n"
       "      endfunction\n"
       "    endclass\n"
       "    K #(logic [b_t'(6):0]) k = new;\n"
       "    initial $display(\"%0d %0d\", $bits(k.v), K #(logic "
       "[$bits(b_t):0])::w());\n"
       "  end\n"
       "endmodule\n",
       "3 3\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, AWeakReferenceTakesThePackagesClass) {
  const Design kDesigns[] = {
      {"package q;\n"
       "  class C;\n"
       "    int x = 5;\n"
       "  endclass\n"
       "  class G;\n"
       "    C c = new;\n"
       "    weak_reference #(C) r;\n"
       "    function new();\n"
       "      r = new(c);\n"
       "    endfunction\n"
       "    function int x_of();\n"
       "      C got = r.get();\n"
       "      return got.x;\n"
       "    endfunction\n"
       "    function int gives_it();\n"
       "      return r.get() == c;\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  initial $display(\"%0d %0d\", g.x_of(), g.gives_it());\n"
       "endmodule\n",
       "5 1\n"},
      {"package q;\n"
       "  class C;\n"
       "    int x = 5;\n"
       "  endclass\n"
       "  typedef weak_reference #(C) w_t;\n"
       "  class K #(type P = int);\n"
       "    P w;\n"
       "  endclass\n"
       "  class G;\n"
       "    K #(w_t) k = new;\n"
       "    C c = new;\n"
       "    function int is_null();\n"
       "      return k.w == null;\n"
       "    endfunction\n"
       "    function void make();\n"
       "      k.w = new(c);\n"
       "    endfunction\n"
       "    function int x_of();\n"
       "      C got = k.w.get();\n"
       "      return got.x;\n"
       "    endfunction\n"
       "    function int gives_it();\n"
       "      return k.w.get() == c;\n"
       "    endfunction\n"
       "  endclass\n"
       "endpackage\n"
       "module top;\n"
       "  q::G g = new;\n"
       "  int null_before;\n"
       "  initial begin\n"
       "    null_before = g.is_null();\n"
       "    g.make();\n"
       "    $display(\"%0d %0d %0d\", null_before, g.x_of(), g.gives_it());\n"
       "  end\n"
       "endmodule\n",
       "1 5 1\n"},
  };
  ExpectOutputs(kDesigns);
}

TEST(PackageTypeArgumentSim, ANullWeakReferenceOfThePackagesTypeIsReported) {
  for (const std::string kGiven : {"w_t", "q::w_t"}) {
    const std::string kSource =
        "package q;\n"
        "  class C;\n"
        "  endclass\n"
        "  typedef weak_reference #(C) w_t;\n"
        "  class K #(type P = int);\n"
        "    P w;\n"
        "  endclass\n"
        "  class G;\n"
        "    K #(" +
        kGiven +
        ") k = new;\n"
        "    function void reads();\n"
        "      void'(k.w.get());\n"
        "    endfunction\n"
        "  endclass\n"
        "endpackage\n"
        "module top;\n"
        "  q::G g = new;\n"
        "  initial g.reads();\n"
        "endmodule\n";
    SimFixture f;
    RunCapture(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "method 'get' called through a null handle",
                              LineHolding(kSource, "k.w.get()"), "8.4"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
  }
}

}  // namespace
