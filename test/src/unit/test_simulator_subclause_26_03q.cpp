#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"

using namespace delta;

namespace {

void ExpectOutput(const std::string& source, const std::string& output) {
  SimFixture f;
  EXPECT_EQ(RunCapture(source, f), output);
  EXPECT_FALSE(f.has_errors);
}

TEST(TypedefNamedLikeAClassImportSim, AnImportNamesThePackagesTypedef) {
  ExpectOutput(R"(class T;
endclass
package p;
  typedef int T;
endpackage
package q;
  typedef byte unsigned T;
endpackage
package r;
  import p::T;
  export p::T;
endpackage
module named;
  import p::T;
  T v = 300;
  initial #1 $display("%0d %0d", v, $bits(v));
endmodule
module wild;
  import q::*;
  T v = 300;
  initial #2 $display("%0d %0d", v, $bits(v));
endmodule
module nearer;
  import p::*;
  if (1) begin : g
    import q::T;
    T v = 300;
    initial #3 $display("%0d %0d", v, $bits(v));
  end
  T v = 300;
  initial #4 $display("%0d %0d", v, $bits(T));
endmodule
module handed_on;
  import p::T;
  import r::T;
  T v = 303;
  initial #5 $display("%0d", v);
endmodule
module top;
  named a ();
  wild b ();
  nearer c ();
  handed_on d ();
endmodule
)",
               "300 32\n44 8\n44 8\n300 32\n303\n");
}

TEST(TypedefNamedLikeAClassImportSim, AGenerateBlockImportsATypedefAndAClass) {
  ExpectOutput(R"(package p;
  class t;
    int q = 4;
  endclass
  typedef byte w;
  nettype logic [3:0] nt;
endpackage
module other;
  typedef int t;
  typedef int nt;
endmodule
module top;
  if (1) begin : a
    import p::*;
    t o = new;
    w v = 300;
    nt n;
    assign n = 21;
    initial #1 $display("%0d %0d %0d", o.q, v, n);
  end
  if (1) begin : b
    import p::t;
    t o = new;
    initial #2 $display("%0d", o.q);
  end
  if (1) begin : c
    import std::*;
    process h;
    initial #3 begin
      h = process::self();
      $display("%0d", h != null);
    end
  end
endmodule
package z;
  class w;
  endclass
  class nt;
  endclass
endpackage
)",
               "4 44 5\n4\n1\n");
}

}  // namespace
