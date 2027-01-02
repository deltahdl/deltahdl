#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_elab_reports.h"
#include "helpers_reported_error.h"

namespace {

TEST(TypedefNamedLikeAClassImport, AnImportThatCollidesIsReported) {
  ExpectReports(
      R"(class Outer;
  class T;
  endclass
endclass
package p;
  typedef int T;
endpackage
package q;
  typedef byte T;
endpackage
module two_imports;
  import p::T;
  import q::T;
endmodule
module after_a_variable;
  int T;
  import p::T;
endmodule
module after_a_use;
  import p::*;
  initial $display("%0d", $bits(T));
  typedef byte T;
endmodule
module ambiguous;
  import p::*;
  import q::*;
  initial $display("%0d", $bits(T));
endmodule
module top;
  two_imports a ();
  after_a_variable b ();
  after_a_use c ();
  ambiguous d ();
endmodule
)",
      {{13,
        "explicit import of 'q::T' conflicts with earlier explicit import from "
        "'p'",
        "26.3"},
       {17,
        "explicit import of 'p::T' collides with existing declaration of 'T'",
        "26.3"},
       {22,
        "declaration of 'T' follows a reference resolved through a wildcard "
        "package import",
        "26.3"},
       {27,
        "reference to 'T' is ambiguous between wildcard imports of packages "
        "'p' and 'q'",
        "26.3"}});
}

TEST(TypedefNamedLikeAClassImport, AnImportOfANameThePackageLacksIsReported) {
  ExpectReports(R"(package p;
  typedef byte t;
endpackage
module top;
  import p::t;
  import p::absent;
  t v;
endmodule
package z;
  class t;
  endclass
endpackage
)",
                {{6,
                  "explicit import of 'p::absent', which package 'p' neither "
                  "declares nor exports",
                  "26.3"}});
}

TEST(TypedefNamedLikeAClassImport, ANameThePackageLacksIsReported) {
  ExpectReports(
      R"(package t;
  int n = 4;
endpackage
module top;
  int u;
  int v;
  initial begin
    u = t::n;
    v = t::w;
  end
  typedef int t;
  t later;
endmodule
module other;
  typedef int w;
endmodule
package z;
  class t;
  endclass
  class w;
  endclass
endpackage
)",
      {{9,
        "reference to 't::w', which package 't' neither declares nor exports",
        "26.3"}});
}

TEST(EmptyEscapedNameImport, ANameThePackageLacksIsReported) {
  ExpectReports(R"(package p;
  int v;
endpackage
module top;
  import p::v;
  import p::\ ;
endmodule
)",
                {{6,
                  "explicit import of 'p::', which package 'p' neither "
                  "declares nor exports",
                  "26.3"}});
}

TEST(MissingMemberOfOuterData, OneOfAPackagesVariableIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  typedef struct packed {logic hi, lo;} two;
  two x;
  logic v = x.mid;
  function void f();
    two l;
    l.mid = 1;
    x.mid = 1;
  endfunction
  class C;
    logic q = x.mid;
    function void g();
      x.mid = 1;
    endfunction
  endclass
endpackage
module t;
  import p::*;
  initial x.mid = 1;
  initial p::x.mid = 1;
  wire w;
  assign w = x.mid;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 4,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 7,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 8,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 11,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 13,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 19,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 20,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 22,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 8u);
}

TEST(MissingMemberOfOuterData, OneOfTheUnitsVariableIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed {logic hi, lo;} two;
two y;
logic v = y.mid;
function void f();
  y.mid = 1;
endfunction
class C;
  logic q = y.mid;
  function void g();
    y.mid = 1;
  endfunction
endclass
module t;
  initial y.mid = 1;
  initial $unit::y.mid = 1;
  wire w;
  assign w = y.mid;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 3,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 5,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 8,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 10,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 14,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 15,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 17,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 7u);
}

TEST(MissingMemberOfOuterData, OneInAnyDesignElementIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  typedef struct packed {logic hi, lo;} two;
  two x;
  logic w = x.hi;
  logic v = x.mid;
  class C;
    logic q = x.mid;
  endclass
endpackage
interface bus;
  import p::*;
  two z;
  wire a;
  assign a = z.mid;
endinterface
module t;
  import p::*;
  logic clk;
  bus i();
  assert property (@(posedge clk) x.mid);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 5,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 7,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 14,
                            "23.7"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'two' has no member named 'mid'", 20,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(MissingMemberOfOuterData, TheMembersOfAPackagesVariableAreAccepted) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  typedef struct packed {logic hi, lo;} two;
  two x;
  logic v = x.hi;
  function void f();
    two l;
    l.hi = 1;
    x.hi = 1;
  endfunction
  class C;
    logic q = x.hi;
    function void g();
      x.hi = 1;
    endfunction
  endclass
endpackage
module t;
  import p::*;
  initial x.hi = 1;
  initial p::x.hi = 1;
  wire w;
  assign w = x.hi;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(MissingMemberOfOuterData, TheMembersOfTheUnitsVariableAreAccepted) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct packed {logic hi, lo;} two;
two y;
logic v = y.hi;
function void f();
  y.hi = 1;
endfunction
class C;
  logic q = y.hi;
  function void g();
    y.hi = 1;
  endfunction
endclass
module t;
  initial y.hi = 1;
  initial $unit::y.hi = 1;
  wire w;
  assign w = y.hi;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
