#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct Report {
  uint32_t line;
  std::string_view message;
  std::string_view subclause;
};

void ExpectReports(const std::string& source,
                   std::initializer_list<Report> reports) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f, "top");
  const DiagnosticView kDiags = f.diag.Diagnostics();
  for (const Report& report : reports)
    EXPECT_TRUE(
        ReportedError(kDiags, report.message, report.line, report.subclause));
  EXPECT_EQ(f.diag.ErrorCount(), reports.size()) << ErrorsOf(kDiags);
}

TEST(TypedefNamedLikeAClassElaboration, ASecondDeclarationOfItsNameIsReported) {
  ExpectReports(
      R"(class Outer;
  class T;
  endclass
endclass
package p;
  typedef int T;
  int T;
endpackage
typedef byte T;
function int T();
  return 1;
endfunction
module top;
endmodule
)",
      {{7, "redeclaration of 'T' in package 'p'", "3.13"},
       {10, "redeclaration of 'T' in compilation-unit scope", "3.13"}});
  ExpectReports(R"(class Outer;
  class T;
  endclass
endclass
module by_variable;
  typedef int T;
  int T;
endmodule
module by_typedef;
  typedef int T;
  typedef byte T;
endmodule
module by_port(input logic [7:0] T);
  typedef int T;
endmodule
module top;
  logic [7:0] bus;
  by_variable v ();
  by_typedef t ();
  by_port p (bus);
  function automatic int f(int T);
    typedef byte T;
    return 1;
  endfunction
  initial begin
    automatic int r = f(3);
    typedef int T;
    int T;
  end
  if (1) begin : g
    typedef int T;
    int T;
  end
endmodule
)",
                {{7, "redeclaration of 'T'", "23.9"},
                 {11, "redeclaration of 'T'", "23.9"},
                 {14, "redeclaration of port 'T'", "3.13"},
                 {22, "redeclaration of 'T'", "23.9"},
                 {28, "redeclaration of 'T'", "23.9"},
                 {32, "redeclaration of 'T'", "23.9"}});
  ExpectReports(R"(class Outer;
  class T;
  endclass
endclass
module top;
  typedef int T;
  initial begin : T
  end
endmodule
)",
                {{7, "redeclaration of 'T'", "23.9"}});
}

TEST(TypedefNamedLikeAClassElaboration,
     ATypeOfAnImplementedInterfaceClassIsNotInherited) {
  ExpectReports(R"(interface class I;
  typedef byte t;
endclass
class D implements I;
  t v;
  I::t w;
endclass
package q;
  class t;
    int n;
  endclass
endpackage
module top;
endmodule
)",
                {{5,
                  "type 't' is not inherited from interface class 'I' through "
                  "'implements'",
                  "8.26.3"}});
}

TEST(TypedefNamedLikeAClassElaboration,
     TwoInterfaceClassesTypesOfOneNameAreAConflict) {
  ExpectReports(R"(interface class I;
  typedef byte t;
endclass
interface class J;
  typedef int t;
endclass
interface class K extends I, J;
endclass
interface class L extends I, J;
  typedef I::t t;
endclass
package q;
  class t;
    int n;
  endclass
endpackage
module top;
endmodule
)",
                {{7,
                  "parameter or type 't' in interface class 'K' is inherited "
                  "from multiple interface classes",
                  "8.26.6.2"}});
}

TEST(TypedefNamedLikeAClassElaboration,
     ATypeUsedAboveItsDeclarationIsReported) {
  ExpectReports(
      R"(module top;
  typedef logic [3:0] u;
  t v;
  typedef byte t;
  t w;
  u x;
endmodule
package q;
  class t;
    int n;
  endclass
  class u;
    int n;
  endclass
endpackage
)",
      {{3, "declaration of type 't' does not precede this reference to it",
        "6.18"}});
}

TEST(TypedefNamedLikeAClassElaboration,
     AResolutionFunctionsClassIsGivenTheTypedef) {
  ExpectReports(R"(typedef logic [7:0] w_t;
class R #(type T = logic);
  static function T sum(input T driver []);
    sum = 0;
    foreach (driver[i]) sum += driver[i];
  endfunction
endclass
nettype w_t sum_net with R#(w_t)::sum;
module top;
  sum_net n;
  assign n = 8'd5;
  assign n = 8'd7;
endmodule
package q;
  class w_t;
    int n;
  endclass
endpackage
)",
                {});
}

TEST(TypedefNamedLikeAClassElaboration,
     ASelectionThroughAParameterThatIsNoClassIsReported) {
  ExpectReports(R"(class X #(type V = int);
endclass
class K;
  typedef byte inner;
endclass
localparam type T = int;
localparam type U = K;
typedef X #(U::inner) a;
typedef X #(T::inner) b;
var type(X #(T::inner)) c;
var type(X #(U::inner)) d;
module other;
  typedef int T;
  typedef int U;
endmodule
package q;
  class T;
    int n;
  endclass
  class U;
    int n;
  endclass
endpackage
module top;
endmodule
)",
                {{9,
                  "type parameter 'T' used as a class scope resolution prefix "
                  "does not resolve to a class",
                  "6.20.3"},
                 {10,
                  "type parameter 'T' used as a class scope resolution prefix "
                  "does not resolve to a class",
                  "6.20.3"}});
}

TEST(TypedefNamedLikeAClassElaboration,
     APortBehindAnotherNameIsSizedByTheTypedef) {
  ExpectReports(R"(module c(.p(i));
  typedef logic [3:0] t;
  input logic i [$bits(t)];
endmodule
module top;
  logic a [4];
  c u(.p(a));
endmodule
package z;
  class t;
  endclass
endpackage
)",
                {});
}

TEST(TypedefNamedLikeAClassElaboration, ATypeItsClassLacksIsReported) {
  ExpectReports(R"(class K;
  typedef byte u;
endclass
module other;
  typedef int w;
endmodule
module top;
  K::u here;
  K::w v;
endmodule
package z;
  class w;
  endclass
endpackage
)",
                {{9, "class 'K' declares no type 'w'", "8.23"}});
}

}  // namespace
