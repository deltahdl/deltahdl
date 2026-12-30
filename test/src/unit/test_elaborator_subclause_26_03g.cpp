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

}  // namespace
