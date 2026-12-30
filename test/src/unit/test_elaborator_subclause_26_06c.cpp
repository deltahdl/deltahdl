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

TEST(TypedefNamedLikeAClassExport, AnExportOfANameNotImportedIsReported) {
  ExpectReports(
      R"(class T;
endclass
package p;
  typedef int T;
endpackage
package later;
  import p::*; export p::T;
  typedef byte T;
endpackage
package absent;
  export p::T;
endpackage
package unused;
  import p::*;
  export p::*;
endpackage
module top;
  import unused::T;
endmodule
)",
      {{8,
        "declaration of 'T' in package 'later' follows an export that "
        "referenced it",
        "26.6"},
       {11, "export 'p::T': 'T' is not imported in package 'absent'", "26.6"},
       {18,
        "explicit import of 'unused::T', which package 'unused' neither "
        "declares nor exports",
        "26.3"}});
}

}  // namespace
