#include <gtest/gtest.h>

#include "helpers_elab_reports.h"

namespace {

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
