#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(InterfaceEnumerationElaboration, AConstantIsNotDeclaredInTheModule) {
  const std::string kSrc =
      "interface i; typedef enum logic [2:0] {A = 1, B = 6} t; endinterface\n"
      "module sub(i p);\n"
      "  typedef p.t t;\n"
      "  t v;\n"
      "  initial v = B;\n"
      "endmodule\n"
      "module top; i n(); sub s(n); endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to unresolved identifier 'B'",
                            LineHolding(kSrc, "v = B"), "23.9"));
}

TEST(InterfaceEnumerationElaboration, ACastToTheTypeNeedsNoConstant) {
  EXPECT_TRUE(
      ElabOk("interface i; typedef enum logic [2:0] {A = 1, B = 6} t;"
             " endinterface\n"
             "module sub(i p);\n"
             "  typedef p.t t;\n"
             "  t v;\n"
             "  initial v = t'(6);\n"
             "endmodule\n"
             "module top; i n(); sub s(n); endmodule\n"));
}

TEST(InterfaceEnumerationElaboration, TheModuleMayDeclareTheConstantsNames) {
  EXPECT_TRUE(
      ElabOk("interface i; typedef enum {A, B} t; endinterface\n"
             "module sub(i p);\n"
             "  typedef p.t t;\n"
             "  typedef enum {B, A} u;\n"
             "  typedef p.t w;\n"
             "  u v = A;\n"
             "endmodule\n"
             "module top; i n(); sub s(n); endmodule\n"));
}

}  // namespace
