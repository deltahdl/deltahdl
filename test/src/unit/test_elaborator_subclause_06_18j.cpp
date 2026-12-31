#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string DesignWith(std::string_view declared) {
  return std::string("interface i;\n")
      .append(declared)
      .append(
          "endinterface\n"
          "module sub(i p);\n"
          "  typedef p.t w;\n"
          "  w v;\n"
          "endmodule\n"
          "module top; i n(); sub s(n); endmodule\n");
}

TEST(ForwardTypeThroughPortElaboration, AForwardTypeNeverDefinedIsReported) {
  const std::string kSrc = DesignWith("  typedef t;\n");
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "forward typedef 't' is never resolved by a "
                            "definition in the same scope",
                            LineHolding(kSrc, "typedef t;"), "6.18"));
}

TEST(ForwardTypeThroughPortElaboration, AForwardTypeDefinedIsAccepted) {
  EXPECT_TRUE(ElabOk(DesignWith("  typedef t;\n  typedef logic [6:0] t;\n")));
  EXPECT_TRUE(ElabOk(DesignWith("  typedef logic [6:0] t;\n  typedef t;\n")));
}

void ExpectReported(std::string_view declared, std::string_view line,
                    const std::string& message, std::string_view subclause) {
  const std::string kSrc = DesignWith(declared);
  SCOPED_TRACE(kSrc);
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message,
                            LineHolding(kSrc, line), subclause));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(TypeOperandThroughPortElaboration, AVariableNamedInItsOwnTypeIsReported) {
  ExpectReported("  var type(q) q;\n  typedef type(q) t;\n", "var type(q)",
                 "'q' is used before its declaration", "6.5");
  EXPECT_TRUE(ElabOk(DesignWith(
      "  logic [6:0] r;\n  var type(r) q;\n  typedef type(q) t;\n")));
}

TEST(TypeOperandThroughPortElaboration,
     DISABLED_AnUndeclaredOperandIsReported) {
  ExpectReported("  typedef type(nope) t;\n", "type(nope)",
                 "reference to unresolved identifier 'nope'", "23.9");
  ExpectReported("  logic r;\n  typedef type({nope, r}) t;\n", "type({nope",
                 "reference to unresolved identifier 'nope'", "23.9");
}

TEST(TypeOperandThroughPortElaboration,
     DISABLED_AMemberAScalarLacksIsReported) {
  ExpectReported(
      "  logic r;\n  typedef type(r.nope) t;\n", "type(r.nope",
      "'nope' is not a built-in method of the integral or real value 'r'",
      "23.7");
}

TEST(TypeOperandThroughPortElaboration,
     DISABLED_AParameterSetToItselfIsReported) {
  ExpectReported("  localparam P = P;\n  typedef type(P) t;\n", "P = P",
                 "'P' is used before its declaration", "6.5");
}

void ExpectReportedOnTheFirstLine(const std::string& src,
                                  const std::string& message) {
  SCOPED_TRACE(src);
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 1, "6.18"));
}

TEST(TypeLeadingBackThroughAPortElaboration,
     DISABLED_ATypeTakenAboveItsOwnDeclarationIsReported) {
  ExpectReportedOnTheFirstLine(
      "interface i(i q); typedef q.t t; endinterface\n"
      "module top; initial $display(\"ran\"); endmodule\n",
      "declaration of type 't' does not precede this reference to it");
}

TEST(TypeLeadingBackThroughAPortElaboration,
     DISABLED_TwoForwardTypesTakenFromEachOtherAreReported) {
  ExpectReportedOnTheFirstLine(
      "interface i(j q); typedef t; typedef q.t t; endinterface "
      "interface j(i r); typedef t; typedef r.t t; endinterface\n"
      "module top; initial $display(\"ran\"); endmodule\n",
      "typedef 't' does not resolve to a data type");
}

}  // namespace
