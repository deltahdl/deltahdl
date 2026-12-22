#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string CallerOf(const std::string& decls, const std::string& stmt) {
  return "module leaf;\n"
         "endmodule\n"
         "module top;\n"
         "  leaf a();\n" +
         decls + "  initial " + stmt +
         "\n"
         "endmodule\n";
}

void ExpectReportedOnTheCall(const std::string& src, const char* message,
                             const char* subclause = "32.9") {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message,
                            LineHolding(src, "$sdf_annotate"), subclause));
}

TEST(SdfAnnotateOperands, SevenOperandsAreAccepted) {
  EXPECT_TRUE(
      ElabOk(CallerOf("",
                      "$sdf_annotate(\"t.sdf\", top.a, \"c.cfg\", \"r.log\", "
                      "\"MAXIMUM\", \"1.0:1.0:1.0\", \"FROM_MTM\");")));
}

TEST(SdfAnnotateOperands, DISABLED_ACallInsideAnExpressionIsReported) {
  ExpectReportedOnTheCall(
      CallerOf("  int x;\n", "x = $sdf_annotate(\"t.sdf\");"),
      "$sdf_annotate is a system task and cannot be called as a function");
}

TEST(SdfAnnotateOperands, ACallAsAStatementIsAccepted) {
  EXPECT_TRUE(ElabOk(CallerOf("  int x;\n", "$sdf_annotate(\"t.sdf\");")));
}

TEST(SdfAnnotateOperands, ARealSdfFileOperandIsReported) {
  ExpectReportedOnTheCall(
      CallerOf("  real fname = 1.5;\n", "$sdf_annotate(fname);"),
      "the filename of $sdf_annotate must be a string or an integral value");
}

TEST(SdfAnnotateOperands, StringAndIntegralSdfFileOperandsAreAccepted) {
  EXPECT_TRUE(
      ElabOk(CallerOf("  string sname = \"t.sdf\";\n"
                      "  reg [8*5:1] rname = \"t.sdf\";\n",
                      "begin $sdf_annotate(sname); "
                      "$sdf_annotate(rname); end")));
}

TEST(SdfAnnotateOperands, AnUnquotedInstanceNameIsAccepted) {
  EXPECT_TRUE(ElabOk(CallerOf("", "$sdf_annotate(\"t.sdf\", top.a);")));
}

TEST(SdfAnnotateOperands, AnInstanceAboveTheCallersModuleIsAccepted) {
  EXPECT_TRUE(
      ElabOk("module leaf;\n"
             "endmodule\n"
             "module caller;\n"
             "  initial begin\n"
             "    $sdf_annotate(\"t.sdf\", a);\n"
             "    $sdf_annotate(\"t.sdf\", bank[1]);\n"
             "    $sdf_annotate(\"t.sdf\", , \"c.cfg\");\n"
             "  end\n"
             "endmodule\n"
             "module top;\n"
             "  leaf a();\n"
             "  leaf bank[1:0]();\n"
             "  caller c();\n"
             "endmodule\n"));
}

TEST(SdfAnnotateOperands, AnUndeclaredNameInAnArrayIndexIsReported) {
  ExpectReportedOnTheCall(CallerOf("  leaf bank[1:0]();\n",
                                   "$sdf_annotate(\"t.sdf\", bank[pick]);"),
                          "reference to unresolved identifier 'pick'", "23.9");
}

TEST(SdfAnnotateOperands, ADeclaredConstantInAnArrayIndexIsAccepted) {
  EXPECT_TRUE(ElabOk(CallerOf("  localparam pick = 1;\n  leaf bank[1:0]();\n",
                              "$sdf_annotate(\"t.sdf\", bank[pick]);")));
}

TEST(SdfAnnotateOperands, AnUndeclaredNameAsTheSdfFileIsReported) {
  ExpectReportedOnTheCall(CallerOf("", "$sdf_annotate(fname);"),
                          "reference to unresolved identifier 'fname'", "23.9");
}

}  // namespace
