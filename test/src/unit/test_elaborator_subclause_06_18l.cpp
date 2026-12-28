#include <gtest/gtest.h>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(HiddenTypeInAReport, AnEnumerationsBaseIsNamedAsWritten) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef real T;\n"
      "  if (1) begin : g\n"
      "    typedef enum T { A, B } T;\n"
      "    T v;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "enum base type 'T' is not an integer_atom_type or "
                            "integer_vector_type",
                            4, "6.19"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(HiddenTypeInAReport, AnEnumerationsBaseWithARangeIsNamedAsWritten) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef int T;\n"
      "  if (1) begin : g\n"
      "    typedef enum T [3:0] { A, B } T;\n"
      "    T v;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "packed dimension not permitted on enum base type "
                            "'T' that denotes an integer_atom_type",
                            4, "6.19"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(HiddenTypeInAReport, AMembersStructureIsNamedAsWritten) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct { bit x; } T;\n"
      "  if (1) begin : g\n"
      "    typedef struct { T a; } T;\n"
      "    T v; initial v.a.y = 1;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 'T' has no member named 'y'", 5,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(HiddenTypeInAReport, AMembersTaggedUnionIsNamedAsWritten) {
  const char* const kDesigns[] = {
      "typedef union tagged { int i; } T;\n"
      "module top;\n"
      "  typedef union tagged { T a; int k; } T;\n"
      "  T v;\n"
      "  initial v = tagged a\n"
      "      (tagged j 3);\n"
      "endmodule\n",
      "module top;\n"
      "  typedef union tagged { int i; } T;\n"
      "  module inner;\n"
      "    typedef union tagged { T a; int k; } T;\n"
      "    T v;\n"
      "    initial v = tagged a (tagged j 3);\n"
      "  endmodule\n"
      "  inner u();\n"
      "endmodule\n",
  };
  for (const char* design : kDesigns) {
    SCOPED_TRACE(design);
    ElabFixture f;
    ElaborateSrc(design, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "tagged union 'T' has no member named 'j'", 6,
                              "11.9"));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
  }
}

TEST(HiddenTypeInAReport, AModulesTypeParameterWithoutATypeIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(
      "module m #(type T) ();\n"
      "  if (1) begin : g\n"
      "    typedef logic [$bits(T)-1:0] T;\n"
      "    T v;\n"
      "  end\n"
      "endmodule\n"
      "module top;\n"
      "  m u ();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "type parameter 'T' of 'm' has no default type and "
                            "no override at instantiation",
                            8, "6.20.1"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(HiddenTypeInAReport, AnEnumerationsBaseThatIsAClassIsNamedAsWritten) {
  ElabFixture f;
  ElaborateSrc(
      "class T; endclass\n"
      "module top;\n"
      "  typedef enum T {A, B} T;\n"
      "  T v;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "enum base type 'T' is not an integer_atom_type or "
                            "integer_vector_type",
                            3, "6.19"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
