#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(EmbeddedCovergroupInheritance, ExtendsBaseDefinedInBaseClassOk) {
  EXPECT_TRUE(
      ElabOk("class base; logic clk;\n"
             "  bit a;\n"
             "  covergroup g1 @(posedge clk);\n"
             "    coverpoint a;\n"
             "  endgroup\n"
             "endclass\n"
             "class derived extends base;\n"
             "  bit d;\n"
             "  covergroup extends g1;\n"
             "    coverpoint d;\n"
             "  endgroup\n"
             "endclass\n"
             "module m; endmodule\n"));
}

TEST(EmbeddedCovergroupInheritance, ExtendsBaseNotInBaseClassError) {
  ElabFixture f;
  ElaborateSrc(
      "class base;\n"
      "  bit a;\n"
      "endclass\n"
      "class derived extends base;\n"
      "  bit d;\n"
      "  covergroup extends g1;\n"
      "    coverpoint d;\n"
      "  endgroup\n"
      "endclass\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "derived covergroup cannot extend 'g1': no "
                    "covergroup of that name is defined in a base class",
                    6, "19.4.1"));
}

TEST(EmbeddedCovergroupInheritance, ExtendsWithoutBaseClassError) {
  ElabFixture f;
  ElaborateSrc(
      "class lonely;\n"
      "  bit d;\n"
      "  covergroup extends g1;\n"
      "    coverpoint d;\n"
      "  endgroup\n"
      "endclass\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "derived covergroup cannot extend 'g1': no "
                    "covergroup of that name is defined in a base class",
                    3, "19.4.1"));
}

TEST(EmbeddedCovergroupInheritance, ExtendsBaseInUnrelatedClassError) {
  ElabFixture f;
  ElaborateSrc(
      "class other; logic clk;\n"
      "  bit a;\n"
      "  covergroup g1 @(posedge clk);\n"
      "    coverpoint a;\n"
      "  endgroup\n"
      "endclass\n"
      "class base;\n"
      "  bit b;\n"
      "endclass\n"
      "class derived extends base;\n"
      "  bit d;\n"
      "  covergroup extends g1;\n"
      "    coverpoint d;\n"
      "  endgroup\n"
      "endclass\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "derived covergroup cannot extend 'g1': no "
                    "covergroup of that name is defined in a base class",
                    12, "19.4.1"));
}

TEST(EmbeddedCovergroupInheritance, ExtendsBaseInGrandparentOk) {
  EXPECT_TRUE(
      ElabOk("class gp; logic clk;\n"
             "  bit a;\n"
             "  covergroup g1 @(posedge clk);\n"
             "    coverpoint a;\n"
             "  endgroup\n"
             "endclass\n"
             "class mid extends gp;\n"
             "  bit b;\n"
             "endclass\n"
             "class leaf extends mid;\n"
             "  bit d;\n"
             "  covergroup extends g1;\n"
             "    coverpoint d;\n"
             "  endgroup\n"
             "endclass\n"
             "module m; endmodule\n"));
}

TEST(EmbeddedCovergroupInheritance, ExtendsChainAcrossMultipleClassesOk) {
  EXPECT_TRUE(
      ElabOk("class a; logic clk;\n"
             "  bit x;\n"
             "  covergroup g1 @(posedge clk);\n"
             "    coverpoint x;\n"
             "  endgroup\n"
             "endclass\n"
             "class b extends a;\n"
             "  bit y;\n"
             "  covergroup extends g1;\n"
             "    coverpoint y;\n"
             "  endgroup\n"
             "endclass\n"
             "class c extends b;\n"
             "  bit z;\n"
             "  covergroup extends g1;\n"
             "    coverpoint z;\n"
             "  endgroup\n"
             "endclass\n"
             "module m; endmodule\n"));
}

TEST(EmbeddedCovergroupInheritance,
     ADerivedCrossNamesTheBasesCoverpointLabels) {
  EXPECT_TRUE(ElabOk(
      "class base;\n"
      "  bit a, b;\n"
      "  covergroup g1;\n"
      "    ca: coverpoint a;\n"
      "    cb: coverpoint b;\n"
      "    x: cross ca, cb;\n"
      "  endgroup\n"
      "endclass\n"
      "class derived extends base;\n"
      "  covergroup extends g1;\n"
      "    x: cross ca, cb { ignore_bins one = binsof(ca) intersect {1}; }\n"
      "  endgroup : g1\n"
      "endclass\n"
      "module m; endmodule\n"));
}

TEST(EmbeddedCovergroupInheritance, ADerivedCrossOfAnUnknownNameIsRefused) {
  ElabFixture f;
  ElaborateSrc(
      "class base;\n"
      "  bit a;\n"
      "  covergroup g1;\n"
      "    ca: coverpoint a;\n"
      "  endgroup\n"
      "endclass\n"
      "class derived extends base;\n"
      "  covergroup extends g1;\n"
      "    x: cross ca, zz;\n"
      "  endgroup : g1\n"
      "endclass\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cross item 'zz' is neither a coverpoint of "
                            "covergroup 'g1' nor a variable",
                            9, "19.6"));
}

const char* const kNoBase =
    "derived covergroup cannot extend 'g': no covergroup of that name is "
    "defined in a base class";

TEST(EmbeddedCovergroupInheritance, ACovergroupOfTheEnclosingClassIsNoBase) {
  ElabFixture f;
  ElaborateSrc(
      "class b; endclass\n"
      "class d extends b;\n"
      "  bit x;\n"
      "  covergroup g; coverpoint x; endgroup\n"
      "  covergroup extends g; coverpoint x; endgroup\n"
      "endclass\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoBase, 5, "19.4.1"));
}

TEST(EmbeddedCovergroupInheritance, ABaseVariableOfTheNameIsNoBase) {
  ElabFixture f;
  ElaborateSrc(
      "class b; int g; endclass\n"
      "class d extends b;\n"
      "  bit x;\n"
      "  covergroup extends g; coverpoint x; endgroup\n"
      "endclass\n"
      "module m; endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoBase, 4, "19.4.1"));
}

std::string ScopedClasses(const char* keyword, const char* base_body) {
  return std::string(keyword) +
         " q;\n"
         "  class b; " +
         base_body +
         " endclass\n"
         "  class d extends b;\n"
         "    bit x;\n"
         "    covergroup extends g; coverpoint x; endgroup\n"
         "  endclass\n"
         "end" +
         keyword +
         "\n"
         "module top; endmodule\n";
}

TEST(EmbeddedCovergroupInheritance,
     DISABLED_ExtendingANameNoBaseDefinesIsErrorInAPackageOrModule) {
  for (const char* keyword : {"package", "module"}) {
    ElabFixture f;
    ElaborateSrc(ScopedClasses(keyword, ""), f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoBase, 5, "19.4.1"))
        << keyword;
  }
}

TEST(EmbeddedCovergroupInheritance, ExtendingABaseCovergroupInAPackageIsOk) {
  ElabFixture f;
  ElaborateSrc(ScopedClasses("package",
                             "bit y; covergroup g; coverpoint y; endgroup "
                             "function new(); g = new; endfunction"),
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

}  // namespace
