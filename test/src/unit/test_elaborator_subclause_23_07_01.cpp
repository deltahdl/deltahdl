#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "helpers_std_object_paths.h"

namespace {

TEST(ScopeResolutionPrefixElaboration, PackagePrefixResolvesDownward) {
  EXPECT_TRUE(
      ElabOk("package pkg;\n"
             "  typedef logic [7:0] byte_t;\n"
             "endpackage\n"
             "module t;\n"
             "  pkg::byte_t x;\n"
             "endmodule\n"));
}

TEST(ScopeResolutionPrefixElaboration, ClassPrefixResolvesDownward) {
  EXPECT_TRUE(
      ElabOk("class C;\n"
             "  typedef int my_type;\n"
             "endclass\n"
             "module t;\n"
             "  C::my_type x;\n"
             "endmodule\n"));
}

TEST(ScopedNameMembers, DISABLED_APackagePrefixDoesNotReachTheModule) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n  int y;\nendpackage\n"
      "module t;\n  int z;\n  initial z = p::z;\nendmodule\n",
      f, "t");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to 'p::z', which package 'p' neither "
                            "declares nor exports",
                            6, "23.7.1"));
}

TEST(ScopedNameMembers, DISABLED_AClassPrefixDoesNotReachTheModule) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n  int z;\n  class C;\n    static int y;\n  endclass\n"
      "  initial z = C::z;\nendmodule\n",
      f, "t");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'C' has no member named 'z'", 6, "23.7.1"));
}

TEST(ScopedNameMembers, AMemberOfTheNamedScopeIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n  int z;\nendpackage\n"
      "module t;\n  int z;\n  class C;\n    static int z;\n  endclass\n"
      "  initial z = p::z + C::z;\nendmodule\n",
      f, "t");
  EXPECT_FALSE(f.has_errors);
}

TEST(ScopedNameMembers, AVisibleClassNameHidesAPackageOfThatName) {
  EXPECT_TRUE(
      ElabOk("package C; int p; endpackage\n"
             "package D; int p; endpackage\n"
             "class C; static int v = 5; endclass\n"
             "typedef C D;\n"
             "module t;\n"
             "  int a, b;\n"
             "  initial begin\n"
             "    a = C::v;\n"
             "    b = D::v;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ScopedNameMembers, APackagePrefixReachesTheVariablesOfATask) {
  ExpectStdObjectsJudged(
      "package p;\n  task t;\n    {statics}\n    begin : b\n"
      "      static int n;\n    end\n  endtask\nendpackage\n"
      "module top;\n  initial begin {use} end\nendmodule\n",
      "p::t.");
}

TEST(ScopedNameMembers, AScopeThePackageLacksIsReportedOnAPath) {
  const auto kDesign = [](const std::string& scope) {
    return "package p;\n  class C;\n  endclass\n  task t;\n"
           "    static weak_reference #(C) w;\n  endtask\nendpackage\n"
           "module top;\n  p::C d;\n  initial d = p::" +
           scope + ".w.get();\nendmodule\n";
  };
  EXPECT_TRUE(ElabOk(kDesign("t")));
  const std::string kSource = kDesign("nosuch");
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to 'p::nosuch', which package 'p' "
                            "neither declares nor exports",
                            LineHolding(kSource, "p::nosuch"), "26.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
