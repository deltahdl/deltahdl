#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_real_use.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct TwoIndexPlace {
  std::string_view name;
  std::string source;
  std::vector<std::string_view> arrays;
};

std::string TwoIndexUses(std::string_view array) {
  return std::string("y = ")
      .append(array)
      .append("[2][1] > 0.0;\n    y = ")
      .append(array)
      .append("[2][1][0];");
}

TEST(RealDataType,
     AThirdIndexIntoAnArrayOfARealArrayTypedefIsReportedAnywhere) {
  const TwoIndexPlace kPlaces[] = {
      {"interface",
       "interface i;\n  typedef real TR[2];\n  TR iv[3];\n  logic y;\n"
       "  initial begin\n    " +
           TwoIndexUses("iv") +
           "\n  end\nendinterface\nmodule t;\n  i u();\nendmodule\n",
       {"iv"}},
      {"program",
       "program p;\n  typedef real TR[2];\n  TR pv[3];\n  logic y;\n"
       "  initial begin\n    " +
           TwoIndexUses("pv") +
           "\n  end\nendprogram\nmodule t;\n  p u();\nendmodule\n",
       {"pv"}},
      {"generate block",
       "module t;\n  typedef real TR[2];\n  logic y;\n  if (1) begin : g\n"
       "    TR gv[3];\n    initial begin\n    " +
           TwoIndexUses("gv") + "\n    end\n  end\nendmodule\n",
       {"gv"}},
      {"compilation unit",
       "typedef real UR[2];\nUR uv[3];\nmodule t;\n  logic y;\n"
       "  initial begin\n    " +
           TwoIndexUses("uv") + "\n    " + TwoIndexUses("$unit::uv") +
           "\n  end\nendmodule\n",
       {"uv", "$unit::uv"}},
      {"typedef chain",
       "module t;\n  typedef real TR[2];\n  typedef TR TR2;\n  TR2 cv[3];\n"
       "  logic y;\n  initial begin\n    " +
           TwoIndexUses("cv") + "\n  end\nendmodule\n",
       {"cv"}},
      {"type parameter",
       "module t;\n  typedef real TR[2];\n  parameter type PT = TR;\n"
       "  PT tv[3];\n  logic y;\n  initial begin\n    " +
           TwoIndexUses("tv") + "\n  end\nendmodule\n",
       {"tv"}},
      {"overridden type parameter",
       "module m #(parameter type PT = int);\n  PT tv[3];\n  logic y;\n"
       "  initial begin\n    " +
           TwoIndexUses("tv") +
           "\n  end\nendmodule\nmodule top;\n  typedef real TR[2];\n"
           "  m #(.PT(TR)) u();\nendmodule\n",
       {"tv"}},
      {"shortreal and realtime",
       "module t;\n  typedef shortreal TS[2];\n  typedef realtime TT[2];\n"
       "  TS sv[3];\n  TT tv[3];\n  logic y;\n  initial begin\n    " +
           TwoIndexUses("sv") + "\n    " + TwoIndexUses("tv") +
           "\n  end\nendmodule\n",
       {"sv", "tv"}},
  };
  for (const TwoIndexPlace& place : kPlaces) {
    SCOPED_TRACE(place.name);
    ElabFixture f;
    ElaborateSrc(place.source, f);
    for (std::string_view array : place.arrays) {
      SCOPED_TRACE(array);
      const std::string kName(array);
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kBitSelect,
                                LineHolding(place.source, kName + "[2][1][0]"),
                                "6.12"));
      EXPECT_FALSE(ReportedError(
          f.diag.Diagnostics(), kBitSelect,
          LineHolding(place.source, "= " + kName + "[2][1] > 0.0"), "6.12"));
    }
  }
}

TEST(RealDataType,
     AThirdIndexIntoAnArrayOfARealArrayTypedefInACheckerIsReported) {
  const std::string kSrc =
      "checker c(logic clk);\n  typedef real TR[2];\n  TR kv[3];\n"
      "  logic z, w;\n  always_ff @(posedge clk) z <= kv[2][1] > 0.0;\n"
      "  always_ff @(posedge clk) w <= kv[2][1][0];\nendchecker\n"
      "module t;\n  logic clk;\n  c u(clk);\nendmodule\n";
  EXPECT_TRUE(RealUseReported(kSrc, "kv[2][1][0]", kBitSelect));
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kBitSelect,
                             LineHolding(kSrc, "kv[2][1] > 0.0"), "6.12"));
}

std::string RealPackage(std::string_view in_task, std::string_view item,
                        std::string_view use) {
  return std::string(
             "package k;\n  typedef real KR[2];\n  typedef real R;\n"
             "  typedef struct { R m; } PS;\n  KR pv[3];\n  R pr;\n  PS ps;\n"
             "  class PC;\n    KR p[3];\n  endclass\n"
             "  task automatic tk(KR a[3]);\n    logic y;\n    ")
      .append(in_task)
      .append(
          "\n  endtask\nendpackage\nmodule t;\n  logic y;\n"
          "  k::PC h = new;\n  ")
      .append(item)
      .append("\n  initial begin\n    ")
      .append(use)
      .append("\n  end\nendmodule\n");
}

TEST(RealDataType, ARealTypedThroughAPackageTypedefIsReportedWhereverReached) {
  const char* const kInTask[] = {"y = a[2][1][0];", "y = pv[2][1][0];",
                                 "@(negedge a[2][1]);", "@(negedge pv[2][1]);"};
  for (const char* use : kInTask) {
    SCOPED_TRACE(use);
    EXPECT_TRUE(RealUseReported(RealPackage(use, "", ""), use,
                                use[0] == '@' ? kEdge : kBitSelect));
  }
  const char* const kInModule[] = {
      "y = k::pv[2][1][0];",   "y = k::pr[0];",       "y = k::ps.m[0];",
      "y = h.p[2][1][0];",     "@(posedge k::pr);",   "@(negedge k::pv[2][1]);",
      "@(negedge h.p[2][1]);", "@(posedge k::ps.m);",
  };
  for (const char* use : kInModule) {
    SCOPED_TRACE(use);
    EXPECT_TRUE(RealUseReported(RealPackage("", "", use), use,
                                use[0] == '@' ? kEdge : kBitSelect));
  }
}

TEST(RealDataType, AnElementOfARealTypedThroughAPackageTypedefIsAccepted) {
  EXPECT_TRUE(ElabOk(RealPackage(
      "y = a[2][1] > 0.0 || pv[2][1] > 0.0;\n    @(a[2][1] or pv[2][1]);", "",
      "y = k::pv[2][1] > 0.0 || k::ps.m > 0.0 || h.p[2][1] > 0.0;\n"
      "    @(k::pr or k::pv[2][1] or h.p[2][1] or k::ps.m);")));
}

TEST(RealDataType,
     ARealImportedOrTypedByAScopedNameCountsItsTypedefsDimensions) {
  const char* const kItems[] = {"import k::*;", "import k::pv;", "k::KR pv[3];",
                                "typedef k::KR MR;\n  MR pv[3];"};
  for (const char* item : kItems) {
    SCOPED_TRACE(item);
    EXPECT_TRUE(RealUseReported(RealPackage("", item, "y = pv[2][1][0];"),
                                "y = pv[2][1][0];", kBitSelect));
    EXPECT_TRUE(RealUseReported(RealPackage("", item, "@(negedge pv[2][1]);"),
                                "@(negedge pv[2][1]);", kEdge));
    EXPECT_TRUE(
        ElabOk(RealPackage("", item, "y = pv[2][1] > 0.0;\n    @(pv[2][1]);")));
  }
}

TEST(RealDataType, ARealOfAnotherModulesTypedefReachedByInstanceIsReported) {
  const std::string kHead =
      "module s;\n  typedef real TR[2];\n  TR v[3];\nendmodule\n"
      "module t;\n  s u();\n  logic y;\n  initial ";
  EXPECT_TRUE(RealUseReported(kHead + "y = u.v[2][1][0];\nendmodule\n",
                              "u.v[2][1][0]", kBitSelect));
  EXPECT_TRUE(RealUseReported(kHead + "@(negedge u.v[2][1]);\nendmodule\n",
                              "@(negedge u.v[2][1])", kEdge));
  EXPECT_TRUE(ElabOk(kHead +
                     "begin\n    y = u.v[2][1] > 0.0;\n    @(u.v[2][1]);\n"
                     "  end\nendmodule\n"));
}

}  // namespace
