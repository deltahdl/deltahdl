#include <gtest/gtest.h>

#include <format>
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
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kBitSelect,
                            LineHolding(kSrc, "kv[2][1][0]"), "6.12"));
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

std::string PackageChain(std::string_view typedefs, std::string_view use) {
  return std::string("package k;\n")
      .append(typedefs)
      .append("  KR pv[3];\nendpackage\nmodule t;\n  logic y;\n  initial ")
      .append(use)
      .append("\nendmodule\n");
}

std::string LongPackageChain() {
  std::string chain = "  typedef real L0[2];\n";
  for (int i = 1; i < 70; ++i)
    chain += std::format("  typedef L{} L{};\n", i - 1, i);
  return chain + "  typedef L69 KR;\n";
}

TEST(RealDataType, AForwardDeclaredOrLongPackageTypedefChainEndsInItsReal) {
  const std::string kChains[] = {
      "  typedef KR;\n  typedef real KR[2];\n",
      "  typedef KS;\n  typedef real KS[2];\n  typedef KS KR;\n",
      LongPackageChain(),
  };
  for (const std::string& chain : kChains) {
    SCOPED_TRACE(chain.substr(0, 40));
    EXPECT_TRUE(RealUseReported(PackageChain(chain, "y = k::pv[2][1][0];"),
                                "k::pv[2][1][0]", kBitSelect));
    EXPECT_TRUE(ElabOk(PackageChain(chain, "y = k::pv[2][1] > 0.0;")));
  }
}

TEST(RealDataType, ACyclicPackageTypedefChainLeavesTheOtherUsesChecked) {
  const std::string kSrc =
      "package k;\n  typedef T1;\n  typedef T1 T2;\n  typedef T2 T1;\n"
      "  T1 cv;\nendpackage\nmodule t;\n  real r;\n  logic y;\n"
      "  initial begin\n    y = k::cv[0];\n    y = r[0];\n  end\nendmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "typedef 'T1' does not resolve to a data type",
                            LineHolding(kSrc, "typedef T2 T1"), "6.18"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kBitSelect,
                            LineHolding(kSrc, "y = r[0]"), "6.12"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kBitSelect,
                             LineHolding(kSrc, "k::cv[0]"), "6.12"));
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

constexpr std::string_view kIndexedByUr =
    "  logic [3:0] v;\n  logic [3:0] y;\n"
    "  initial y = v[UR];\n"
    "  initial y = v[UR:0];\n"
    "  initial y = v[3:UR];\n";

constexpr std::string_view kUrIndexes[] = {"v[UR];", "v[UR:0];", "v[3:UR];"};

std::string UrIndexesIn(std::string_view before, std::string_view opening,
                        std::string_view closing) {
  return std::format("{}\n{}\n{}{}\n", before, opening, kIndexedByUr, closing);
}

struct UrScope {
  std::string_view before;
  std::string_view opening;
  std::string_view closing;
};

TEST(RealDataType, AnIntegerNameOfTheModuleHidesAnOuterRealAsAnIndex) {
  const UrScope kScopes[] = {
      {"parameter real UR = 5.7;", "module t #(parameter int UR = 1);",
       "endmodule"},
      {"parameter real UR = 5.7;", "module t #(UR = 1);", "endmodule"},
      {"parameter real UR = 5.7;", "module t #(localparam int UR = 1);",
       "endmodule"},
      {"real UR = 5.7;", "module t #(parameter int UR = 1);", "endmodule"},
      {"package p; parameter real UR = 5.7; endpackage",
       "module t import p::*; #(parameter int UR = 1);", "endmodule"},
      {"parameter real UR = 5.7;", "module t;\n  parameter int UR = 1;",
       "endmodule"},
      {"parameter real UR = 5.7;", "module t (input var int UR);", "endmodule"},
      {"parameter real UR = 5.7;", "module t (input logic [1:0] UR);",
       "endmodule"},
      {"parameter real UR = 5.7;", "module t (UR);\n  input [1:0] UR;",
       "endmodule"},
      {"parameter real UR = 5.7;",
       "module t;\n  if (1) begin : g\n  localparam int UR = 1;",
       "  end\nendmodule"}};
  for (const UrScope& scope : kScopes) {
    const std::string kSrc =
        UrIndexesIn(scope.before, scope.opening, scope.closing);
    EXPECT_TRUE(ElabOk(kSrc)) << kSrc;
  }
}

TEST(RealDataType, ARealNameOfTheModuleHidesAnOuterIntegerAsAnIndex) {
  const UrScope kScopes[] = {
      {"parameter int UR = 1;", "module t #(parameter real UR = 5.7);",
       "endmodule"},
      {"parameter int UR = 1;", "module t #(UR = 5.7);", "endmodule"},
      {"int UR = 1;", "module t #(localparam real UR = 5.7);", "endmodule"},
      {"parameter int UR = 1;", "module t (input var real UR);", "endmodule"},
      {"",
       "module t #(parameter int UR = 1);\n  if (1) begin : g\n"
       "  localparam real UR = 5.7;",
       "  end\nendmodule"},
      {"",
       "module t #(parameter int UR = 1);\n  if (1) begin : g\n"
       "  real UR = 5.7;",
       "  end\nendmodule"},
      {"parameter real UR = 5.7;", "module t;", "endmodule"}};
  for (const UrScope& scope : kScopes) {
    const std::string kSrc =
        UrIndexesIn(scope.before, scope.opening, scope.closing);
    for (std::string_view index : kUrIndexes) {
      EXPECT_TRUE(RealUseReported(kSrc, index, kIndex)) << index << "\n"
                                                        << kSrc;
    }
  }
}

std::string ElementIndexes(std::string_view before, std::string_view opening) {
  return std::format(
      "{}{}\n"
      "  logic [3:0] v;\n  logic [3:0] y;\n"
      "  initial y = v[RA[1]];\n"
      "  initial y = v[RA[1]:0];\n"
      "  initial y = v[3:RA[1]];\n"
      "endmodule\n",
      before, opening);
}

constexpr std::string_view kElementIndexes[] = {"v[RA[1]];", "v[RA[1]:0];",
                                                "v[3:RA[1]];"};

struct ArrayConstant {
  std::string_view before;
  std::string_view opening;
};

TEST(RealDataType, AnElementOfARealConstantArrayIsReportedAsAnIndex) {
  const ArrayConstant kConstants[] = {
      {"", "module t #(parameter real RA [2] = '{1.0, 2.0}) ();"},
      {"", "module t #(localparam shortreal RA [2] = '{1.0, 2.0}) ();"},
      {"", "module t #(parameter realtime RA [2] = '{1.0, 2.0}) ();"},
      {"", "module t;\n  localparam real RA [2] = '{1.0, 2.0};"},
      {"typedef real rt [2];\n",
       "module t #(parameter rt RA = '{1.0, 2.0}) ();"},
      {"typedef real rt [2];\n",
       "module t;\n  localparam rt RA = '{1.0, 2.0};"},
      {"",
       "module t;\n  typedef real rt [2];\n  parameter rt RA = "
       "'{1.0, 2.0};"},
  };
  for (const ArrayConstant& constant : kConstants) {
    const std::string kSrc = ElementIndexes(constant.before, constant.opening);
    for (std::string_view index : kElementIndexes) {
      EXPECT_TRUE(RealUseReported(kSrc, index, kIndex)) << index << "\n"
                                                        << kSrc;
    }
  }
}

TEST(RealDataType, AnElementOfAnIntegralConstantArrayIsAcceptedAsAnIndex) {
  const ArrayConstant kConstants[] = {
      {"", "module t #(parameter int RA [2] = '{1, 2}) ();"},
      {"typedef int rt [2];\n", "module t #(parameter rt RA = '{1, 2}) ();"},
      {"typedef int rt [2];\n", "module t;\n  localparam rt RA = '{1, 2};"},
  };
  for (const ArrayConstant& constant : kConstants) {
    const std::string kSrc = ElementIndexes(constant.before, constant.opening);
    EXPECT_TRUE(ElabOk(kSrc)) << kSrc;
  }
}

}  // namespace
