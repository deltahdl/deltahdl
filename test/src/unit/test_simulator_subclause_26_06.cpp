#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_scheduler.h"

using namespace delta;

namespace {

TEST(PackageExportSim, FunctionVisibleThroughExplicitReExport) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  function automatic int get_val();\n"
      "    return 42;\n"
      "  endfunction\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::get_val;\n"
      "  export p1::get_val;\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::get_val;\n"
      "  int r;\n"
      "  initial r = get_val();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 42u);
}

TEST(PackageExportSim, FunctionVisibleThroughWildcardReExport) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  function automatic int get_val();\n"
      "    return 7;\n"
      "  endfunction\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::*;\n"
      "  export p1::*;\n"
      "  function automatic int seen(); return get_val(); endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::get_val;\n"
      "  int r;\n"
      "  initial r = get_val();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 7u);
}

TEST(PackageExportSim, FunctionVisibleThroughStarStarExport) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  function automatic int get_val();\n"
      "    return 99;\n"
      "  endfunction\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::*;\n"
      "  export *::*;\n"
      "  function automatic int seen(); return get_val(); endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::get_val;\n"
      "  int r;\n"
      "  initial r = get_val();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 99u);
}

TEST(PackageExportSim, FunctionVisibleThroughReExportChain) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  function automatic int get_val();\n"
      "    return 13;\n"
      "  endfunction\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::get_val;\n"
      "  export p1::get_val;\n"
      "endpackage\n"
      "package p3;\n"
      "  import p2::get_val;\n"
      "  export p2::get_val;\n"
      "endpackage\n"
      "module t;\n"
      "  import p3::get_val;\n"
      "  int r;\n"
      "  initial r = get_val();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 13u);
}

TEST(PackageExportSim, MultipleFunctionsExportedViaStarStarResolve) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  function automatic int first();\n"
      "    return 11;\n"
      "  endfunction\n"
      "  function automatic int second();\n"
      "    return 22;\n"
      "  endfunction\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::*;\n"
      "  export *::*;\n"
      "  function automatic int seen(); return first() + second(); "
      "endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::*;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = first();\n"
      "    b = second();\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 11u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 22u);
}

TEST(PackageExportSim, WildcardExportConsumedByWildcardImport) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  function automatic int get_val();\n"
      "    return 55;\n"
      "  endfunction\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::*;\n"
      "  export p1::*;\n"
      "  function automatic int seen(); return get_val(); endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::*;\n"
      "  int r;\n"
      "  initial r = get_val();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 55u);
}

TEST(PackageExportSim, SpecificExportConsumedByWildcardImport) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  function automatic int get_val();\n"
      "    return 66;\n"
      "  endfunction\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::get_val;\n"
      "  export p1::get_val;\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::*;\n"
      "  int r;\n"
      "  initial r = get_val();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 66u);
}

TEST(PackageExportSim, WildcardImportedNameSpecificallyExportedIsUsable) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  function automatic int get_val();\n"
      "    return 77;\n"
      "  endfunction\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::*;\n"
      "  export p1::get_val;\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::get_val;\n"
      "  int r;\n"
      "  initial r = get_val();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 77u);
}

TEST(PackageExportSim, LocalparamValueSpecificallyReExported) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  localparam int k = 21;\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::k;\n"
      "  export p1::k;\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::k;\n"
      "  int r;\n"
      "  initial r = k;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 21u);
}

TEST(PackageExportSim, VariableValueReExportedThroughWildcards) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  int g = 30;\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::*;\n"
      "  export p1::*;\n"
      "  int seen = g;\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::*;\n"
      "  int r;\n"
      "  initial r = g;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 30u);
}

TEST(PackageExportSim, MultipleExportedPathsToSameDeclarationDoNotConflict) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1;\n"
      "  function automatic int get_val();\n"
      "    return 88;\n"
      "  endfunction\n"
      "endpackage\n"
      "package p2;\n"
      "  import p1::get_val;\n"
      "  export p1::get_val;\n"
      "endpackage\n"
      "package p4;\n"
      "  import p1::get_val;\n"
      "  export p1::get_val;\n"
      "endpackage\n"
      "module t;\n"
      "  import p2::*;\n"
      "  import p4::*;\n"
      "  int r;\n"
      "  initial r = get_val();\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 88u);
}

static uint64_t ExportedArrayRead(const std::string& top) {
  return RunAndGet(
      "package p;\n"
      "  int a[2] = '{1, 2};\n"
      "  function int f();\n"
      "    return a[0];\n"
      "  endfunction\n"
      "endpackage\n"
      "package q;\n"
      "  import p::*;\n"
      "  export p::*;\n"
      "  int seen = a[0];\n"
      "endpackage\n" +
          top,
      "y");
}

TEST(PackageExportSim, ExportedInitializedFixedSizeArrayReadThroughExporter) {
  EXPECT_EQ(ExportedArrayRead("module top;\n"
                              "  int y;\n"
                              "  initial y = q::a[1] * 10 + q::a[0];\n"
                              "endmodule\n"),
            21u);
}

TEST(PackageExportSim, WriteThroughExporterReachesTheDeclaringPackagesElement) {
  EXPECT_EQ(ExportedArrayRead("module top;\n"
                              "  int y;\n"
                              "  initial begin\n"
                              "    q::a[0] = 9;\n"
                              "    y = p::f();\n"
                              "  end\n"
                              "endmodule\n"),
            9u);
}

TEST(PackageExportSim, WildcardExportHandsOnOnlyTheExplicitImport) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p1; int x = 1; int y = 10; endpackage\n"
                       "package p0; int w = 4; endpackage\n"
                       "package p2;\n"
                       "  import p0::w;\n"
                       "  import p1::x;\n"
                       "  export p1::*;\n"
                       "endpackage\n"
                       "package p7; int y = 70; endpackage\n"
                       "module top;\n"
                       "  import p2::*;\n"
                       "  import p7::*;\n"
                       "  initial $display(\"x=%0d y=%0d\", x, y);\n"
                       "endmodule\n",
                       f),
            "x=1 y=70\n");
}

TEST(PackageExportSim, StarExportHandsOnOnlyTheExplicitImport) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p7; int y = 1; int z = 70; endpackage\n"
                       "package p8;\n"
                       "  export *::*;\n"
                       "  import p7::y;\n"
                       "endpackage\n"
                       "package p9; int z = 90; endpackage\n"
                       "module top;\n"
                       "  import p8::*;\n"
                       "  import p9::*;\n"
                       "  initial $display(\"y=%0d z=%0d\", y, z);\n"
                       "endmodule\n",
                       f),
            "y=1 z=90\n");
}

TEST(PackageExportSim, WildcardExportHandsOnOnlyReferencedCandidates) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p1; int x = 1; int y = 10; endpackage\n"
                       "package p4;\n"
                       "  import p1::*;\n"
                       "  export p1::*;\n"
                       "  int q = x;\n"
                       "endpackage\n"
                       "package p7; int y = 70; endpackage\n"
                       "module top;\n"
                       "  import p4::*;\n"
                       "  import p7::*;\n"
                       "  initial $display(\"x=%0d y=%0d\", x, y);\n"
                       "endmodule\n",
                       f),
            "x=1 y=70\n");
}

TEST(PackageExportSim, StarExportHandsOnOnlyReferencedCandidates) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p1;\n"
                       "  int y = 10;\n"
                       "  function int f(); return 5; endfunction\n"
                       "endpackage\n"
                       "package p4;\n"
                       "  import p1::*;\n"
                       "  export *::*;\n"
                       "  int q = f();\n"
                       "endpackage\n"
                       "package p7; int y = 70; endpackage\n"
                       "module top;\n"
                       "  import p4::*;\n"
                       "  import p7::*;\n"
                       "  initial $display(\"f=%0d y=%0d\", f(), y);\n"
                       "endmodule\n",
                       f),
            "f=5 y=70\n");
}

TEST(PackageExportSim, TwoExportsOfOneDeclarationThroughDifferentPackages) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1; int x = 6; endpackage\n"
      "package p4; import p1::*; export p1::*; int y = x; endpackage\n"
      "package p5; import p4::*; import p1::*; export p1::x; export p4::x; "
      "endpackage\n"
      "module t; import p5::*; int r; initial r = x; endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 6u);
}

TEST(PackageExportSim, AWildcardExportBeforeItsExplicitImportHandsItOn) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1; int x = 6; int y = 9; endpackage\n"
      "package p2; export p1::*; import p1::x; endpackage\n"
      "module t; import p2::*; int r; initial r = x; endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 6u);
}

TEST(PackageExportSim, StarExportHandsOnAnImportFromEachPackage) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1; int x = 6; endpackage\n"
      "package p7; int y = 9; endpackage\n"
      "package p8; export *::*; import p7::y; import p1::x; endpackage\n"
      "module t; import p8::*; int a, b; initial begin a = x; b = y; end "
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 6u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 9u);
}

TEST(PackageExportSim, ALocalDeclarationAfterAWildcardExportIsHandedOn) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1; int x = 6; endpackage\n"
      "package p2; import p1::*; export p1::*; int x = 4; endpackage\n"
      "module t; import p2::*; int r; initial r = x; endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("r")->value.ToUint64(), 4u);
}

TEST(PackageExportSim, AReExportOfAPathToADirectlyImportedName) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "package p1; int x = 6, y = 9; endpackage\n"
      "package p2; import p1::x; export p1::*; endpackage\n"
      "package p3; import p1::*; import p2::*; export p2::*; int q = x; "
      "endpackage\n"
      "module t; import p3::*; int a, b; initial begin a = x; b = q; end "
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.FindVariable("a")->value.ToUint64(), 6u);
  EXPECT_EQ(f.ctx.FindVariable("b")->value.ToUint64(), 6u);
  SimFixture g;
  ElaborateSrc(
      "package p1; int x = 6, y = 9; endpackage\n"
      "package p2; import p1::x; export p1::*; endpackage\n"
      "package p3; import p1::*; import p2::*; export p2::*; int q = x; "
      "endpackage\n"
      "module t; import p3::*;\n"
      "  int b = y;\n"
      "endmodule\n",
      g);
  EXPECT_TRUE(ReportedError(g.diag.Diagnostics(),
                            "reference to unresolved identifier 'y'", 5,
                            "23.9"));
}

constexpr std::string_view kOrigin =
    "package a; parameter int A = 5; parameter int N = 7; endpackage\n";

constexpr const char* kExporters[] = {
    "package b; import a::*; export a::*; parameter int B = A; endpackage\n",
    "package b; import a::A; export a::A; endpackage\n",
    "package b; import a::*; export a::A; endpackage\n",
    "package b; import a::*; export *::*; parameter int B = A; endpackage\n",
    "package b; export *::*; import a::A; endpackage\n",
    ("package k; import a::A; export a::A; endpackage\n"
     "package b; import k::A; export k::A; endpackage\n")};

TEST(PackageExportSim, AnExportedParameterIsAConstant) {
  struct Reading {
    std::string_view import;
    std::string_view name;
  };
  for (std::string_view exporter : kExporters) {
    for (const Reading& reading :
         std::initializer_list<Reading>{{.import = "import b::*;", .name = "A"},
                                        {.import = "import b::A;", .name = "A"},
                                        {.import = "", .name = "b::A"}}) {
      const std::string kSrc = std::format(
          "{0}{1}"
          "package q; {2} parameter int Z = {3} + 1; endpackage\n"
          "module t;\n"
          "  {2}\n"
          "  localparam int P = {3};\n"
          "  logic [{3}:0] w;\n"
          "  initial $display(\"%0d %0d %0d\", P, $bits(w), q::Z);\n"
          "endmodule\n",
          kOrigin, exporter, reading.import, reading.name);
      SCOPED_TRACE(kSrc);
      SimFixture f;
      EXPECT_EQ(RunCapture(kSrc, f), "5 6 6\n");
      EXPECT_FALSE(f.has_errors);
    }
  }
}

TEST(PackageExportSim, AnExportedRealParameterKeepsItsFraction) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package a; parameter real A = 2.5; endpackage\n"
                       "package b; import a::A; export a::A; endpackage\n"
                       "module t;\n"
                       "  import b::*;\n"
                       "  localparam real P = A * 2;\n"
                       "  initial $display(\"%0.2f %0.2f\", P, b::A);\n"
                       "endmodule\n",
                       f),
            "5.00 2.50\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(PackageExportSim, AnExportLeavesTheConstantThePackageDeclaresItself) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p1; parameter int x = 2, y = 1; endpackage\n"
                       "package p4;\n"
                       "  import p1::*;\n"
                       "  export p1::*;\n"
                       "  parameter int y = x + 1;\n"
                       "  parameter int z = y;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  import p4::*;\n"
                       "  localparam int Q = x + 10 * y;\n"
                       "  initial $display(\"%0d %0d %0d\", Q, p4::y, z);\n"
                       "endmodule\n",
                       f),
            "32 3 3\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(TypedefNamedLikeAClassExportSim, AnExportHandsThePackagesTypedefOn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(class T;
endclass
package p;
  typedef int T;
endpackage
package named;
  import p::T;
  export p::T;
endpackage
package used;
  import p::*;
  export p::*;
  T w = 3;
endpackage
package all;
  import p::*;
  export *::*;
  T w = 4;
endpackage
module by_name;
  import named::T;
  T v = 300;
  initial #1 $display("%0d", v);
endmodule
module by_star;
  import used::*;
  T v = 301;
  initial #2 $display("%0d %0d", v, w);
endmodule
module by_scope;
  all::T v = 302;
  p::T u = 5;
  initial #3 $display("%0d %0d %0d", v, all::w, u);
endmodule
module top;
  by_name a ();
  by_star b ();
  by_scope c ();
endmodule
)",
                       f),
            "300\n301 3\n302 4 5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(TypedefNamedLikeAClassExportSim, AConstantAPackageExportsKeepsItsName) {
  SimFixture f;
  EXPECT_EQ(RunCapture(R"(package q;
  localparam int w = 5;
  function automatic int f();
    return 3;
  endfunction
endpackage
package t;
  import q::w;
  import q::f;
  export q::w;
  export q::f;
endpackage
module other;
  typedef int w;
  typedef int f;
endmodule
module top;
  int early = t::w;
  int called = t::f();
  typedef int t;
  t late = 7;
  initial $display("%0d %0d %0d", early, late, called);
endmodule
package z;
  class t;
  endclass
  class w;
  endclass
  class f;
  endclass
endpackage
)",
                       f),
            "5 7 3\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
