#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "builders_ast.h"
#include "common/types.h"
#include "fixture_simulator.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

using namespace delta;

namespace {

TEST(UtilitySystemTaskTest, BitsResultIsInteger) {
  SimFixture f;
  auto* var = f.ctx.CreateVariable("v", 7);
  var->value = MakeLogic4VecVal(f.arena, 7, 0);
  auto* expr = MakeSysCall(f.arena, "$bits", {MakeId(f.arena, "v")});
  auto result = EvalExpr(expr, f.ctx, f.arena);
  EXPECT_EQ(result.width, 32u);
  EXPECT_EQ(result.ToUint64(), 7u);
}

TEST(PrimarySim, BitsOfCurrentlyEmptyQueueReturnsZero) {
  SimFixture f;
  auto* n = RunAndFindVar(
      "module t;\n"
      "  int q[$];\n"
      "  int n;\n"
      "  initial n = $bits(q);\n"
      "endmodule\n",
      f, "n");
  ASSERT_NE(n, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 0u);
}

TEST(PrimarySim, BitsOfNonEmptyQueueReportsLiveBitStreamSize) {
  SimFixture f;
  auto* n = RunAndFindVar(
      "module t;\n"
      "  int q[$] = '{10, 20, 30};\n"
      "  int n;\n"
      "  initial n = $bits(q);\n"
      "endmodule\n",
      f, "n");
  ASSERT_NE(n, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 96u);
}

TEST(PrimarySim, BitsOf4StateVectorEqualsDeclaredWidth) {
  SimFixture f;
  auto* n = RunAndFindVar(
      "module t;\n"
      "  logic [31:0] v;\n"
      "  int n;\n"
      "  initial begin\n"
      "    v = 32'bx;\n"
      "    n = $bits(v);\n"
      "  end\n"
      "endmodule\n",
      f, "n");
  ASSERT_NE(n, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 32u);
}

TEST(PrimarySim, BitsOfPackedStructTypedefMatchesMemberSum) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  typedef struct packed { logic valid; bit [8:1] data; } MyType;\n"
      "  int w_type;\n"
      "  int w_var;\n"
      "  MyType m;\n"
      "  initial begin\n"
      "    w_type = $bits(MyType);\n"
      "    w_var = $bits(m);\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* w_type = f.ctx.FindVariable("w_type");
  auto* w_var = f.ctx.FindVariable("w_var");
  ASSERT_NE(w_type, nullptr);
  ASSERT_NE(w_var, nullptr);
  EXPECT_EQ(w_type->value.ToUint64(), 9u);
  EXPECT_EQ(w_var->value.ToUint64(), 9u);
}

TEST(PrimarySim, BitsOfRangedDataTypeArg) {
  SimFixture f;
  auto* n = RunAndFindVar(
      "module t;\n"
      "  int n;\n"
      "  initial n = $bits(logic [7:0]);\n"
      "endmodule\n",
      f, "n");
  ASSERT_NE(n, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 8u);
}

TEST(PrimarySim, BitsOfDynamicArrayFromNewReportsLiveBitStreamSize) {
  SimFixture f;
  auto* n = RunAndFindVar(
      "module t;\n"
      "  int d[] = new[3];\n"
      "  int n;\n"
      "  initial n = $bits(d);\n"
      "endmodule\n",
      f, "n");
  ASSERT_NE(n, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 96u);
}

TEST(PrimarySim, BitsResultUsableAsLocalparamValue) {
  SimFixture f;
  auto* n = RunAndFindVar(
      "module t;\n"
      "  localparam int W = $bits(16'h0);\n"
      "  logic [W-1:0] v;\n"
      "  int n;\n"
      "  initial n = $bits(v);\n"
      "endmodule\n",
      f, "n");
  ASSERT_NE(n, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 16u);
}

TEST(PrimarySim, BitsOfAModuleLocalClassScopedTypedefVariable) {
  SimFixture f;
  auto* n = RunAndFindVar(
      "module t;\n"
      "  class Cfg;\n"
      "    typedef byte my_type;\n"
      "  endclass\n"
      "  Cfg::my_type v;\n"
      "  int n;\n"
      "  initial n = $bits(v);\n"
      "endmodule\n",
      f, "n");
  ASSERT_NE(n, nullptr);
  EXPECT_EQ(n->value.ToUint64(), 8u);
}

TEST(PrimarySim, BitsOfFixedSizeUnpackedArraysCountEveryElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [7:0] m [0:1];\n"
                       "  wire [7:0] w [0:1];\n"
                       "  logic [7:0] md [2][3];\n"
                       "  int a [4];\n"
                       "  initial $display(\"%0d %0d %0d %0d %0d\", $bits(m), "
                       "$bits(w), $bits(md), $bits(md[1]), $bits(a));\n"
                       "endmodule\n",
                       f),
            "16 16 48 24 128\n");
}

TEST(PrimarySim, BitsOfHierarchicallyNamedArraysCountEveryElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module sub;\n"
                       "  logic [7:0] mem[2:5];\n"
                       "  logic [3:0] m2[2][3];\n"
                       "  int q[$] = '{1, 2, 3};\n"
                       "endmodule\n"
                       "module t;\n"
                       "  sub u();\n"
                       "  initial $display(\"%0d %0d %0d %0d\", $bits(u.mem), "
                       "$bits(u.m2), $bits(u.m2[1]), $bits(u.q));\n"
                       "endmodule\n",
                       f),
            "32 24 12 96\n");
}

TEST(PrimarySim, BitsOfClassArrayPropertiesCountEveryElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    logic [7:0] data[1:3];\n"
                       "    int d[];\n"
                       "    function int own; return $bits(data); endfunction\n"
                       "  endclass\n"
                       "  C m = new;\n"
                       "  initial begin\n"
                       "    m.d = new[2];\n"
                       "    $display(\"%0d %0d %0d\", $bits(m.data), m.own(), "
                       "$bits(m.d));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "24 24 64\n");
}

TEST(PrimarySim, BitsOfAClassPropertyOfSeveralDimensionsCountsEveryElement) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int g [2][3];\n"
                       "  endclass\n"
                       "  C m = new;\n"
                       "  initial $display(\"%0d %0d\", $bits(m.g), "
                       "$bits(m.g[1]));\n"
                       "endmodule\n",
                       f),
            "192 96\n");
}

TEST(PrimarySim, BitsOfAClassArrayPropertyThroughANullHandleIsItsDeclaredSize) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    int arr [4];\n"
                       "    int g [2][3];\n"
                       "  endclass\n"
                       "  C h;\n"
                       "  initial $display(\"%0d %0d\", $bits(h.arr), "
                       "$bits(h.g));\n"
                       "endmodule\n",
                       f),
            "128 192\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(PrimarySim, BitsOfClassAndPackageScopedTypedefs) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef shortint T;\n"
                       "endpackage\n"
                       "module t;\n"
                       "  class C;\n"
                       "    typedef byte T;\n"
                       "    class N;\n"
                       "      typedef bit [3:0] T;\n"
                       "    endclass\n"
                       "  endclass\n"
                       "  typedef C::T U;\n"
                       "  C::T x;\n"
                       "  initial $display(\"%0d %0d %0d %0d %0d\", $bits(x), "
                       "$bits(U), $bits(C::T), $bits(p::T), $bits(C::N::T));\n"
                       "endmodule\n",
                       f),
            "8 8 8 16 4\n");
}

TEST(PrimarySim, BitsOfABlocksTypedefOfAPackageType) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [3:0] nib_t;\n"
                       "endpackage\n"
                       "module m;\n"
                       "  initial begin\n"
                       "    typedef p::nib_t lt;\n"
                       "    typedef p::nib_t la [3];\n"
                       "    $display(\"%0d %0d\", $bits(lt), $bits(la));\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "4 12\n");
}

TEST(PrimarySim, BitsOfAClassTypedefCountsEveryLinksUnpackedDimensions) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p; typedef int parr_t [2]; endpackage\n"
                 "module t;\n"
                 "  typedef int row_t [3];\n"
                 "  typedef row_t marr_t [2];\n"
                 "  class B; typedef int b_t [2]; endclass\n"
                 "  class O extends B;\n"
                 "    typedef int pair_t [2];\n"
                 "    typedef pair_t alias_t;\n"
                 "    typedef pair_t quad_t [3];\n"
                 "    typedef p::parr_t palias_t;\n"
                 "    typedef marr_t malias_t;\n"
                 "    typedef b_t balias_t;\n"
                 "    class I;\n"
                 "      typedef pair_t inner_t;\n"
                 "      static function void show();\n"
                 "        $display(\"%0d %0d\", $bits(pair_t), "
                 "$bits(inner_t));\n"
                 "      endfunction\n"
                 "    endclass\n"
                 "    static function void show();\n"
                 "      $display(\"%0d %0d %0d %0d %0d\", $bits(alias_t), "
                 "$bits(quad_t),\n"
                 "               $bits(palias_t), $bits(malias_t), "
                 "$bits(balias_t));\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  class Q #(type T = byte);\n"
                 "    typedef T arr_t [2];\n"
                 "    static function int w(); return $bits(arr_t); "
                 "endfunction\n"
                 "  endclass\n"
                 "  initial begin\n"
                 "    O::show(); O::I::show(); $display(\"%0d\", Q#()::w());\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "64 192 64 192 64\n64 64\n16\n");
}

TEST(PrimarySim, BitsOfAClassTypedefOfAUnitOrImportedArrayTypedefCountsIt) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  typedef byte pr_t [3];\n"
                 "endpackage\n"
                 "typedef int cu_t [2];\n"
                 "module t;\n"
                 "  import p::*;\n"
                 "  class O;\n"
                 "    typedef cu_t ua_t;\n"
                 "    typedef pr_t ia_t [2];\n"
                 "    static function void show();\n"
                 "      $display(\"%0d %0d\", $bits(ua_t), $bits(ia_t));\n"
                 "    endfunction\n"
                 "  endclass\n"
                 "  initial O::show();\n"
                 "endmodule\n",
                 f),
      "64 48\n");
}

TEST(PrimarySim, BitsOfAnUnpackedArrayTypedefName) {
  SimFixture f;
  std::string out = RunCapture(
      "module t;\n"
      "  typedef bit Bits [36:1];\n"
      "  typedef bit B8 [8:1];\n"
      "  typedef byte M [2][3];\n"
      "  typedef Bits BB [2];\n"
      "  Bits b;\n"
      "  initial $display(\"%0d %0d %0d %0d %0d\", $bits(Bits), $bits(b),\n"
      "                   $bits(B8), $bits(M), $bits(BB));\n"
      "endmodule\n",
      f);
  EXPECT_EQ(out, "36 36 8 48 72\n");
}

TEST(BitsSim, ATypeNameAtRunTimeIsItsWidth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module top;\n"
                       "  parameter W = 10;\n"
                       "  typedef logic [W-1:0] word_t;\n"
                       "  word_t arr[3];\n"
                       "  initial $display(\"%0d %0d %0d %0d\", $bits(word_t), "
                       "$bits(arr), $bits(int), $bits(byte));\n"
                       "endmodule\n",
                       f),
            "10 30 32 8\n");
}

TEST(BitsSim, ACallIsSizedWithoutBeingMade) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int calls = 0;\n"
                       "  function int f();\n"
                       "    calls++;\n"
                       "    return 5;\n"
                       "  endfunction\n"
                       "  function logic [11:0] g();\n"
                       "    calls++;\n"
                       "    return 0;\n"
                       "  endfunction\n"
                       "  initial $display(\"%0d %0d %0d\", $bits(f()), "
                       "$bits(g()), calls);\n"
                       "endmodule\n",
                       f),
            "32 12 0\n");
}

TEST(BitsSim, AUserSystemFunctionIsSizedWithoutItsCalltfRunning) {
  static int calls = 0;
  calls = 0;
  VpiContext vpi;
  const VpiContextInstallation kInstalled(vpi);
  s_vpi_systf_data data = {};
  data.type = vpiSysFunc;
  data.sysfunctype = vpiSizedFunc;
  data.tfname = VpiText("$user_f");
  data.calltf = [](PLI_BYTE8*) -> PLI_INT32 {
    ++calls;
    return 0;
  };
  data.sizetf = [](PLI_BYTE8*) -> PLI_INT32 { return 16; };
  ASSERT_NE(vpi_register_systf(&data), nullptr);
  SimFixture f;
  const std::string kOut = RunCapture(
      "module t;\n"
      "  initial $display(\"%0d\", $bits($user_f()));\n"
      "endmodule\n",
      f);
  EXPECT_EQ(kOut, "16\n");
  EXPECT_EQ(calls, 0);
}

std::string RunBits(const std::string& src) {
  SimFixture f;
  return RunCapture(src, f);
}

TEST(BitsSim, AnEmptyDynamicArrayAndAnUnsetStringAreZeroBits) {
  EXPECT_EQ(RunBits("module t;\n"
                    "  int d[];\n"
                    "  string s;\n"
                    "  initial begin\n"
                    "    $display(\"%0d %0d\", $bits(d), $bits(s));\n"
                    "    d = new[2];\n"
                    "    s = \"ab\";\n"
                    "    $display(\"%0d %0d\", $bits(d), $bits(s));\n"
                    "  end\n"
                    "endmodule\n"),
            "0 0\n64 16\n");
}

TEST(BitsSim, DISABLED_AnEmptyAssociativeArrayAndAnEmptyStringAreZeroBits) {
  EXPECT_EQ(RunBits("module t;\n"
                    "  int aa[int];\n"
                    "  string e = \"\";\n"
                    "  initial begin\n"
                    "    $display(\"%0d %0d\", $bits(aa), $bits(e));\n"
                    "    aa[5] = 1;\n"
                    "    e = \"abc\";\n"
                    "    $display(\"%0d %0d\", $bits(aa), $bits(e));\n"
                    "  end\n"
                    "endmodule\n"),
            "0 0\n32 24\n");
}

TEST(BitsSim, DISABLED_ATypedefSizedByBitsOfAnUnpackedStructHoldsItsBits) {
  EXPECT_EQ(
      RunBits("module t;\n"
              "  typedef struct {\n"
              "    logic valid;\n"
              "    bit [8:1] data;\n"
              "  } MyType;\n"
              "  typedef bit [$bits(MyType):1] MyBits;\n"
              "  typedef bit [$bits(MyType) - 1 : 0] MyLow;\n"
              "  MyType m;\n"
              "  MyBits b;\n"
              "  initial begin\n"
              "    m.valid = 1;\n"
              "    m.data = 8'hA5;\n"
              "    b = MyBits'(m);\n"
              "    $display(\"%0d %0d %0d %0d %h\", $bits(MyType), $bits(m),\n"
              "      $bits(MyBits), $bits(MyLow), b);\n"
              "  end\n"
              "endmodule\n"),
      "9 9 9 9 1a5\n");
}

TEST(BitsSim, DISABLED_APackageArrayNamedThroughItsPackageCountsEveryElement) {
  EXPECT_EQ(
      RunBits("package pk;\n"
              "  int pa[4];\n"
              "  byte pm[2][3];\n"
              "endpackage\n"
              "module t;\n"
              "  initial $display(\"%0d %0d\", $bits(pk::pa), $bits(pk::pm));\n"
              "endmodule\n"),
      "128 48\n");
}

TEST(BitsSim, APackageArrayTypeNamedThroughItsPackageCountsEveryElement) {
  EXPECT_EQ(
      RunBits("package pk;\n"
              "  typedef int row_t [3];\n"
              "  typedef row_t grid_t;\n"
              "  typedef row_t mat_t [2];\n"
              "endpackage\n"
              "package p2;\n"
              "  typedef pk::row_t prow_t [2];\n"
              "endpackage\n"
              "module t;\n"
              "  initial $display(\"%0d %0d %0d %0d\", $bits(pk::row_t),\n"
              "    $bits(pk::grid_t), $bits(pk::mat_t), $bits(p2::prow_t));\n"
              "endmodule\n"),
      "96 96 192 192\n");
}

TEST(BitsSim, DISABLED_TheResultIsASignedFourStateInteger) {
  EXPECT_EQ(RunBits("module t;\n"
                    "  logic [31:0] v;\n"
                    "  initial $display(\"%0d %s\", $bits(v) - 33,\n"
                    "    $typename($bits(v)));\n"
                    "endmodule\n"),
            "-1 integer\n");
}

TEST(BitsSim, AnImportedArrayTypeCountsEveryElementThroughEveryName) {
  EXPECT_EQ(
      RunBits("package p;\n"
              "  typedef byte pr_t [3];\n"
              "  typedef pr_t pg_t [2];\n"
              "  typedef pr_t same_t;\n"
              "endpackage\n"
              "package q;\n"
              "  import p::pr_t;\n"
              "  typedef pr_t qr_t [4];\n"
              "endpackage\n"
              "module t;\n"
              "  import p::*;\n"
              "  import q::qr_t;\n"
              "  typedef pr_t mr_t [2];\n"
              "  typedef p::pr_t ms_t [5];\n"
              "  typedef pr_t mn_t;\n"
              "  initial $display(\"%0d %0d %0d %0d %0d %0d %0d\",\n"
              "    $bits(pr_t), $bits(pg_t), $bits(same_t), $bits(qr_t),\n"
              "    $bits(mr_t), $bits(ms_t), $bits(mn_t));\n"
              "endmodule\n"),
      "24 48 24 96 48 120 24\n");
}

TEST(BitsSim, APackageArrayTypeIsSizedByThePackagesOwnConstant) {
  EXPECT_EQ(RunBits("package p;\n"
                    "  localparam int N = 3;\n"
                    "  typedef byte pr_t [N];\n"
                    "endpackage\n"
                    "module t;\n"
                    "  import p::pr_t;\n"
                    "  localparam int N = 7;\n"
                    "  initial begin : b\n"
                    "    automatic int N = 5;\n"
                    "    $display(\"%0d %0d\", $bits(pr_t), $bits(p::pr_t));\n"
                    "  end\n"
                    "endmodule\n"),
            "24 24\n");
}

TEST(BitsSim, AUnitTypeIsSizedByTheUnitsOwnConstant) {
  EXPECT_EQ(RunBits("parameter V = 6;\n"
                    "typedef byte u_t [V];\n"
                    "typedef u_t w_t;\n"
                    "typedef logic [V-1:0] v_t;\n"
                    "module t;\n"
                    "  localparam V = 2;\n"
                    "  typedef u_t m_t [3];\n"
                    "  typedef v_t x_t [2];\n"
                    "  initial $display(\"%0d %0d %0d %0d %0d\", $bits(u_t),\n"
                    "    $bits(w_t), $bits(v_t), $bits(m_t), $bits(x_t));\n"
                    "endmodule\n"),
            "48 48 6 144 12\n");
}

TEST(BitsSim, ANewNameForAModuleArrayTypeCountsEveryElement) {
  EXPECT_EQ(RunBits("module t;\n"
                    "  typedef int row_t [3];\n"
                    "  typedef row_t grid_t;\n"
                    "  typedef grid_t again_t;\n"
                    "  typedef again_t pair_t [2];\n"
                    "  initial $display(\"%0d %0d %0d\", $bits(grid_t),\n"
                    "    $bits(again_t), $bits(pair_t));\n"
                    "endmodule\n"),
            "96 96 192\n");
}

TEST(BitsSim, AModuleTypeNamedAsTheUnitTypeItStandsForCountsThatType) {
  EXPECT_EQ(RunBits("typedef logic [3:0] w_t;\n"
                    "typedef byte a_t [3];\n"
                    "module t;\n"
                    "  typedef w_t [1:0] w_t;\n"
                    "  typedef a_t a_t [2];\n"
                    "  initial $display(\"%0d %0d\", $bits(w_t), $bits(a_t));\n"
                    "endmodule\n"),
            "8 48\n");
}

TEST(BitsSim, AClassTypeOnAnArrayOrPackedTypeOutsideItCountsThatType) {
  EXPECT_EQ(RunBits("package p;\n"
                    "  typedef int row_t [3];\n"
                    "  class C;\n"
                    "    typedef row_t mat_t [2];\n"
                    "    static function int w(); return $bits(mat_t);\n"
                    "    endfunction\n"
                    "  endclass\n"
                    "endpackage\n"
                    "module t;\n"
                    "  typedef logic [3:0] nib_t;\n"
                    "  class D;\n"
                    "    typedef nib_t [1:0] two_t [3];\n"
                    "    static function int w(); return $bits(two_t);\n"
                    "    endfunction\n"
                    "  endclass\n"
                    "  initial $display(\"%0d %0d\", p::C::w(), D::w());\n"
                    "endmodule\n"),
            "192 24\n");
}

TEST(BitsSim, ABlockTypeOnAnArrayTypeOutsideTheBlockCountsEveryElement) {
  EXPECT_EQ(RunBits("package p; typedef byte pr_t [3]; endpackage\n"
                    "module t;\n"
                    "  import p::*;\n"
                    "  typedef int row_t [3];\n"
                    "  class C;\n"
                    "    typedef byte c_t [2];\n"
                    "    static function void show();\n"
                    "      typedef c_t cc_t [5];\n"
                    "      typedef p::pr_t cp_t [2];\n"
                    "      $display(\"%0d %0d\", $bits(cc_t), $bits(cp_t));\n"
                    "    endfunction\n"
                    "  endclass\n"
                    "  initial begin : b\n"
                    "    typedef row_t mat_t [2];\n"
                    "    typedef pr_t im_t [2];\n"
                    "    $display(\"%0d %0d\", $bits(mat_t), $bits(im_t));\n"
                    "    C::show();\n"
                    "  end\n"
                    "endmodule\n"),
            "192 48\n80 48\n");
}

std::vector<std::string> BlockTypedefBitsDesigns() {
  const std::string kTypes =
      "typedef int row_t [3];\n"
      "typedef row_t grid_t;\n"
      "typedef row_t mat_t [2];\n";
  const std::string kShow =
      "$display(\"%0d %0d %0d\", $bits(row_t), $bits(grid_t), "
      "$bits(mat_t));\n";
  return {
      "module t;\nfunction automatic void f();\n" + kTypes + kShow +
          "endfunction\ninitial f();\nendmodule\n",
      "module t;\ntask automatic tk();\n" + kTypes + kShow +
          "endtask\ninitial tk();\nendmodule\n",
      "module t;\ninitial begin : b\n" + kTypes + kShow + "end\nendmodule\n",
      "module t;\nclass M;\nfunction void show();\n" + kTypes + kShow +
          "endfunction\nendclass\n"
          "initial begin\nautomatic M m = new;\nm.show();\nend\nendmodule\n",
  };
}

TEST(BitsSim, ABlockTypedefOnABlockArrayTypedefCountsEveryElement) {
  for (const std::string& src : BlockTypedefBitsDesigns()) {
    SimFixture f;
    EXPECT_EQ(RunCapture(src, f), "96 96 192\n") << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(BitsSim, ATypedefWrittenAsATypeReferenceCountsTheReferencedBits) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [4:0] n;\n"
                       "  typedef type(n) td;\n"
                       "  initial $display(\"%0d\", $bits(td));\n"
                       "endmodule\n",
                       f),
            "5\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(BitsSim, ATypedefOfASpecializationsTypedefTakesThatSpecializationsWidth) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C #(int W = 1);\n"
                       "  typedef bit [W-1:0] X;\n"
                       "endclass\n"
                       "module t;\n"
                       "  typedef C#(8)::X Y;\n"
                       "  typedef C#()::X Z;\n"
                       "  initial $display(\"%0d %0d\", $bits(Y), $bits(Z));\n"
                       "endmodule\n",
                       f),
            "8 1\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(BitsSim, AnEnumerationPackedArrayTypedefTakesEachInstancesParameter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "module c #(parameter N = 3) ();\n"
          "  typedef enum logic [1:0] {A, B, C} [N-1:0] E;\n"
          "  int r;\n"
          "  initial r = $bits(E);\n"
          "endmodule\n"
          "module top;\n"
          "  parameter N = 4;\n"
          "  typedef enum logic [1:0] {A, B, C} [N-1:0] E;\n"
          "  c #(3) c1();\n"
          "  c #(5) c2();\n"
          "  initial #1 $display(\"%0d %0d %0d\", $bits(E), c1.r, c2.r);\n"
          "endmodule\n",
          f),
      "8 6 10\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(BitsSim, ALocalparamTakesTheBitsOfAPackageTypeNamedThroughItsPackage) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic [5:0] T;\n"
                       "  parameter type U = logic [6:0];\n"
                       "endpackage\n"
                       "module top;\n"
                       "  localparam int B = $bits(p::T);\n"
                       "  localparam int C = $bits(p::U);\n"
                       "  initial $display(\"%0d %0d\", B, C);\n"
                       "endmodule\n",
                       f),
            "6 7\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(BitsSim, ALocalparamTakesTheBitsOfEachSelectOfAParameter) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  localparam logic [7:0] PV = 8'h81;\n"
                       "  localparam logic [1:0][7:0] PQ = 16'h1234;\n"
                       "  localparam int B1 = $bits(PV[3]);\n"
                       "  localparam int B2 = $bits(PV[7 -: 4]);\n"
                       "  localparam int B3 = $bits(PQ[1][3:1]);\n"
                       "  initial $display(\"%0d %0d %0d\", B1, B2, B3);\n"
                       "endmodule\n",
                       f),
            "1 4 3\n");
  EXPECT_FALSE(f.has_errors);
}

}  // namespace
