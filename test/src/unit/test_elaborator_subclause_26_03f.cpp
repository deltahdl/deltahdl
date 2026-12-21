#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

struct ParamDue {
  std::string_view name;
  int64_t value;
};

void ExpectParams(const std::string& src, std::initializer_list<ParamDue> due) {
  SCOPED_TRACE(src);
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(src, f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  for (const ParamDue& param : due)
    EXPECT_EQ(ParamValue(design, param.name), param.value) << param.name;
}

constexpr const char* kPackage =
    "parameter int K = 1;\n"
    "package p;\n"
    "  parameter int K = 3;\n"
    "  parameter int N = 5;\n"
    "  parameter int i = 40;\n"
    "  typedef enum { A = 7, B } e;\n"
    "endpackage\n"
    "package q;\n"
    "  parameter int N = 9;\n"
    "endpackage\n";

std::string InModule(std::string_view items) {
  return std::string(kPackage)
      .append("module m;\n  localparam int N = 2;\n")
      .append(items)
      .append("endmodule\n");
}

TEST(GenerateBlockImport, ReachesItsBlockAndTheBlocksInsideIt) {
  ExpectParams(InModule("  if (1) begin : a\n"
                        "    import p::*;\n"
                        "    import p::K;\n"
                        "    localparam int R1 = N;\n"
                        "    localparam int R2 = A;\n"
                        "    localparam int R3 = K;\n"
                        "    if (1) begin : n\n"
                        "      localparam int R4 = N * 10 + K;\n"
                        "    end\n"
                        "  end\n"),
               {{"R1", 5}, {"R2", 7}, {"R3", 3}, {"R4", 53}});
}

TEST(GenerateBlockImport, EndsWithItsBlock) {
  ExpectParams(InModule("  if (1) begin : o\n"
                        "    if (1) begin : a\n"
                        "      import p::*;\n"
                        "      localparam int R1 = N * 10 + K;\n"
                        "    end\n"
                        "    if (1) begin : b\n"
                        "      localparam int R2 = N * 10 + K;\n"
                        "    end\n"
                        "    localparam int R3 = N * 10 + K;\n"
                        "  end\n"
                        "  if (1) begin : c\n"
                        "    localparam int R4 = N * 10 + K;\n"
                        "  end\n"
                        "  localparam int R5 = N * 10 + K;\n"),
               {{"R1", 53}, {"R2", 21}, {"R3", 21}, {"R4", 21}, {"R5", 21}});
}

TEST(GenerateBlockImport, LeavesWhatIsReadAheadOfItToTheModule) {
  ExpectParams(InModule("  if (1) begin : a\n"
                        "    localparam int R1 = N;\n"
                        "    import p::K;\n"
                        "    localparam int R2 = N * 10 + K;\n"
                        "  end\n"),
               {{"R1", 2}, {"R2", 23}});
}

TEST(GenerateBlockImport, BindsInEachConstructOfEachDesignElement) {
  struct Element {
    std::string_view opening;
    std::string_view closing;
  };
  struct Construct {
    std::string_view opening;
    std::string_view closing;
  };
  for (const Element& element : {Element{"module m;\n", "endmodule\n"},
                                 Element{"interface m;\n", "endinterface\n"},
                                 Element{"program m;\n", "endprogram\n"}}) {
    for (const Construct& construct :
         {Construct{"  if (1) begin : g\n", "  end\n"},
          Construct{"  if (0) begin : z end else begin : g\n", "  end\n"},
          Construct{"  case (N) 2: begin : g\n", "  end endcase\n"},
          Construct{"  for (genvar j = 0; j < 1; j++) begin : g\n",
                    "  end\n"}}) {
      ExpectParams(std::string(kPackage)
                       .append(element.opening)
                       .append("  localparam int N = 2;\n")
                       .append(construct.opening)
                       .append("    import p::*;\n"
                               "    localparam int R1 = N;\n"
                               "    localparam int R2 = A;\n")
                       .append(construct.closing)
                       .append(element.closing)
                       .append("module top;\n  m u();\nendmodule\n"),
                   {{"R1", 5}, {"R2", 7}});
    }
  }
}

TEST(GenerateBlockImport, AnExplicitOneComesBeforeAWildcard) {
  for (const char* imports :
       {"import p::*; import q::N;", "import q::N; import p::*;"}) {
    ExpectParams(InModule(std::string("  if (1) begin : a\n    ")
                              .append(imports)
                              .append("\n"
                                      "    localparam int R1 = N;\n"
                                      "    localparam int R2 = K;\n"
                                      "  end\n")),
                 {{"R1", 9}, {"R2", 3}});
  }
}

TEST(GenerateBlockImport, TheInnerBlocksWildcardComesBeforeTheOuterBlocks) {
  ExpectParams(InModule("  if (1) begin : a\n"
                        "    import p::N;\n"
                        "    if (1) begin : b\n"
                        "      import q::*;\n"
                        "      localparam int R1 = N;\n"
                        "    end\n"
                        "    localparam int R2 = N;\n"
                        "  end\n"),
               {{"R1", 9}, {"R2", 5}});
}

TEST(GenerateBlockImport, ABlocksOwnConstantComesBeforeItsWildcard) {
  ExpectParams(InModule("  if (1) begin : a\n"
                        "    import p::*;\n"
                        "    localparam int N = 6;\n"
                        "    localparam int R1 = N * 10 + K;\n"
                        "  end\n"),
               {{"R1", 63}});
}

TEST(GenerateBlockImport, OfALoopIndexsNameHidesItFromAnInnerBlock) {
  ExpectParams(InModule("  for (genvar i = 2; i < 3; i++) begin : g\n"
                        "    import p::*;\n"
                        "    localparam int R1 = i;\n"
                        "    if (1) begin : h\n"
                        "      import p::i;\n"
                        "      localparam int R2 = i;\n"
                        "      localparam logic [i:0] P = 0;\n"
                        "      localparam int R5 = $left(P);\n"
                        "      if (1) begin : k\n"
                        "        localparam int R3 = i + 1;\n"
                        "      end\n"
                        "    end\n"
                        "    localparam int R4 = i;\n"
                        "  end\n"),
               {{"R1", 2}, {"R2", 40}, {"R3", 41}, {"R4", 2}, {"R5", 40}});
}

TEST(GenerateBlockImport, TakesWhatAPackageOnlyExports) {
  for (const char* import : {"import r::*;", "import r::N; import r::A;"}) {
    ExpectParams(std::string(kPackage)
                     .append("package r;\n"
                             "  import p::N, p::A;\n"
                             "  export p::N, p::A;\n"
                             "endpackage\n"
                             "module m;\n"
                             "  localparam int N = 2;\n"
                             "  if (1) begin : a\n    ")
                     .append(import)
                     .append("\n"
                             "    localparam int R1 = N;\n"
                             "    localparam int R2 = A;\n"
                             "  end\n"
                             "endmodule\n"),
                 {{"R1", 5}, {"R2", 7}});
  }
}

constexpr const char* kOtherKinds =
    "package p;\n"
    "  parameter real X = 2.5;\n"
    "  parameter string S = \"abcd\";\n"
    "  parameter int Y = 3;\n"
    "  parameter logic [7:0] W = 200;\n"
    "  parameter int T [3] = '{4, 5, 6};\n"
    "endpackage\n"
    "module m;\n"
    "  localparam int X = 3;\n"
    "  localparam int S = 1;\n"
    "  localparam real Y = 1.5;\n"
    "  localparam logic [3:0] W = 1;\n"
    "  localparam int T = 9;\n"
    "  if (1) begin : g\n"
    "    import p::*;\n";

TEST(GenerateBlockImport, HidesAConstantOfAnotherType) {
  ElabFixture f;
  RtlirDesign* design = ElaborateSrc(std::string(kOtherKinds) +
                                         "    localparam real R1 = X * 2;\n"
                                         "    localparam string R2 = {S, S};\n"
                                         "    localparam int R3 = Y / 2;\n"
                                         "    localparam int R4 = {W, W};\n"
                                         "    localparam int R5 = T[1];\n"
                                         "  end\n"
                                         "endmodule\n",
                                     f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  const RtlirParamDecl* real = FindParam(design, "m", "R1");
  const RtlirParamDecl* chars = FindParam(design, "m", "R2");
  ASSERT_NE(real, nullptr);
  ASSERT_NE(chars, nullptr);
  EXPECT_DOUBLE_EQ(real->resolved_real, 5.0);
  EXPECT_EQ(chars->resolved_string, "abcdabcd");
  EXPECT_EQ(ParamValue(design, "R3"), 1);
  EXPECT_EQ(ParamValue(design, "R4"), 200 * 256 + 200);
  EXPECT_EQ(ParamValue(design, "R5"), 5);
}

TEST(GenerateBlockImport, GivesATypeReferenceTheImportedNamesType) {
  ExpectParams(
      "package p;\n"
      "  parameter logic [7:0] X = 1;\n"
      "  typedef enum logic [6:0] {A, B} e;\n"
      "  logic [10:0] v;\n"
      "  wire [12:0] w;\n"
      "endpackage\n"
      "module m;\n"
      "  localparam logic [3:0] X = 1;\n"
      "  enum logic [2:0] {A, C} u;\n"
      "  logic [1:0] v;\n"
      "  wire [1:0] w;\n"
      "  if (1) begin : g\n"
      "    import p::*;\n"
      "    var type(X) t1;\n"
      "    var type(A) t2;\n"
      "    var type(v) t3;\n"
      "    var type(w) t4;\n"
      "    var type({X, v}) t5;\n"
      "    localparam int R1 = $bits(t1);\n"
      "    localparam int R2 = $bits(t2);\n"
      "    localparam int R3 = $bits(t3);\n"
      "    localparam int R4 = $bits(t4);\n"
      "    localparam int R5 = $bits(t5);\n"
      "  end\n"
      "  var type(X) s1;\n"
      "  var type(A) s2;\n"
      "  localparam int R6 = $bits(s1) * 10 + $bits(s2);\n"
      "endmodule\n",
      {{"R1", 8}, {"R2", 7}, {"R3", 11}, {"R4", 13}, {"R5", 19}, {"R6", 43}});
}

constexpr const char* kUnknownBits =
    "package p;\n"
    "  parameter logic [3:0] X = 4'b1x0z;\n"
    "  parameter logic [3:0] Y = 4'b0011;\n"
    "endpackage\n"
    "module m;\n"
    "  localparam logic [3:0] X = 4'b0001;\n"
    "  localparam logic [3:0] Y = 4'b1x10;\n"
    "  if (1) begin : g\n"
    "    import p::*;\n"
    "    logic inside_y [Y:0];\n"
    "    logic inside_x [X:0];\n"
    "  end\n"
    "  logic outside_x [X:0];\n"
    "endmodule\n";

TEST(GenerateBlockImport, GivesABoundTheImportedConstantsUnknownBits) {
  ElabFixture f;
  ElaborateSrc(kUnknownBits, f, "m");
  constexpr std::string_view kUnknown =
      "unpacked dimension range shall not contain x or z";
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kUnknown,
                            LineHolding(kUnknownBits, "inside_x"), "7.4.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kUnknown,
                             LineHolding(kUnknownBits, "inside_y"), "7.4.2"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kUnknown,
                             LineHolding(kUnknownBits, "outside_x"), "7.4.2"));
}

constexpr const char* kNarrow =
    "package p;\n"
    "  typedef enum logic [1:0] {PA, E} pt;\n"
    "  parameter logic [1:0] K = 2;\n"
    "  logic [1:0] V;\n"
    "  wire [1:0] W;\n"
    "endpackage\n";

constexpr const char* kWide =
    "package q;\n"
    "  typedef enum logic [6:0] {QA, E} qt;\n"
    "  parameter logic [6:0] K = 100;\n"
    "  logic [6:0] V;\n"
    "  wire [6:0] W;\n"
    "endpackage\n";

std::string BothPackages(bool narrow_first) {
  return narrow_first ? std::string(kNarrow) + kWide
                      : std::string(kWide) + kNarrow;
}

TEST(TypeReferenceImportOrder, AnExplicitImportComesBeforeAWildcard) {
  for (bool narrow_first : {true, false}) {
    for (bool wildcard_first : {true, false}) {
      const std::string kExplicit = "  import q::E, q::K, q::V, q::W;\n";
      const std::string kWildcard = "  import p::*;\n";
      ExpectParams(BothPackages(narrow_first)
                       .append("module m;\n")
                       .append(wildcard_first ? kWildcard + kExplicit
                                              : kExplicit + kWildcard)
                       .append("  var type(E) t1;\n"
                               "  var type(K) t2;\n"
                               "  var type(V) t3;\n"
                               "  var type(W) t4;\n"
                               "  var type({E, K, V, W}) t5;\n"
                               "  localparam int R1 = $bits(t1);\n"
                               "  localparam int R2 = $bits(t2);\n"
                               "  localparam int R3 = $bits(t3);\n"
                               "  localparam int R4 = $bits(t4);\n"
                               "  localparam int R5 = $bits(t5);\n"
                               "endmodule\n"),
                   {{"R1", 7}, {"R2", 7}, {"R3", 7}, {"R4", 7}, {"R5", 28}});
    }
  }
}

TEST(TypeReferenceImportOrder,
     APackagesOwnExplicitImportComesBeforeItsWildcard) {
  for (bool narrow_first : {true, false}) {
    for (const char* imports :
         {"  import p::*;\n  import q::E, q::K, q::V, q::W;\n",
          "  import q::E, q::K, q::V, q::W;\n  import p::*;\n"}) {
      ExpectParams(BothPackages(narrow_first)
                       .append("package r;\n")
                       .append(imports)
                       .append("  var type(E) t1;\n"
                               "  typedef type(K) k_t;\n"
                               "  var type(V) t3;\n"
                               "  var type({E, K, V, W}) t4;\n"
                               "endpackage\n"
                               "module m;\n"
                               "  var type(r::t1) s1;\n"
                               "  r::k_t s2;\n"
                               "  var type(r::t3) s3;\n"
                               "  var type(r::t4) s4;\n"
                               "  localparam int R1 = $bits(s1);\n"
                               "  localparam int R2 = $bits(s2);\n"
                               "  localparam int R3 = $bits(s3);\n"
                               "  localparam int R4 = $bits(s4);\n"
                               "endmodule\n"),
                   {{"R1", 7}, {"R2", 7}, {"R3", 7}, {"R4", 28}});
    }
  }
}

TEST(TypeReferenceImportOrder,
     APackagesWildcardReachesWhatNoExplicitImportNames) {
  ExpectParams(std::string(kNarrow) +
                   "package r;\n"
                   "  import p::K;\n"
                   "  import p::*;\n"
                   "  var type(V) t1;\n"
                   "  var type(K) t2;\n"
                   "endpackage\n"
                   "module m;\n"
                   "  var type(r::t1) s1;\n"
                   "  var type({r::t2, r::t2}) s2;\n"
                   "  localparam int R1 = $bits(s1);\n"
                   "  localparam int R2 = $bits(s2);\n"
                   "endmodule\n",
               {{"R1", 2}, {"R2", 4}});
}

TEST(TypeReferenceImportOrder, TheModulesWildcardComesBeforeTheUnitsImport) {
  for (bool narrow_first : {true, false}) {
    ExpectParams(BothPackages(narrow_first)
                     .append("import p::K;\n"
                             "module m;\n"
                             "  import q::*;\n"
                             "  var type(K) t1;\n"
                             "  var type({K, K}) t2;\n"
                             "  localparam int R1 = $bits(t1);\n"
                             "  localparam int R2 = $bits(t2);\n"
                             "  localparam int R3 = K;\n"
                             "endmodule\n"),
                 {{"R1", 7}, {"R2", 14}, {"R3", 100}});
  }
}

TEST(TypeReferenceImportOrder, TheUnitsOwnNameComesBeforeItsWildcard) {
  ExpectParams(std::string(kNarrow) +
                   "import p::*;\n"
                   "parameter logic [6:0] K = 100;\n"
                   "module m;\n"
                   "  var type(K) t1;\n"
                   "  var type({K, K}) t2;\n"
                   "  var type(V) t3;\n"
                   "  localparam int R1 = $bits(t1);\n"
                   "  localparam int R2 = $bits(t2);\n"
                   "  localparam int R3 = $bits(t3);\n"
                   "endmodule\n",
               {{"R1", 7}, {"R2", 14}, {"R3", 2}});
}

}  // namespace
