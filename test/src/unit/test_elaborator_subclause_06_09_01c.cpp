#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

constexpr std::string_view kPackedXz =
    "packed dimension range shall not contain x or z";
constexpr std::string_view kUnpackedXz =
    "unpacked dimension range shall not contain x or z";

void ExpectEachMarkedBoundReported(const std::string& src) {
  ElabFixture f;
  Elaborate(src, f);
  const std::vector<uint32_t> kPacked = LinesWith(src, "// packed x");
  const std::vector<uint32_t> kUnpacked = LinesWith(src, "// unpacked x");
  for (uint32_t line : kPacked) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kPackedXz, line, "7.4.1"))
        << line;
  }
  for (uint32_t line : kUnpacked) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kUnpackedXz, line, "7.4.2"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), kPacked.size() + kUnpacked.size())
      << ErrorsOf(f.diag.Diagnostics());
}

constexpr std::string_view kTwice = "@ - @ + 1";

std::string Naming(std::string_view step, std::string_view previous) {
  std::string named;
  for (char c : step) {
    if (c == '@') {
      named += previous;
    } else {
      named += c;
    }
  }
  return named;
}

std::string Chain(std::string_view declare, std::string_view name,
                  std::string_view first, int length, std::string_view step) {
  std::string chain = std::format("  {} {}0 = {};\n", declare, name, first);
  for (int i = 1; i <= length; ++i) {
    chain += std::format("  {} {}{} = {};\n", declare, name, i,
                         Naming(step, std::format("{}{}", name, i - 1)));
  }
  return chain;
}

std::string ClassChain(std::string_view first) {
  std::string chain =
      std::format("class C0 #(parameter A = {});\nendclass\n", first);
  for (int i = 1; i <= 40; ++i) {
    chain +=
        std::format("class C{} #(parameter A = {});\nendclass\n", i,
                    Naming("2 * @ - @ + 1", std::format("C{}#()::A", i - 1)));
  }
  return chain;
}

std::string HeaderChain(std::string_view first) {
  std::string chain =
      std::format("class H #(parameter H0 = {}, parameter H1 = H0", first);
  for (int i = 2; i <= 40; ++i) {
    chain += std::format(",\n  parameter H{0} = H{1} - H{1} + H{2}", i, i - 1,
                         i - 2);
  }
  chain += ");\nendclass\n";
  return chain;
}

std::string ChainsInEveryScope(std::string_view first, bool marked) {
  const std::string_view kUnpacked = marked ? " // unpacked x" : "";
  const std::string_view kPacked = marked ? " // packed x" : "";
  return std::format(
      "package p;\n{0}endpackage\n"
      "package p2;\n"
      "  import p::*;\n"
      "  parameter B = A40 - A40 + 1;\n"
      "endpackage\n"
      "{1}"
      "class C;\n{2}endclass\n"
      "class O;\n{3}"
      "  class I;\n"
      "    localparam IB = O40 - O40 + 1;\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  import p::*;\n"
      "  class K;\n{4}  endclass\n"
      "  localparam Q = p::A40;\n"
      "  logic a1 [p::A40:0];{5}\n"
      "  logic [p::A40:0] b1;{6}\n"
      "  logic [Q:0] c1;{6}\n"
      "  logic d1 [A40:0];{5}\n"
      "  logic a2 [p2::B:0];{5}\n"
      "  logic [p2::B:0] b2;{6}\n"
      "  logic a3 [U40:0];{5}\n"
      "  logic [$unit::U40:0] b3;{6}\n"
      "  logic a4 [C::C40:0];{5}\n"
      "  logic [C::C40:0] b4;{6}\n"
      "  logic a5 [O::I::IB:0];{5}\n"
      "  logic [O::I::IB:0] b5;{6}\n"
      "  logic a6 [K::K40:0];{5}\n"
      "  logic [K::K40:0] b6;{6}\n"
      "endmodule\n",
      Chain("parameter", "A", first, 40, kTwice),
      Chain("parameter", "U", first, 40, kTwice),
      Chain("localparam", "C", first, 40, kTwice),
      Chain("localparam", "O", first, 40, kTwice),
      Chain("  localparam", "K", first, 40, kTwice), kUnpacked, kPacked);
}

TEST(ConstantChainsInRanges, AChainNamingEachLinkTwiceIsReportedInEveryScope) {
  ExpectEachMarkedBoundReported(ChainsInEveryScope("1'bx", true));
}

TEST(ConstantChainsInRanges, AKnownChainNamingEachLinkTwiceIsAccepted) {
  ExpectEachMarkedBoundReported(ChainsInEveryScope("1'b1", false));
}

TEST(ConstantChainsInRanges, AnUnknownBitFortyLinksBackIsReported) {
  ExpectEachMarkedBoundReported(
      std::format("package p;\n{}endpackage\n"
                  "package q;\n"
                  "  parameter B0 = 1'bx;\n"
                  "  parameter int B1 = B0 + 1;\n"
                  "{}"
                  "endpackage\n"
                  "{}"
                  "module m;\n"
                  "  logic a [p::A40:0]; // unpacked x\n"
                  "  logic [p::A40:0] b; // packed x\n"
                  "  logic c [U40:0]; // unpacked x\n"
                  "  logic [U40:0] d; // packed x\n"
                  "  logic e [q::C40:0];\n"
                  "  logic [q::C40:0] g;\n"
                  "endmodule\n",
                  Chain("parameter", "A", "1'bx", 40, "@ + 1"),
                  Chain("parameter", "C", "B1", 40, "@ + 1"),
                  Chain("parameter", "U", "1'bz", 40, "@ + 1")));
}

TEST(ConstantChainsInRanges,
     AChainOfClassesReadingTheOneBeforeTwiceIsReported) {
  ExpectEachMarkedBoundReported(ClassChain("1'bx") +
                                "module m;\n"
                                "  logic a [C40#()::A:0]; // unpacked x\n"
                                "  logic [C40#()::A:0] b; // packed x\n"
                                "endmodule\n");
}

TEST(ConstantChainsInRanges, AKnownChainOfClassesGivesItsValue) {
  ElabFixture f;
  RtlirDesign* design = Elaborate(ClassChain("1'b1") +
                                      "module m;\n"
                                      "  localparam int Z = C40#()::A;\n"
                                      "  logic a [C40#()::A:0];\n"
                                      "  logic [C40#()::A:0] b;\n"
                                      "endmodule\n",
                                  f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(f.diag.ErrorCount(), 0U) << ErrorsOf(f.diag.Diagnostics());
  EXPECT_EQ(ParamValue(design, "Z"), 41);
  const RtlirVariable* packed = FindVar(design, "m", "b");
  ASSERT_NE(packed, nullptr);
  EXPECT_EQ(packed->width, 42U);
}

TEST(ConstantChainsInRanges, AChainFromAModuleParameterFollowsItsOverride) {
  for (const bool kHoldsX : {true, false}) {
    ExpectEachMarkedBoundReported(
        std::format("module m #(parameter P = 1'b1);\n"
                    "  class K;\n{}  endclass\n"
                    "  logic a [K::K40:0];{}\n"
                    "  logic [K::K40:0] b;{}\n"
                    "endmodule\n"
                    "module top;\n"
                    "  m #({}) u();\n"
                    "endmodule\n",
                    Chain("  localparam", "K", "P", 40, kTwice),
                    kHoldsX ? " // unpacked x" : "",
                    kHoldsX ? " // packed x" : "", kHoldsX ? "1'bx" : "1'b0"));
  }
}

TEST(ConstantChainsInRanges, AChainFromAClassParameterFollowsItsArgument) {
  for (const bool kHoldsX : {true, false}) {
    ExpectEachMarkedBoundReported(
        std::format("class G #(parameter P = 1'b1);\n{}"
                    "  logic [L40:0] v;{}\n"
                    "endclass\n"
                    "module top;\n"
                    "  G#({}) h;\n"
                    "endmodule\n",
                    Chain("localparam", "L", "P", 40, kTwice),
                    kHoldsX ? " // packed x" : "", kHoldsX ? "1'bx" : "1'b0"));
  }
}

TEST(ConstantChainsInRanges, AChainOfHeaderParametersFollowsItsArgument) {
  ExpectEachMarkedBoundReported(HeaderChain("1'bx") +
                                "module m;\n"
                                "  logic a [H#()::H40:0]; // unpacked x\n"
                                "  logic [H#()::H40:0] b; // packed x\n"
                                "  logic c [H#(1'bz)::H40:0]; // unpacked x\n"
                                "  logic [H#(1'bz)::H40:0] d; // packed x\n"
                                "  logic e [H#(1'b1)::H40:0];\n"
                                "  logic [H#(1'b1)::H40:0] g;\n"
                                "endmodule\n");
}

TEST(ConstantChainsInRanges, AConstantsTypeIsTheOneItsOwnScopeNames) {
  ExpectEachMarkedBoundReported(
      "package p;\n"
      "  typedef logic [3:0] t;\n"
      "  typedef bit [3:0] b;\n"
      "  parameter t PL = 4'b0x00;\n"
      "  parameter b PB = 4'b0x00;\n"
      "endpackage\n"
      "package q;\n"
      "  import p::*;\n"
      "  parameter t QL = 4'b0x00;\n"
      "  parameter b QB = 4'b0x00;\n"
      "endpackage\n"
      "typedef logic [3:0] u;\n"
      "typedef bit [3:0] v;\n"
      "import p::*;\n"
      "parameter u UL = 4'b0x00;\n"
      "parameter v UB = 4'b0x00;\n"
      "parameter t UT = 4'b0x00;\n"
      "parameter b UTB = 4'b0x00;\n"
      "class C;\n"
      "  localparam u CL = 4'b0x00;\n"
      "  localparam v CB = 4'b0x00;\n"
      "  typedef logic [3:0] w;\n"
      "  typedef bit [3:0] y;\n"
      "  localparam w CW = 4'b0x00;\n"
      "  localparam y CY = 4'b0x00;\n"
      "  class I;\n"
      "    localparam w IW = 4'b0x00;\n"
      "    localparam y IY = 4'b0x00;\n"
      "  endclass\n"
      "endclass\n"
      "class D #(u DL = 4'b0x00, v DB = 4'b0x00);\n"
      "endclass\n"
      "module m;\n"
      "  typedef bit [3:0] t;\n"
      "  typedef logic [3:0] b;\n"
      "  typedef bit [3:0] u;\n"
      "  typedef logic [3:0] v;\n"
      "  typedef bit [3:0] w;\n"
      "  typedef logic [3:0] y;\n"
      "  logic a1 [p::PL:0]; // unpacked x\n"
      "  logic [p::PL:0] b1; // packed x\n"
      "  logic a2 [p::PB:0];\n"
      "  logic [p::PB:0] b2;\n"
      "  logic a3 [q::QL:0]; // unpacked x\n"
      "  logic [q::QL:0] b3; // packed x\n"
      "  logic a4 [q::QB:0];\n"
      "  logic [q::QB:0] b4;\n"
      "  logic a5 [UL:0]; // unpacked x\n"
      "  logic [UL:0] b5; // packed x\n"
      "  logic a6 [UB:0];\n"
      "  logic [UB:0] b6;\n"
      "  logic a7 [UT:0]; // unpacked x\n"
      "  logic [UT:0] b7; // packed x\n"
      "  logic a8 [UTB:0];\n"
      "  logic [UTB:0] b8;\n"
      "  logic a9 [C::CL:0]; // unpacked x\n"
      "  logic [C::CL:0] b9; // packed x\n"
      "  logic a10 [C::CB:0];\n"
      "  logic [C::CB:0] b10;\n"
      "  logic a11 [C::CW:0]; // unpacked x\n"
      "  logic [C::CW:0] b11; // packed x\n"
      "  logic a12 [C::CY:0];\n"
      "  logic [C::CY:0] b12;\n"
      "  logic a13 [C::I::IW:0]; // unpacked x\n"
      "  logic [C::I::IW:0] b13; // packed x\n"
      "  logic a14 [C::I::IY:0];\n"
      "  logic [C::I::IY:0] b14;\n"
      "  logic a15 [0:D#()::DL]; // unpacked x\n"
      "  logic [D#()::DL:0] b15; // packed x\n"
      "  logic a16 [0:D#()::DB];\n"
      "  logic [D#()::DB:0] b16;\n"
      "endmodule\n");
}

TEST(ConstantChainsInRanges, AConstantReachedThroughAnExportIsJudged) {
  ExpectEachMarkedBoundReported(
      "package p;\n"
      "  parameter P = 1'bx;\n"
      "  parameter K = 1'b1;\n"
      "endpackage\n"
      "package q;\n"
      "  import p::P, p::K;\n"
      "  export p::P, p::K;\n"
      "endpackage\n"
      "module m;\n"
      "  import q::*;\n"
      "  logic a [P:0]; // unpacked x\n"
      "  logic [P:0] b; // packed x\n"
      "  logic c [q::P:0]; // unpacked x\n"
      "  logic [q::P:0] d; // packed x\n"
      "  logic e [K:0];\n"
      "  logic [q::K:0] g;\n"
      "endmodule\n");
}

TEST(ConstantChainsInRanges, AModuleClassConstantIsJudgedInEveryBound) {
  ExpectEachMarkedBoundReported(
      "module m #(parameter P = 1'bx, parameter R = 1'b1);\n"
      "  class K;\n"
      "    localparam L = P;\n"
      "    localparam M = 1'bz;\n"
      "    localparam N = R + 1;\n"
      "  endclass\n"
      "  logic a [K::L:0]; // unpacked x\n"
      "  logic b [K::M:0]; // unpacked x\n"
      "  logic [K::L:0] c; // packed x\n"
      "  logic [K::M:0] d; // packed x\n"
      "  logic e [K::N:0];\n"
      "  logic [K::N:0] g;\n"
      "endmodule\n");
}

TEST(ConstantChainsInRanges, ANestedClassReadsItsContainingClasssConstant) {
  ExpectEachMarkedBoundReported(
      "class O;\n"
      "  localparam A = 1'bx;\n"
      "  localparam K = 1'b1;\n"
      "  class I;\n"
      "    localparam B = A + 1;\n"
      "    localparam N = K + 1;\n"
      "    class J;\n"
      "      localparam D = B + 1;\n"
      "    endclass\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  logic a [O::I::B:0]; // unpacked x\n"
      "  logic [O::I::B:0] b; // packed x\n"
      "  logic c [O::I::J::D:0]; // unpacked x\n"
      "  logic [O::I::J::D:0] d; // packed x\n"
      "  logic e [O::I::N:0];\n"
      "  logic [O::I::N:0] g;\n"
      "endmodule\n");
}

TEST(EnumerationConstantsInRanges,
     AModuleConstantHoldingXIsReportedInEveryBound) {
  ExpectEachMarkedBoundReported(
      "module m;\n"
      "  localparam logic [3:0] PX = 4'b00z1;\n"
      "  typedef enum logic [3:0] {MA = 4'b001x, MB = 4'b0001} me;\n"
      "  enum integer {IA = 'x, IB = 1} iv;\n"
      "  typedef enum logic [3:0] {NA = PX, NB = 4'b0010} ne;\n"
      "  typedef enum logic [3:0] {EA = 4'b0x00, EB = EA | 4'b0001} ee;\n"
      "  parameter enum logic [3:0] {QA = 4'b01x0, QB = 4'b0011} Q = QB;\n"
      "  logic a1 [MA:0]; // unpacked x\n"
      "  logic [MA:0] b1; // packed x\n"
      "  logic a2 [IA:0]; // unpacked x\n"
      "  logic [IA:0] b2; // packed x\n"
      "  logic a3 [NA:0]; // unpacked x\n"
      "  logic [NA:0] b3; // packed x\n"
      "  logic a4 [EB:0]; // unpacked x\n"
      "  logic [EB:0] b4; // packed x\n"
      "  logic a5 [QA:0]; // unpacked x\n"
      "  logic [QA:0] b5; // packed x\n"
      "  logic k1 [MB:0];\n"
      "  logic [MB:0] k2;\n"
      "  logic k3 [IB:0];\n"
      "  logic [NB:0] k4;\n"
      "  logic k5 [Q:0];\n"
      "  logic [Q:0] k6;\n"
      "endmodule\n");
}

TEST(EnumerationConstantsInRanges,
     AGenerateBlockConstantIsTheInnermostOfItsName) {
  ExpectEachMarkedBoundReported(
      "module m;\n"
      "  localparam logic [3:0] SA = 4'b0001;\n"
      "  typedef enum logic [3:0] {SB = 4'b0z00, SC = 4'b0011} se;\n"
      "  if (1) begin : g\n"
      "    typedef enum logic [3:0] {GA = 4'b00x0, GB = 4'b0011} ge;\n"
      "    typedef enum logic [3:0] {SA = 4'b0x01, SD = 4'b0010} he;\n"
      "    localparam logic [3:0] SB = 4'b0010;\n"
      "    logic a1 [GA:0]; // unpacked x\n"
      "    logic [GA:0] b1; // packed x\n"
      "    logic a2 [SA:0]; // unpacked x\n"
      "    logic [SA:0] b2; // packed x\n"
      "    logic k1 [GB:0];\n"
      "    logic [SB:0] k2;\n"
      "    logic k3 [SB:0];\n"
      "  end\n"
      "  if (1) begin : h\n"
      "    logic k6 [SA:0];\n"
      "    logic [SA:0] k7;\n"
      "  end\n"
      "  logic k4 [SA:0];\n"
      "  logic [SA:0] k5;\n"
      "  logic a3 [SB:0]; // unpacked x\n"
      "  logic [SB:0] b3; // packed x\n"
      "endmodule\n");
}

TEST(EnumerationConstantsInRanges, APackageConstantIsJudgedHoweverItIsReached) {
  ExpectEachMarkedBoundReported(
      "package p;\n"
      "  typedef enum logic [3:0] {PA = 4'b001x, PB = 4'b0001} pe;\n"
      "  localparam logic [3:0] PP = PA;\n"
      "endpackage\n"
      "package q;\n"
      "  import p::*;\n"
      "  export p::*;\n"
      "  localparam logic [3:0] QP = PA;\n"
      "endpackage\n"
      "module n;\n"
      "  import p::PA;\n"
      "  logic a5 [PA:0]; // unpacked x\n"
      "  logic [PA:0] b5; // packed x\n"
      "endmodule\n"
      "module m;\n"
      "  import q::*;\n"
      "  n u();\n"
      "  logic a1 [p::PA:0]; // unpacked x\n"
      "  logic [p::PA:0] b1; // packed x\n"
      "  logic a2 [p::PP:0]; // unpacked x\n"
      "  logic [p::PP:0] b2; // packed x\n"
      "  logic a3 [q::QP:0]; // unpacked x\n"
      "  logic [q::QP:0] b3; // packed x\n"
      "  logic a4 [PA:0]; // unpacked x\n"
      "  logic [PA:0] b4; // packed x\n"
      "  logic k1 [p::PB:0];\n"
      "  logic [p::PB:0] k2;\n"
      "endmodule\n");
}

TEST(EnumerationConstantsInRanges, ACompilationUnitConstantIsJudged) {
  ExpectEachMarkedBoundReported(
      "typedef enum logic [3:0] {UA = 4'bz000, UB = 4'b0001} ue;\n"
      "localparam logic [3:0] UP = UA;\n"
      "module m;\n"
      "  logic a1 [UA:0]; // unpacked x\n"
      "  logic [UA:0] b1; // packed x\n"
      "  logic a2 [$unit::UA:0]; // unpacked x\n"
      "  logic [$unit::UA:0] b2; // packed x\n"
      "  logic a3 [UP:0]; // unpacked x\n"
      "  logic [UP:0] b3; // packed x\n"
      "  logic k1 [UB:0];\n"
      "  logic [UB:0] k2;\n"
      "endmodule\n");
}

TEST(EnumerationConstantsInRanges, AClassConstantIsJudgedHoweverItIsReached) {
  ExpectEachMarkedBoundReported(
      "class C;\n"
      "  typedef enum logic [3:0] {CA = 4'b0x01, CB = 4'b0010} ce;\n"
      "  localparam logic [3:0] CP = CA;\n"
      "endclass\n"
      "class O;\n"
      "  typedef enum logic [3:0] {OA = 4'b000x, OB = 4'b0011} oe;\n"
      "  localparam logic [3:0] OP = OA;\n"
      "  class I;\n"
      "    localparam logic [3:0] IP = OP;\n"
      "  endclass\n"
      "endclass\n"
      "module m;\n"
      "  class K;\n"
      "    typedef enum logic [3:0] {KA = 4'bx000, KB = 4'b0001} ke;\n"
      "    localparam logic [3:0] KP = KA;\n"
      "  endclass\n"
      "  logic a1 [C::CA:0]; // unpacked x\n"
      "  logic [C::CA:0] b1; // packed x\n"
      "  logic a2 [C::CP:0]; // unpacked x\n"
      "  logic [C::CP:0] b2; // packed x\n"
      "  logic a3 [O::I::IP:0]; // unpacked x\n"
      "  logic [O::I::IP:0] b3; // packed x\n"
      "  logic a4 [K::KA:0]; // unpacked x\n"
      "  logic [K::KA:0] b4; // packed x\n"
      "  logic a5 [K::KP:0]; // unpacked x\n"
      "  logic [K::KP:0] b5; // packed x\n"
      "  logic k1 [C::CB:0];\n"
      "  logic [O::OB:0] k2;\n"
      "  logic k3 [K::KB:0];\n"
      "endmodule\n");
}

TEST(EnumerationConstantsInRanges, ASpecializationsConstantIsJudged) {
  ExpectEachMarkedBoundReported(
      "class E #(parameter int P = 1);\n"
      "  typedef enum logic [3:0] {EA = 4'b0x01, EB = 4'b0010} ee;\n"
      "endclass\n"
      "module m;\n"
      "  logic a [E#(2)::EA:0]; // unpacked x\n"
      "  logic [E#(2)::EA:0] b; // packed x\n"
      "  logic c [E#(2)::EB:0];\n"
      "  logic [E#(2)::EB:0] d;\n"
      "endmodule\n");
}

TEST(EnumerationConstantsInRanges, ItsBaseTypeIsTheOneItsOwnScopeNames) {
  ExpectEachMarkedBoundReported(
      "package p;\n"
      "  typedef logic [3:0] t;\n"
      "  typedef enum t {PA = 4'b0x10, PB = 4'b0001} pe;\n"
      "endpackage\n"
      "package q;\n"
      "  import p::*;\n"
      "  typedef enum t {QA = 4'b1z10, QB = 4'b0001} qe;\n"
      "endpackage\n"
      "typedef logic [3:0] u;\n"
      "typedef enum u {UA = 4'b00x1, UB = 4'b0001} ue;\n"
      "class C;\n"
      "  typedef logic [3:0] w;\n"
      "  typedef enum w {CA = 4'bz100, CB = 4'b0001} ce;\n"
      "endclass\n"
      "module m;\n"
      "  typedef bit [3:0] t;\n"
      "  typedef bit [3:0] u;\n"
      "  typedef bit [3:0] w;\n"
      "  logic a1 [p::PA:0]; // unpacked x\n"
      "  logic [p::PA:0] b1; // packed x\n"
      "  logic a2 [UA:0]; // unpacked x\n"
      "  logic [UA:0] b2; // packed x\n"
      "  logic a3 [C::CA:0]; // unpacked x\n"
      "  logic [C::CA:0] b3; // packed x\n"
      "  logic a4 [q::QA:0]; // unpacked x\n"
      "  logic [q::QA:0] b4; // packed x\n"
      "  logic k3 [q::QB:0];\n"
      "  logic k1 [p::PB:0];\n"
      "  logic [UB:0] k2;\n"
      "endmodule\n");
}

}  // namespace
