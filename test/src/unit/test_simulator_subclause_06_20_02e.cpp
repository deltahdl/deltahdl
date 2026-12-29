#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kConstants =
    "parameter logic [7:0] A8 = 8'h12, B8 = 8'h34;\n"
    "parameter logic [31:0] M = 32'hffff_ffff;\n"
    "parameter longint L = 64'h1_0000_0005;\n"
    "parameter U = 40'hff_0000_0005;\n"
    "parameter logic signed [7:0] N = -1;\n"
    "parameter logic [95:0] W = 96'h1_0000_0003_0000_0005;\n"
    "typedef logic [11:0] t12;\n"
    "parameter t12 T = 12'habc;\n";

constexpr std::string_view kChild =
    "module c #(parameter logic [95:0] P = 0);\n"
    "  localparam int H = P[95:64];\n"
    "endmodule\n";

struct OutsideUse {
  std::string_view declared;
  std::string_view shown;
  std::string_view value;
};

constexpr OutsideUse kUses[] = {
    {.declared = "localparam logic [15:0] R = {@A8, @B8};",
     .shown = "R",
     .value = "1234"},
    {.declared = "localparam logic [15:0] R = {2{@B8}};",
     .shown = "R",
     .value = "3434"},
    {.declared = "localparam logic [15:0] R = {8'h0, ~@B8};",
     .shown = "R",
     .value = "00cb"},
    {.declared = "localparam logic [15:0] R = {4'h0, @T};",
     .shown = "R",
     .value = "0abc"},
    {.declared = "localparam bit R = @M > 0;", .shown = "R", .value = "1"},
    {.declared = "localparam bit R = @N < 0;", .shown = "R", .value = "1"},
    {.declared = "localparam longint R = @L;",
     .shown = "R",
     .value = "0000000100000005"},
    {.declared = "localparam longint R = @L + 1;",
     .shown = "R",
     .value = "0000000100000006"},
    {.declared = "localparam int R = @L >> 32; logic [R:0] w;",
     .shown = "$bits(w)",
     .value = "00000002"},
    {.declared = "localparam R = @U;", .shown = "R", .value = "ff00000005"},
    {.declared = "localparam logic [95:0] R = @W;",
     .shown = "R",
     .value = "000000010000000300000005"},
    {.declared = "localparam int R = @W[95:64];",
     .shown = "R",
     .value = "00000001"},
    {.declared = "c #(.P(@W)) u ();", .shown = "u.H", .value = "00000001"},
    {.declared = "if (@L > 64'hffff_ffff) begin : g\n"
                 "    localparam int Q = 7;\n"
                 "  end else begin : g\n"
                 "    localparam int Q = 8;\n"
                 "  end",
     .shown = "g.Q",
     .value = "00000007"}};

std::string Named(std::string_view written, std::string_view prefix) {
  std::string named;
  for (char c : written) {
    if (c == '@') {
      named += prefix;
    } else {
      named += c;
    }
  }
  return named;
}

std::string ShownFor(std::string_view before, std::string_view inside,
                     std::string_view prefix, const OutsideUse& use) {
  SimFixture f;
  const std::string kSrc = std::format(
      "{}{}module top;\n  {}\n  {}\n  initial $display(\"%h\", {});\n"
      "endmodule\n",
      kChild, before, inside, Named(use.declared, prefix), use.shown);
  std::string out = RunCapture(kSrc, f);
  EXPECT_FALSE(f.has_errors) << kSrc;
  return out;
}

TEST(ConstantOfAnotherScope, APackagesConstantKeepsItsSizeAndSign) {
  const std::string kPackage =
      std::format("package p;\n{}endpackage\n", kConstants);
  const std::string kThrough = std::format(
      "package a;\n{}endpackage\n"
      "package p;\n  import a::*;\n  export a::*;\n"
      "  parameter longint Own = L + U;\nendpackage\n",
      kConstants);
  for (const OutsideUse& use : kUses) {
    const std::string kDue = std::string(use.value) + "\n";
    EXPECT_EQ(ShownFor(kPackage, "", "p::", use), kDue) << use.declared;
    EXPECT_EQ(ShownFor(kPackage, "import p::*;", "", use), kDue)
        << use.declared;
    EXPECT_EQ(ShownFor(kPackage,
                       "import p::A8, p::B8, p::M, p::L;\n"
                       "  import p::U, p::N, p::W, p::T;",
                       "", use),
              kDue)
        << use.declared;
    EXPECT_EQ(ShownFor(kPackage + "import p::*;\n", "", "", use), kDue)
        << use.declared;
    EXPECT_EQ(ShownFor(kThrough, "import p::Own;", "a::", use), kDue)
        << use.declared;
  }
}

TEST(ConstantOfAnotherScope, APackagesConstantReadsAnotherPackagesWhole) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(std::format("package a;\n{}endpackage\n"
                             "package p;\n"
                             "  import a::*;\n"
                             "  parameter longint Own = L + a::U;\n"
                             "  parameter logic [15:0] Both = {{A8, B8}};\n"
                             "endpackage\n"
                             "module top;\n"
                             "  localparam longint R = p::Own;\n"
                             "  localparam logic [15:0] S = p::Both;\n"
                             "  initial $display(\"%h %h\", R, S);\n"
                             "endmodule\n",
                             kConstants),
                 f),
      "000001000000000a 1234\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnotherScope, TheCompilationUnitsConstantKeepsItsSizeAndSign) {
  for (const OutsideUse& use : kUses) {
    const std::string kDue = std::string(use.value) + "\n";
    EXPECT_EQ(ShownFor(kConstants, "", "", use), kDue) << use.declared;
    EXPECT_EQ(ShownFor(kConstants, "", "$unit::", use), kDue) << use.declared;
    EXPECT_EQ(ShownFor("", kConstants, "", use), kDue) << use.declared;
  }
}

TEST(ConstantOfAnotherScope, ANameOfTheReadersOwnKeepsItsOwnSize) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p; parameter logic [3:0] i = 2; endpackage\n"
                       "module top;\n"
                       "  import p::*;\n"
                       "  function automatic int f();\n"
                       "    int i = 2;\n"
                       "    return ~i;\n"
                       "  endfunction\n"
                       "  localparam int R = f();\n"
                       "  if (1) begin : g\n"
                       "    localparam logic [7:0] i = 2;\n"
                       "    localparam logic [15:0] S = {8'h0, ~i};\n"
                       "    initial $display(\"%0d %h\", R, S);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "-3 00fd\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnotherScope, AnEnumerationConstantOfTheSameValueHidesIt) {
  constexpr std::string_view kShow =
      "localparam logic [15:0] S = {8'h0, ~L};\n"
      "  initial $display(\"%h\", S);\n";
  const std::string kTypedef =
      std::format("typedef enum int {{A, B, C, L}} e_t;\n  {}", kShow);
  const std::string kVariable =
      std::format("enum int {{A, B, C, L}} e;\n  {}", kShow);
  const std::string kBlock =
      std::format("if (1) begin : g\n  {}  end\n", kVariable);
  const std::string kInstance =
      "enum int {A, B, C, L} e;\n  c #({8'h0, ~L}) u ();\n";
  for (std::string_view outer :
       {"parameter logic [3:0] L = 3;\nmodule top;\n",
        "package p; parameter logic [3:0] L = 3; endpackage\n"
        "module top;\n  import p::*;\n"}) {
    for (std::string_view body :
         {std::string_view(kTypedef), std::string_view(kVariable),
          std::string_view(kBlock), std::string_view(kInstance)}) {
      SCOPED_TRACE(std::format("{}  {}", outer, body));
      SimFixture f;
      EXPECT_EQ(RunCapture(std::format("module c #(logic [15:0] S = 0);\n"
                                       "  initial $display(\"%h\", S);\n"
                                       "endmodule\n"
                                       "{}  {}endmodule\n",
                                       outer, body),
                           f),
                "fffc\n");
      EXPECT_FALSE(f.has_errors);
    }
  }
}

TEST(ConstantOfAnotherScope, ItsUnknownBitsReadAsZeroAtItsOwnSize) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  parameter logic [3:0] L = 4'b1x1x;\n"
                       "  parameter logic [67:0] W = {4'b1x1x, 64'h5};\n"
                       "endpackage\n"
                       "module top;\n"
                       "  import p::*;\n"
                       "  localparam bit [15:0] S = {8'h0, L, p::L};\n"
                       "  localparam bit [67:0] Z = W;\n"
                       "  initial $display(\"%h %h\", S, Z);\n"
                       "endmodule\n",
                       f),
            "00aa a0000000000000005\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnotherScope, ASpecializationReadsItsOwnUnknownBitsAsZero) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C #(parameter logic [3:0] P = 4'b1x1x);\n"
                       "  localparam bit [3:0] B = P;\n"
                       "endclass\n"
                       "module top;\n"
                       "  logic [C#(4'bz1z1)::B:0] v;\n"
                       "  logic [C#()::B:0] w;\n"
                       "  initial $display(\"%0d %0d\", $bits(v), $bits(w));\n"
                       "endmodule\n",
                       f),
            "6 11\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnotherScope, APackedArrayOfASignedTypeIsUnsigned) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  typedef logic signed [7:0] sb;\n"
                       "  parameter sb B = '1;\n"
                       "  parameter sb [1:0] W = '1;\n"
                       "endpackage\n"
                       "module top;\n"
                       "  localparam int QB = p::B;\n"
                       "  localparam int QW = p::W;\n"
                       "  initial $display(\"%0d %0d\", QB, QW);\n"
                       "endmodule\n",
                       f),
            "-1 65535\n");
  EXPECT_FALSE(f.has_errors);
}

std::string ChainOfConstants(int length, std::string_view step) {
  std::string chain = "parameter A0 = 1;\n";
  for (int i = 1; i <= length; ++i) {
    chain += std::format("parameter A{} = ", i);
    for (char c : step) {
      if (c == '@') {
        chain += std::format("A{}", i - 1);
      } else {
        chain += c;
      }
    }
    chain += ";\n";
  }
  return std::format(
      "package p;\n{0}endpackage\n"
      "module top;\n"
      "  localparam int Q = p::A{1};\n"
      "  initial $display(\"%0d\", Q);\n"
      "endmodule\n",
      chain, length);
}

TEST(ConstantOfAnotherScope, AChainOfConstantsKeepsItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(ChainOfConstants(300, "@ + 1"), f), "301\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnotherScope, AChainNamingEachConstantThriceIsFoldedOnce) {
  SimFixture f;
  EXPECT_EQ(RunCapture(ChainOfConstants(40, "@ + @ - @ + 1"), f), "41\n");
  EXPECT_FALSE(f.has_errors);
}

std::string FourStateChain(std::string_view declare, std::string_view name,
                           std::string_view first) {
  std::string chain =
      std::format("{} logic [31:0] {}0 = {};\n", declare, name, first);
  for (int i = 1; i <= 40; ++i) {
    chain += std::format("{0} logic [31:0] {1}{2} = 2 * {1}{3} - {1}{3} + 1;\n",
                         declare, name, i, i - 1);
  }
  return chain;
}

TEST(ConstantOfAnotherScope, AFourStateChainNamingEachTwiceKeepsItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                std::format(
                    "package p;\n{}endpackage\n"
                    "package q;\n  import p::*;\n{}endpackage\n"
                    "{}"
                    "class C;\n{}endclass\n"
                    "module top;\n"
                    "  localparam logic [31:0] QA = p::A40;\n"
                    "  localparam logic [31:0] QB = q::B40;\n"
                    "  localparam logic [31:0] QU = U40;\n"
                    "  localparam logic [31:0] QC = C::C40;\n"
                    "  initial $display(\"%0d %0d %0d %0d\", QA, QB, QU, QC);\n"
                    "endmodule\n",
                    FourStateChain("parameter", "A", "1"),
                    FourStateChain("parameter", "B", "A40"),
                    FourStateChain("parameter", "U", "2"),
                    FourStateChain("localparam", "C", "3")),
                f),
            "41 81 42 43\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnotherScope, ItsUnknownBitsReadAsZeroThroughATypeParameter) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("package p;\n"
                 "  parameter logic [67:0] L = {4'b1x1x, 64'h5};\n"
                 "endpackage\n"
                 "module c #(parameter type T = logic [67:0],\n"
                 "           parameter T W = 0);\n"
                 "  initial $display(\"%h\", W);\n"
                 "endmodule\n"
                 "module top; c #(.T(bit [67:0]), .W(p::L)) u(); endmodule\n",
                 f),
      "a0000000000000005\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnotherScope, AWideSumOfItInTwoStatesKeepsEveryBit) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  parameter logic [67:0] L = {4'b1010, 64'h5};\n"
                       "endpackage\n"
                       "module top;\n"
                       "  localparam bit [67:0] Z = p::L + 1;\n"
                       "  initial $display(\"%h\", Z);\n"
                       "endmodule\n",
                       f),
            "a0000000000000006\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnotherScope, ANameInItsIndexIsReadInItsOwnScope) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package p;\n"
                       "  parameter A0 = 1;\n"
                       "  parameter A1 = A0 + 1;\n"
                       "  parameter int TAB [4] = '{1, 2, 8, 4};\n"
                       "endpackage\n"
                       "module top;\n"
                       "  localparam A0 = 'x;\n"
                       "  localparam int Q = p::TAB[p::A1];\n"
                       "  initial $display(\"%0d\", Q);\n"
                       "endmodule\n",
                       f),
            "8\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(ConstantOfAnotherScope, ItsTypeIsTheOneItsOwnScopeNames) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "package p;\n"
          "  typedef logic [3:0] t;\n"
          "endpackage\n"
          "package q;\n"
          "  import p::*;\n"
          "  parameter t P = 31;\n"
          "endpackage\n"
          "typedef logic [3:0] u;\n"
          "import p::*;\n"
          "parameter u U = 31;\n"
          "parameter t V = 31;\n"
          "typedef v;\n"
          "typedef logic [3:0] v;\n"
          "parameter v FV = 31;\n"
          "class C;\n"
          "  localparam u CP = 31;\n"
          "  typedef logic [3:0] w;\n"
          "  class I;\n"
          "    localparam w IW = 31;\n"
          "    localparam u IU = 31;\n"
          "  endclass\n"
          "endclass\n"
          "module top;\n"
          "  typedef bit [7:0] t;\n"
          "  typedef bit [7:0] u;\n"
          "  typedef bit [7:0] w;\n"
          "  typedef bit [7:0] v;\n"
          "  localparam int A = q::P + 0;\n"
          "  localparam int B = U + 0;\n"
          "  localparam int D = V + 0;\n"
          "  localparam int E = C::CP + 0;\n"
          "  localparam int G = C::I::IW + 0;\n"
          "  localparam int H = C::I::IU + 0;\n"
          "  localparam int F = FV + 0;\n"
          "  localparam int WA = $bits(q::P);\n"
          "  localparam int WB = $bits(U);\n"
          "  localparam int WD = $bits(V);\n"
          "  initial $display(\"%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d\",\n"
          "                   A, B, D, E, G, H, F, WA, WB, WD);\n"
          "endmodule\n",
          f),
      "15 15 15 15 15 15 15 4 4 4\n");
  EXPECT_FALSE(f.has_errors);
}

constexpr std::string_view kUntypedClassConstants =
    "class B;\n"
    "  localparam L = 11;\n"
    "  parameter Q = 40'hff_0000_0005;\n"
    "  localparam R = 2.5;\n"
    "  localparam S = \"wide\";\n"
    "  localparam N = -3;\n"
    "  localparam signed G = 8'hF0;\n"
    "  localparam signed H = 5.7;\n"
    "  localparam [7:0] W = 300;\n"
    "  localparam int I = 12;\n"
    "  function void show();\n"
    "    $display(\"%0d %0h %.1f %s %0d %0d\", this.L, this.Q, this.R,\n"
    "             this.S, this.N + 4, this.G);\n"
    "  endfunction\n"
    "endclass\n"
    "class D #(parameter P = 5) extends B;\n"
    "  localparam M = P * 2;\n"
    "  localparam K = M + 1;\n"
    "  int seen;\n"
    "  function new();\n"
    "    seen = this.K;\n"
    "  endfunction\n"
    "endclass\n";

TEST(UntypedClassConstantThroughAHandle, HasTheRangeOfItsValue) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kUntypedClassConstants) +
                           "module top;\n"
                           "  B b;\n"
                           "  initial begin\n"
                           "    b = new;\n"
                           "    $display(\"%0d %0h %.1f %s %0d\", b.L, b.Q,\n"
                           "             b.R, b.S, b.N + 4);\n"
                           "    $display(\"%0d %0d %0d\", b.G, b.H, b.L + 1);\n"
                           "    $display(\"%0d %0d %0d\", $bits(b.Q),\n"
                           "             $bits(b.S), $bits(b.G));\n"
                           "    $display(\"%0d %0d\", b.W, b.I);\n"
                           "    b.show();\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "11 ff00000005 2.5 wide 1\n-16 6 12\n40 32 8\n44 12\n"
            "11 ff00000005 2.5 wide 1 -16\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(UntypedClassConstantThroughAHandle, FollowsTheObjectsSpecialization) {
  SimFixture f;
  EXPECT_EQ(RunCapture(std::string(kUntypedClassConstants) +
                           "module top;\n"
                           "  D d;\n"
                           "  D #(7) e;\n"
                           "  initial begin\n"
                           "    d = new;\n"
                           "    e = new;\n"
                           "    $display(\"%0d %0d %0d\", d.M, d.K, d.seen);\n"
                           "    $display(\"%0d %0d %0d\", e.M, e.K, e.seen);\n"
                           "    $display(\"%0d %0d %.1f\", d.L, e.L, e.R);\n"
                           "    e.show();\n"
                           "  end\n"
                           "endmodule\n",
                       f),
            "10 11 11\n14 15 15\n11 11 2.5\n11 ff00000005 2.5 wide 1 -16\n");
  EXPECT_FALSE(f.has_errors);
}

TEST(UntypedClassConstantThroughAHandle, OfANestedClassHasItsValue) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("class O;\n"
                 "  localparam U = 6;\n"
                 "  class I;\n"
                 "    localparam J = U * 13;\n"
                 "  endclass\n"
                 "  I held;\n"
                 "  function new();\n"
                 "    held = new;\n"
                 "  endfunction\n"
                 "  function int read();\n"
                 "    return held.J;\n"
                 "  endfunction\n"
                 "endclass\n"
                 "module top;\n"
                 "  O o;\n"
                 "  initial begin\n"
                 "    o = new;\n"
                 "    $display(\"%0d %0d %0d\", o.U, o.read(), o.held.J);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "6 78 78\n");
  EXPECT_FALSE(f.has_errors);
}

struct HeaderArray {
  std::string_view dims;
  std::string_view value;
  std::string_view actual;
  std::string_view element;
};

void ExpectEachReadIsSet(const HeaderArray& array) {
  SimFixture f;
  const std::string kSource = std::format(
      "class C #(parameter int A {0} = {1});\n"
      "  localparam int E = A{3};\n"
      "  localparam int L {0} = A;\n"
      "  static int s = A{3} * 10;\n"
      "  static int w {0} = A;\n"
      "  static function void of_class();\n"
      "    $display(\"%0d %0d %0d %0d\", E, L{3}, s, w{3});\n"
      "  endfunction\n"
      "  function void of_object();\n"
      "    $display(\"%0d %0d %0d %0d\", E, L{3}, s, w{3});\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  typedef C#({2}) D;\n"
      "  C#() c;\n"
      "  D d;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    d = new;\n"
      "    C#()::of_class();\n"
      "    c.of_object();\n"
      "    $display(\"%0d %0d %0d %0d\", C#()::E, C#()::L{3}, C#()::s,\n"
      "             C#()::w{3});\n"
      "    D::of_class();\n"
      "    d.of_object();\n"
      "    $display(\"%0d %0d %0d %0d\", D::E, D::L{3}, D::s,\n"
      "             D::w{3});\n"
      "  end\n"
      "endmodule\n",
      array.dims, array.value, array.actual, array.element);
  EXPECT_EQ(RunCapture(kSource, f),
            "2 2 20 2\n2 2 20 2\n2 2 20 2\n8 8 80 8\n8 8 80 8\n8 8 80 8\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(ReadsOfAHeaderArray, OfAFixedSizeArrayIsSet) {
  ExpectEachReadIsSet({.dims = "[2]",
                       .value = "'{1, 2}",
                       .actual = "'{7, 8}",
                       .element = "[1]"});
}

TEST(ReadsOfAHeaderArray, OfAQueueIsSet) {
  ExpectEachReadIsSet({.dims = "[$]",
                       .value = "'{1, 2}",
                       .actual = "'{7, 8}",
                       .element = "[1]"});
}

TEST(ReadsOfAHeaderArray, OfADynamicArrayIsSet) {
  ExpectEachReadIsSet({.dims = "[]",
                       .value = "'{1, 2}",
                       .actual = "'{7, 8}",
                       .element = "[1]"});
}

TEST(ReadsOfAHeaderArray, OfAnAssociativeArrayIsSet) {
  ExpectEachReadIsSet({.dims = "[string]",
                       .value = "'{\"a\": 1, \"b\": 2}",
                       .actual = "'{\"a\": 7, \"b\": 8}",
                       .element = "[\"b\"]"});
}

TEST(ReadsOfAHeaderArray, OfAnArrayOfTwoDimensionsIsSet) {
  ExpectEachReadIsSet({.dims = "[2][2]",
                       .value = "'{'{3, 1}, '{4, 2}}",
                       .actual = "'{'{5, 7}, '{6, 8}}",
                       .element = "[1][1]"});
}

TEST(ReadsOfAHeaderArray, InAPackageAndAModuleAreSet) {
  SimFixture f;
  auto out = RunCapture(
      "package p;\n"
      "  class K #(parameter int A [2] = '{1, 2});\n"
      "    localparam int L [2] = A;\n"
      "    static int s = A[1] * 10;\n"
      "    static int r = L[1] + A[0];\n"
      "    static int w [2] = A;\n"
      "    static function void show();\n"
      "      $display(\"%0d %0d %0d %0d\", L[1], s, r, w[1]);\n"
      "    endfunction\n"
      "  endclass\n"
      "endpackage\n"
      "module t;\n"
      "  class M #(parameter int A [2] = '{1, 2});\n"
      "    localparam int L [2] = A;\n"
      "    static int s = A[1] * 10;\n"
      "    static int r = L[1] + A[0];\n"
      "    static int w [2] = A;\n"
      "    static function void show();\n"
      "      $display(\"%0d %0d %0d %0d\", L[1], s, r, w[1]);\n"
      "    endfunction\n"
      "  endclass\n"
      "  initial begin\n"
      "    p::K#()::show();\n"
      "    $display(\"%0d %0d %0d %0d\", p::K#()::L[1], p::K#()::s, "
      "p::K#()::r,\n"
      "             p::K#()::w[1]);\n"
      "    p::K#('{7, 8})::show();\n"
      "    $display(\"%0d %0d %0d %0d\", p::K#('{7, 8})::L[1], p::K#('{7, "
      "8})::s, p::K#('{7, 8})::r,\n"
      "             p::K#('{7, 8})::w[1]);\n"
      "    M#()::show();\n"
      "    $display(\"%0d %0d %0d %0d\", M#()::L[1], M#()::s, M#()::r,\n"
      "             M#()::w[1]);\n"
      "    M#('{7, 8})::show();\n"
      "    $display(\"%0d %0d %0d %0d\", M#('{7, 8})::L[1], M#('{7, 8})::s, "
      "M#('{7, 8})::r,\n"
      "             M#('{7, 8})::w[1]);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2 20 3 2\n"
            "2 20 3 2\n"
            "8 80 15 8\n"
            "8 80 15 8\n"
            "2 20 3 2\n"
            "2 20 3 2\n"
            "8 80 15 8\n"
            "8 80 15 8\n");
}

TEST(ReadsOfAHeaderArray, OfACalledMethodAreSet) {
  SimFixture f;
  auto out = RunCapture(
      "class C #(parameter int A [2] = '{1, 2});\n"
      "  static int s = last();\n"
      "  static int r = sum();\n"
      "  localparam int L [2] = A;\n"
      "  static function int last();\n"
      "    return A[1];\n"
      "  endfunction\n"
      "  static function int sum();\n"
      "    return L[1] + L[0];\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  initial begin\n"
      "    $display(\"%0d %0d\", C#()::s, C#()::r);\n"
      "    $display(\"%0d %0d\", C#('{7, 8})::s, C#('{7, 8})::r);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2 3\n"
            "8 15\n");
}

struct ReadHeaderArray {
  std::string_view type;
  std::string_view dims;
  std::string_view value;
  std::string_view actual;
  std::string_view element;
  std::string_view shown_as;
};

std::string ParameterReads(const ReadHeaderArray& array, SimFixture& f) {
  return RunCapture(
      std::format(
          "class C #(parameter {0} A {1} = {2}, parameter {0} X = A{4});\n"
          "  static function {0} of_class();\n"
          "    return X;\n"
          "  endfunction\n"
          "  function {0} of_object();\n"
          "    return X;\n"
          "  endfunction\n"
          "endclass\n"
          "module t;\n"
          "  typedef C#({3}) D;\n"
          "  C#() c;\n"
          "  D d;\n"
          "  initial begin\n"
          "    c = new;\n"
          "    d = new;\n"
          "    $display(\"{5} {5} {5}\", C#()::of_class(), c.of_object(), "
          "C#()::X);\n"
          "    $display(\"{5} {5} {5}\", D::of_class(), d.of_object(), D::X);\n"
          "  end\n"
          "endmodule\n",
          array.type, array.dims, array.value, array.actual, array.element,
          array.shown_as),
      f);
}

TEST(HeaderParameterSetFromAnArray, OfAFixedSizeArrayIsItsValue) {
  SimFixture f;
  EXPECT_EQ(ParameterReads({.type = "int",
                            .dims = "[2]",
                            .value = "'{1, 2}",
                            .actual = "'{7, 8}",
                            .element = "[1]",
                            .shown_as = "%0d"},
                           f),
            "2 2 2\n8 8 8\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(HeaderParameterSetFromAnArray, OfAQueueIsItsValue) {
  SimFixture f;
  EXPECT_EQ(ParameterReads({.type = "int",
                            .dims = "[$]",
                            .value = "'{1, 2}",
                            .actual = "'{7, 8}",
                            .element = "[1]",
                            .shown_as = "%0d"},
                           f),
            "2 2 2\n8 8 8\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(HeaderParameterSetFromAnArray, OfADynamicArrayIsItsValue) {
  SimFixture f;
  EXPECT_EQ(ParameterReads({.type = "int",
                            .dims = "[]",
                            .value = "'{1, 2}",
                            .actual = "'{7, 8}",
                            .element = "[1]",
                            .shown_as = "%0d"},
                           f),
            "2 2 2\n8 8 8\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(HeaderParameterSetFromAnArray, OfAnAssociativeArrayIsItsValue) {
  SimFixture f;
  EXPECT_EQ(ParameterReads({.type = "int",
                            .dims = "[string]",
                            .value = "'{\"a\": 1, \"b\": 2}",
                            .actual = "'{\"a\": 7, \"b\": 8}",
                            .element = "[\"b\"]",
                            .shown_as = "%0d"},
                           f),
            "2 2 2\n8 8 8\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(HeaderParameterSetFromAnArray, OfAnArrayOfTwoDimensionsIsItsValue) {
  SimFixture f;
  EXPECT_EQ(ParameterReads({.type = "int",
                            .dims = "[2][2]",
                            .value = "'{'{3, 1}, '{4, 2}}",
                            .actual = "'{'{5, 7}, '{6, 8}}",
                            .element = "[1][1]",
                            .shown_as = "%0d"},
                           f),
            "2 2 2\n8 8 8\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(HeaderParameterSetFromAnArray, OfAnArrayOfRealsIsItsValue) {
  SimFixture f;
  EXPECT_EQ(ParameterReads({.type = "real",
                            .dims = "[2]",
                            .value = "'{1.5, 2.5}",
                            .actual = "'{7.5, 8.5}",
                            .element = "[1]",
                            .shown_as = "%0.1f"},
                           f),
            "2.5 2.5 2.5\n8.5 8.5 8.5\n");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
}

TEST(HeaderParameterSetFromAnArray, ThroughAnotherArrayIsItsValue) {
  SimFixture f;
  auto out = RunCapture(
      "class C #(parameter int A [2] = '{1, 2},\n"
      "          parameter int B [2] = '{A[1], A[0]},\n"
      "          parameter int X = B[0],\n"
      "          parameter int W [2] = B,\n"
      "          parameter int Y = W[1]);\n"
      "  static function void show();\n"
      "    $display(\"%0d %0d %0d %0d\", B[0], X, W[1], Y);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  initial begin\n"
      "    C#()::show();\n"
      "    C#('{7, 8})::show();\n"
      "    C#(.B('{7, 8}))::show();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2 2 1 1\n"
            "8 8 7 7\n"
            "7 7 8 8\n");
}

TEST(HeaderParameterSetFromAnArray, OfAnOverrideOfTheModulesNamesIsItsValue) {
  SimFixture f;
  auto out = RunCapture(
      "class C #(parameter int A [2] = '{1, 2},\n"
      "          parameter int N = 5,\n"
      "          parameter int X = A[1],\n"
      "          parameter int Y = A[N - 5]);\n"
      "  static function void show();\n"
      "    $display(\"%0d %0d\", X, Y);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  localparam int N = 30;\n"
      "  localparam int A [2] = '{10, 20};\n"
      "  localparam int M [2] = '{11, 21};\n"
      "  initial begin\n"
      "    C#()::show();\n"
      "    C#('{7, 8})::show();\n"
      "    C#('{N, N + 1}, 6)::show();\n"
      "    C#(M)::show();\n"
      "    C#('{A[1], A[0]})::show();\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2 1\n"
            "8 7\n"
            "31 31\n"
            "21 11\n"
            "10 20\n");
}

TEST(HeaderParameterSetFromAnArray, ReachesWhatReadsTheParameter) {
  SimFixture f;
  auto out = RunCapture(
      "class C #(parameter int A [2] = '{1, 2}, parameter int X = A[1]);\n"
      "  localparam int E = X + 1;\n"
      "  static int s = X * 10;\n"
      "  function void show();\n"
      "    $display(\"%0d %0d\", E, s);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  C#() c;\n"
      "  C#('{7, 8}) d;\n"
      "  initial begin\n"
      "    c = new;\n"
      "    d = new;\n"
      "    c.show();\n"
      "    d.show();\n"
      "    $display(\"%0d %0d\", C#()::E, C#()::s);\n"
      "    $display(\"%0d %0d\", C#('{7, 8})::E, C#('{7, 8})::s);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "3 20\n"
            "9 80\n"
            "3 20\n"
            "9 80\n");
}

TEST(HeaderParameterSetFromAnArray, InAPackageAndAModuleIsItsValue) {
  SimFixture f;
  auto out = RunCapture(
      "package p;\n"
      "  class K #(parameter int A [2] = '{1, 2}, parameter int X = A[1]);\n"
      "    static function int value();\n"
      "      return X;\n"
      "    endfunction\n"
      "  endclass\n"
      "endpackage\n"
      "module t;\n"
      "  class M #(parameter int A [2] = '{1, 2}, parameter int X = A[1]);\n"
      "    static function int value();\n"
      "      return X;\n"
      "    endfunction\n"
      "  endclass\n"
      "  initial begin\n"
      "    $display(\"%0d %0d %0d %0d\", p::K#()::value(), p::K#()::X,\n"
      "             p::K#('{7, 8})::value(), p::K#('{7, 8})::X);\n"
      "    $display(\"%0d %0d %0d %0d\", M#()::value(), M#()::X, M#('{7, "
      "8})::value(),\n"
      "             M#('{7, 8})::X);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(out,
            "2 2 8 8\n"
            "2 2 8 8\n");
}

}  // namespace
