#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"

using namespace delta;

namespace {

TEST(AssignmentExtensionTruncationSim, TruncationDiscardsMSBs) {
  SimFixture f;
  auto* a = RunAndFindVar(
      "module t;\n"
      "  logic [5:0] a;\n"
      "  initial begin\n"
      "    a = 8'hff;\n"
      "  end\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(a, nullptr);

  EXPECT_EQ(a->value.ToUint64(), 0x3Fu);
}

TEST(AssignmentExtensionTruncationSim, TruncationSignedIntoNarrowerSigned) {
  SimFixture f;
  auto* b = RunAndFindVar(
      "module t;\n"
      "  logic signed [4:0] b;\n"
      "  initial begin\n"
      "    b = 8'hff;\n"
      "  end\n"
      "endmodule\n",
      f, "b");
  ASSERT_NE(b, nullptr);

  EXPECT_EQ(b->value.ToUint64(), 0x1Fu);
}

TEST(AssignmentExtensionTruncationSim, ExtensionZeroPadUnsigned) {
  SimFixture f;
  auto* wide = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] wide;\n"
      "  initial begin\n"
      "    wide = 8'hAB;\n"
      "  end\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(wide, nullptr);

  EXPECT_EQ(wide->value.ToUint64(), 0x00ABu);
  EXPECT_EQ(wide->value.width, 16u);
}

TEST(AssignmentExtensionTruncationSim, TruncationTo4Bit) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] narrow;\n"
      "  initial begin\n"
      "    narrow = 32'hABCD;\n"
      "  end\n"
      "endmodule\n",
      f, "narrow");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0xDu);
}

TEST(AssignmentExtensionTruncationSim, NBATruncation) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] narrow;\n"
      "  initial begin\n"
      "    narrow <= 32'hABCD;\n"
      "  end\n"
      "endmodule\n",
      f, "narrow");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xCDu);
}

TEST(AssignmentExtensionTruncationSim, NBAExtension) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [31:0] wide;\n"
      "  initial begin\n"
      "    wide <= 4'hF;\n"
      "  end\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xFu);
  EXPECT_EQ(var->value.width, 32u);
}

TEST(AssignmentExtensionTruncationSim, ContAssignTruncation) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] out;\n"
      "  logic [7:0] in_val = 8'hAB;\n"
      "  assign out = in_val;\n"
      "endmodule\n",
      f, "out");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xBu);
}

TEST(AssignmentExtensionTruncationSim, ContAssignExtension) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [15:0] out;\n"
      "  logic [3:0] in_val = 4'hA;\n"
      "  assign out = in_val;\n"
      "endmodule\n",
      f, "out");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x000Au);
}

TEST(AssignmentExtensionTruncationSim, RhsSizedToLhsWidth) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] wide;\n"
      "  logic [3:0] narrow;\n"
      "  initial begin narrow = 4'hF; wide = narrow; end\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x0Fu);
}

TEST(AssignmentExtensionTruncationSim, SignedRhsSignExtendsToLhs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [7:0] wide;\n"
      "  logic signed [3:0] narrow;\n"
      "  initial begin narrow = -4'sd1; wide = narrow; end\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0xFFu);
}

TEST(AssignmentExtensionTruncationSim, WideRhsTruncated) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] narrow;\n"
      "  logic [7:0] wide;\n"
      "  initial begin wide = 8'hAB; narrow = wide; end\n"
      "endmodule\n",
      f, "narrow");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0xBu);
}

TEST(AssignmentExtensionTruncationSim, SignedRhsToUnsignedLhsSignExtends) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] dst;\n"
      "  logic signed [3:0] src;\n"
      "  initial begin src = -4'sd2; dst = src; end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xFEu);
}

TEST(AssignmentExtensionTruncationSim, UnsignedRhsToSignedLhsZeroExtends) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [7:0] dst;\n"
      "  logic [3:0] src;\n"
      "  initial begin src = 4'hF; dst = src; end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x0Fu);
}

TEST(AssignmentExtensionTruncationSim, SignedPositiveRhsZeroFillsUpperBits) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [7:0] dst;\n"
      "  logic signed [3:0] src;\n"
      "  initial begin src = 4'sb0101; dst = src; end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x05u);
}

TEST(AssignmentExtensionTruncationSim, SameWidthNoExtension) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] dst;\n"
      "  logic [7:0] src;\n"
      "  initial begin src = 8'hA5; dst = src; end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xA5u);
}

TEST(AssignmentExtensionTruncationSim, SignedWideTruncated) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] dst;\n"
      "  logic signed [7:0] src;\n"
      "  initial begin src = -8'sd3; dst = src; end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0xDu);
}

TEST(AssignmentExtensionTruncationSim,
     RhsExpressionSignednessDeterminesExtension) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] dst_signed_rhs;\n"
      "  logic [7:0] dst_unsigned_rhs;\n"
      "  logic [3:0] val;\n"
      "  initial begin\n"
      "    val = 4'hF;\n"
      "    dst_signed_rhs = $signed(val);\n"
      "    dst_unsigned_rhs = val;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* s = f.ctx.FindVariable("dst_signed_rhs");
  auto* u = f.ctx.FindVariable("dst_unsigned_rhs");
  ASSERT_NE(s, nullptr);
  ASSERT_NE(u, nullptr);
  EXPECT_EQ(s->value.ToUint64(), 0xFFu);
  EXPECT_EQ(u->value.ToUint64(), 0x0Fu);
}

TEST(AssignmentExtensionTruncationSim, LhsContextWidensRhsExpression) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a, b;\n"
      "  logic [4:0] sum;\n"
      "  initial begin\n"
      "    a = 4'hF;\n"
      "    b = 4'h1;\n"
      "    sum = a + b;\n"
      "  end\n"
      "endmodule\n",
      f, "sum");
  ASSERT_NE(var, nullptr);
  EXPECT_EQ(var->value.ToUint64(), 0x10u);
}

TEST(AssignmentExtensionTruncationSim, TruncationChangesSignOfResult) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] dst;\n"
      "  logic signed [7:0] src;\n"
      "  initial begin\n"
      "    src = 8'sd120;\n"
      "    dst = src;\n"
      "  end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x8u);
}

TEST(AssignmentExtensionTruncationSim, TruncationToOneBit) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic dst;\n"
      "  initial dst = 8'hFE;\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0u);
}

TEST(AssignmentExtensionTruncationSim, ExtensionOneBitToWide) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] dst;\n"
      "  logic src;\n"
      "  initial begin src = 1'b1; dst = src; end\n"
      "endmodule\n",
      f, "dst");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x01u);
}

TEST(AssignmentExtensionTruncationSim, NBASignedExtension) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [7:0] wide;\n"
      "  logic signed [3:0] narrow;\n"
      "  initial begin\n"
      "    narrow = -4'sd3;\n"
      "    wide <= narrow;\n"
      "  end\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0xFDu);
}

TEST(AssignmentExtensionTruncationSim, ContAssignSignedExtension) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [7:0] wide;\n"
      "  logic signed [3:0] narrow = -4'sd5;\n"
      "  assign wide = narrow;\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0xFBu);
}

TEST(AssignmentExtensionTruncationSim, ContAssignSignedTruncation) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [3:0] narrow;\n"
      "  logic signed [7:0] wide = -8'sd113;\n"
      "  assign narrow = wide;\n"
      "endmodule\n",
      f, "narrow");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0xFu);
}

TEST(AssignmentExtensionTruncationSim, SignedLiteralTruncatedToUnsigned) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [5:0] a;\n"
      "  initial a = 8'sh8f;\n"
      "endmodule\n",
      f, "a");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.ToUint64(), 0x0Fu);
}

TEST(AssignmentExtensionTruncationSim, TruncationDiscardsUnknownMSBs) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] narrow;\n"
      "  initial narrow = 8'bxxxx_0101;\n"
      "endmodule\n",
      f, "narrow");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.width, 4u);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0x5u);
}

TEST(AssignmentExtensionTruncationSim, SignExtensionPropagatesUnknownSignBit) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [7:0] wide;\n"
      "  logic signed [3:0] narrow;\n"
      "  initial begin narrow = 4'bx101; wide = narrow; end\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.width, 8u);
  EXPECT_FALSE(var->value.IsKnown());
  EXPECT_EQ((var->value.words[0].bval >> 4U) & 0xFull, 0xFull);
}

TEST(AssignmentExtensionTruncationSim, WideSignExtensionAcrossWordBoundary) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic signed [71:0] wide;\n"
      "  logic signed [67:0] narrow;\n"
      "  initial begin narrow = 68'hF_FFFF_FFFF_FFFF_FFFF; wide = narrow; end\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.width, 72u);
  ASSERT_GE(var->value.nwords, 2u);
  EXPECT_EQ(var->value.words[0].aval, ~uint64_t{0});
  EXPECT_EQ(var->value.words[0].bval, 0u);
  EXPECT_EQ(var->value.words[1].aval & 0xFFull, 0xFFull);
  EXPECT_EQ(var->value.words[1].bval & 0xFFull, 0u);
}

TEST(AssignmentExtensionTruncationSim, WideTruncationDiscardsHighWord) {
  SimFixture f;
  auto* var = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] narrow;\n"
      "  logic [71:0] wide;\n"
      "  initial begin wide = 72'hFF000000000000000A; narrow = wide; end\n"
      "endmodule\n",
      f, "narrow");
  ASSERT_NE(var, nullptr);

  EXPECT_EQ(var->value.width, 4u);
  EXPECT_TRUE(var->value.IsKnown());
  EXPECT_EQ(var->value.ToUint64(), 0xAu);
}

TEST(AssignmentExtensionTruncationSim, SignFillsEveryBitOfATargetOf100Bits) {
  struct Source {
    const char* type;
    const char* value;
    const char* expected;
  };
  for (const Source& source :
       {Source{"logic signed [7:0]", "-2", "ffffffffffffffffffffffffe\n"},
        Source{"int", "-2", "ffffffffffffffffffffffffe\n"},
        Source{"longint", "-2", "ffffffffffffffffffffffffe\n"},
        Source{"logic signed [7:0]", "'x", "xxxxxxxxxxxxxxxxxxxxxxxxx\n"},
        Source{"logic signed [7:0]", "126", "000000000000000000000007e\n"}}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(std::string("module t;\n  ") + source.type +
                             " b;\n"
                             "  logic [99:0] w;\n"
                             "  initial begin b = " +
                             source.value +
                             "; w = b; $display(\"%h\", w); end\n"
                             "endmodule\n",
                         f),
              source.expected)
        << source.type << " " << source.value;
  }
}

TEST(AssignmentExtensionTruncationSim, DeclarationInitializerTruncates) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] x = 8'hAB;\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.width, 4u);
  EXPECT_EQ(x->value.ToUint64(), 0xBu);
}

TEST(AssignmentExtensionTruncationSim, DeclarationInitializerExtendsUnsigned) {
  SimFixture f;
  auto* y = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] y = 4'hA;\n"
      "endmodule\n",
      f, "y");
  ASSERT_NE(y, nullptr);

  EXPECT_EQ(y->value.width, 8u);
  EXPECT_EQ(y->value.ToUint64(), 0x0Au);
}

TEST(AssignmentExtensionTruncationSim, BuiltinSignedTypeSignExtends) {
  SimFixture f;
  auto* wide = RunAndFindVar(
      "module t;\n"
      "  int wide;\n"
      "  byte narrow;\n"
      "  initial begin narrow = -8'sd3; wide = narrow; end\n"
      "endmodule\n",
      f, "wide");
  ASSERT_NE(wide, nullptr);

  EXPECT_EQ(wide->value.ToUint64(), 0xFFFFFFFDu);
}

TEST(AssignmentExtensionTruncationSim, SizeMismatchAcceptedNotRejected) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [3:0] narrow;\n"
      "  initial narrow = 32'hABCD;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  f.scheduler.Run();
  auto* narrow = f.ctx.FindVariable("narrow");
  ASSERT_NE(narrow, nullptr);

  EXPECT_EQ(narrow->value.ToUint64(), 0xDu);
}

TEST(AssignmentExtensionTruncationSim, FunctionBodyTruncatesToTheTargetWidth) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [31:0] x;\n"
      "  function logic [31:0] f();\n"
      "    logic [5:0] a;\n"
      "    a = 8'hff;\n"
      "    return a;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    x = f();\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 0x3Fu);
}

TEST(AssignmentExtensionTruncationSim, TaskBodyTruncatesToTheTargetWidth) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [31:0] x;\n"
      "  task automatic narrow(output logic [31:0] o);\n"
      "    logic [5:0] a;\n"
      "    a = 8'hff;\n"
      "    o = a;\n"
      "  endtask\n"
      "  initial begin\n"
      "    narrow(x);\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 0x3Fu);
}

TEST(AssignmentExtensionTruncationSim,
     FunctionBodyTruncationKeepsTheHighWordOfAWideTarget) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [63:0] x;\n"
      "  function logic [63:0] f();\n"
      "    logic [39:0] w;\n"
      "    w = 48'hFFFF00000001;\n"
      "    return w;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    x = f();\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 1095216660481ull);
}

TEST(AssignmentExtensionTruncationSim, StringLocalHasNoWidthToTruncateTo) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  int x;\n"
      "  function int f();\n"
      "    string s;\n"
      "    s = \"hi\";\n"
      "    s = \"hello world\";\n"
      "    return s.len();\n"
      "  endfunction\n"
      "  initial begin\n"
      "    x = f();\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 11u);
}

TEST(AssignmentExtensionTruncationSim, BlockDeclarationInitializerTruncates) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] x;\n"
      "  initial begin\n"
      "    static logic [3:0] v = 8'hAB;\n"
      "    x = v;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 0x0Bu);
}

TEST(AssignmentExtensionTruncationSim,
     BlockDeclarationInitializerTruncationKeepsTheHighWord) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [63:0] x;\n"
      "  initial begin\n"
      "    static logic [39:0] w = 48'hFFFF00000001;\n"
      "    x = w;\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 1095216660481ull);
}

TEST(AssignmentExtensionTruncationSim,
     StringBlockDeclarationInitializerHasNoWidthToTruncateTo) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  int x;\n"
      "  initial begin\n"
      "    static string s = \"hello world\";\n"
      "    x = s.len();\n"
      "  end\n"
      "endmodule\n",
      f, "x");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 11u);
}

TEST(AssignmentExtensionTruncationSim,
     TaskBodyArrayElementWriteTruncatesToTheElementWidth) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [3:0] a [0:3];\n"
      "  task put();\n"
      "    a[1] = 8'hFF;\n"
      "  endtask\n"
      "  initial begin\n"
      "    a[1] = 4'h0;\n"
      "    put();\n"
      "  end\n"
      "endmodule\n",
      f, "a[1]");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 0xFu);
}

TEST(AssignmentExtensionTruncationSim,
     FunctionBodyPartSelectWriteReachesOnlyTheSelectedBits) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  function void put();\n"
      "    v[3:0] = 8'hAB;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    v = 8'hF0;\n"
      "    put();\n"
      "  end\n"
      "endmodule\n",
      f, "v");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 0xFBu);
}

TEST(AssignmentExtensionTruncationSim,
     FunctionBodyBitSelectWriteReachesTheSelectedBit) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  function void put();\n"
      "    v[5] = 1'b1;\n"
      "  endfunction\n"
      "  initial begin\n"
      "    v = 8'h00;\n"
      "    put();\n"
      "  end\n"
      "endmodule\n",
      f, "v");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 0x20u);
}

TEST(AssignmentExtensionTruncationSim,
     TaskBodyPartSelectWriteReachesOnlyTheSelectedBits) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "module t;\n"
      "  logic [7:0] v;\n"
      "  task put();\n"
      "    v[7:4] = 8'hAB;\n"
      "  endtask\n"
      "  initial begin\n"
      "    v = 8'h0F;\n"
      "    put();\n"
      "  end\n"
      "endmodule\n",
      f, "v");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 0xBFu);
}

TEST(AssignmentExtensionTruncationSim,
     ClassMethodTaskTruncatesToTheTargetWidth) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "class C;\n"
      "  task put(output logic [7:0] o);\n"
      "    logic [3:0] n;\n"
      "    n = 8'hFF;\n"
      "    o = n;\n"
      "  endtask\n"
      "endclass\n"
      "module t;\n"
      "  logic [7:0] v;\n"
      "  initial begin\n"
      "    C c;\n"
      "    c = new;\n"
      "    v = 8'h00;\n"
      "    c.put(v);\n"
      "  end\n"
      "endmodule\n",
      f, "v");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 0x0Fu);
}

TEST(AssignmentExtensionTruncationSim,
     ClassMethodTaskPartSelectWriteReachesOnlyTheSelectedBits) {
  SimFixture f;
  auto* x = RunAndFindVar(
      "class C;\n"
      "  task put(output logic [7:0] o);\n"
      "    o = 8'hF0;\n"
      "    o[3:0] = 8'hAB;\n"
      "  endtask\n"
      "endclass\n"
      "module t;\n"
      "  logic [7:0] v;\n"
      "  initial begin\n"
      "    C c;\n"
      "    c = new;\n"
      "    v = 8'h00;\n"
      "    c.put(v);\n"
      "  end\n"
      "endmodule\n",
      f, "v");
  ASSERT_NE(x, nullptr);

  EXPECT_EQ(x->value.ToUint64(), 0xFBu);
}

TEST(AssignmentExtensionTruncationSim,
     TheClausesTruncationExamplesGiveTheirValues) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture("module t;\n"
                 "  logic [5:0] a1; logic signed [4:0] b1;\n"
                 "  logic [0:5] a2; logic signed [0:4] b2, c2;\n"
                 "  logic [7:0] a3; logic signed [7:0] b3;\n"
                 "  logic signed [5:0] c3, d3;\n"
                 "  initial begin\n"
                 "    a1 = 8'hff; b1 = 8'hff;\n"
                 "    a2 = 8'sh8f; b2 = 8'sh8f; c2 = -113;\n"
                 "    a3 = 8'hff; c3 = a3; b3 = -113; d3 = b3;\n"
                 "    $display(\"%h %h %h %h %0d %h %h\", a1, b1, a2, b2, c2, "
                 "c3, d3);\n"
                 "  end\n"
                 "endmodule\n",
                 f),
      "3f 1f 0f 0f 15 3f 0f\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentExtensionTruncationSim,
     AnUnknownTopBitIsZeroPaddedUnsignedAndReplicatedSigned) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  logic [3:0] u; logic [7:0] w;\n"
                       "  logic signed [3:0] s; logic signed [7:0] ws;\n"
                       "  initial begin\n"
                       "    u = 4'bx101; w = u; s = 4'bz101; ws = s;\n"
                       "    $display(\"%b %b\", w, ws);\n"
                       "  end\n"
                       "endmodule\n",
                       f),
            "0000x101 zzzzz101\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(AssignmentExtensionTruncationSim,
     AMethodsWriteToAStaticPropertyTakesThePropertysWidth) {
  SimFixture f;
  EXPECT_EQ(
      RunCapture(
          "class D;\n"
          "  static logic [15:0] sl;\n"
          "  logic [15:0] il;\n"
          "  function string t();\n"
          "    string s;\n"
          "    sl = 32'h12345678; il = 32'h12345678;\n"
          "    s = $sformatf(\"%0d %h %0d %h\", $bits(sl), sl, $bits(il),\n"
          "                  il);\n"
          "    sl = '1; il = '1;\n"
          "    s = {s, $sformatf(\" %h %h\", sl, il)};\n"
          "    sl = 'x;\n"
          "    s = {s, $sformatf(\" %h\", sl)};\n"
          "    sl = 16'hFFFF;\n"
          "    sl += 1;\n"
          "    s = {s, $sformatf(\" %h\", sl)};\n"
          "    sl = 4'h9; il = 4'h9;\n"
          "    return {s, $sformatf(\" %h %h\", sl, il)};\n"
          "  endfunction\n"
          "  static function void st(); sl = 32'hABCDEF01; endfunction\n"
          "endclass\n"
          "class P #(int N = 8);\n"
          "  static logic [N-1:0] sp;\n"
          "  static function void w(); sp = 32'h12345678; endfunction\n"
          "endclass\n"
          "module m;\n"
          "  D d;\n"
          "  initial begin\n"
          "    d = new;\n"
          "    $display(\"%s\", d.t());\n"
          "    D::sl = '1;\n"
          "    $display(\"%h\", D::sl);\n"
          "    D::st();\n"
          "    $display(\"%h\", D::sl);\n"
          "    P#()::w();\n"
          "    P#(16)::w();\n"
          "    $display(\"%h %h\", P#()::sp, P#(16)::sp);\n"
          "  end\n"
          "endmodule\n",
          f),
      "16 5678 16 5678 ffff ffff xxxx 0000 0009 0009\nffff\nef01\n78 5678\n");
  EXPECT_FALSE(f.diag.HasErrors());
}

constexpr std::string_view kBareNameClasses =
    "logic [63:0] g;\n"
    "class K #(type T = logic [7:0]);\n"
    "  logic [63:0] a;\n"
    "  logic [63:0] b;\n"
    "  logic [63:0] c;\n"
    "  static logic [63:0] s;\n"
    "  T x;\n"
    "  function new(); b = '1; endfunction\n"
    "  function string t();\n"
    "    string r;\n"
    "    a = 'x;\n"
    "    r = $sformatf(\"%h\", a);\n"
    "    a = '1;\n"
    "    r = {r, $sformatf(\" %h\", a)};\n"
    "    a = 32'hFFFF_FFFF + 32'h1;\n"
    "    c = 32'hFFFF_FFFF + 32'h1;\n"
    "    s = '1;\n"
    "    x = 8'hAB;\n"
    "    return {r, $sformatf(\" %h %h %h %h\", a, c, s, x)};\n"
    "  endfunction\n"
    "  task tk(); a = '1; endtask\n"
    "  function void wg(); g = '1; endfunction\n"
    "  function string loc();\n"
    "    logic [7:0] a;\n"
    "    a = '1;\n"
    "    return $sformatf(\"%h %h\", a, this.a);\n"
    "  endfunction\n"
    "endclass\n"
    "class E extends K;\n"
    "  function void te(); a = '1; endfunction\n"
    "endclass\n";

constexpr std::string_view kBareNameModuleBody =
    "  logic [31:0] a;\n"
    "  logic [7:0] b;\n"
    "  logic [15:0] s;\n"
    "  logic [3:0] x;\n"
    "  K k;\n"
    "  E e;\n"
    "  initial begin\n"
    "    k = new;\n"
    "    $display(\"%s\", k.t());\n"
    "    $display(\"%h\", k.b);\n"
    "    k.a = 0;\n"
    "    k.tk();\n"
    "    $display(\"%h\", k.a);\n"
    "    k.a = 0;\n"
    "    $display(\"%s\", k.loc());\n"
    "    e = new;\n"
    "    e.a = 0;\n"
    "    e.te();\n"
    "    $display(\"%h\", e.a);\n"
    "    k.a = 0;\n"
    "    k.a = '1;\n"
    "    $display(\"%h %h %h %h %h\", k.a, a, b, s, x);\n"
    "    k.wg();\n"
    "    $display(\"%h\", g);\n"
    "  end\n"
    "endmodule\n";

TEST(AssignmentExtensionTruncationSim,
     AMethodsWriteToAPropertyByItsBareNameTakesThePropertysWidth) {
  const std::string kClasses(kBareNameClasses);
  const std::string kPlaces[] = {
      kClasses + "module m;\n",
      "package pk;\n" + kClasses + "endpackage\nmodule m;\n  import pk::*;\n",
      "module m;\n" + kClasses,
  };
  for (const std::string& place : kPlaces) {
    const std::string kSource = place + std::string(kBareNameModuleBody);
    SCOPED_TRACE(kSource);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSource, f),
              "xxxxxxxxxxxxxxxx ffffffffffffffff 0000000100000000 "
              "0000000100000000 ffffffffffffffff ab\n"
              "ffffffffffffffff\n"
              "ffffffffffffffff\n"
              "ff 0000000000000000\n"
              "ffffffffffffffff\n"
              "ffffffffffffffff xxxxxxxx xx xxxx x\n"
              "ffffffffffffffff\n");
    EXPECT_FALSE(f.diag.HasErrors());
  }
}

}  // namespace
