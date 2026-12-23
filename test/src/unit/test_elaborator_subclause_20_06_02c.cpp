#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string InterfaceClassMessage(const char* name) {
  return std::string(
             "'$bits' shall not be applied to interface class object '") +
         name + "'";
}

TEST(BitsRestrictions,
     DISABLED_AnInterfaceClassHandleInAClassMethodIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "interface class IC;\n"
      "endclass\n"
      "class Plain;\n"
      "endclass\n"
      "class Holder;\n"
      "  IC h;\n"
      "  Plain p;\n"
      "  function int width();\n"
      "    IC l;\n"
      "    return $bits(h) + $bits(l) + $bits(p);\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), InterfaceClassMessage("h"),
                            10, "20.6.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), InterfaceClassMessage("l"),
                            10, "20.6.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

std::string DynamicTypeMessage(const char* name) {
  return std::string(
             "'$bits' cannot be applied directly to dynamically sized "
             "type '") +
         name + "'";
}

TEST(BitsRestrictions, DISABLED_AnAssociativeArrayTypedefIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef byte ai[int];\n"
      "  typedef byte as[string];\n"
      "  typedef byte aw[*];\n"
      "  typedef byte fx[4];\n"
      "  int a, b, c, d;\n"
      "  initial begin\n"
      "    a = $bits(ai);\n"
      "    b = $bits(as);\n"
      "    c = $bits(aw);\n"
      "    d = $bits(fx);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicTypeMessage("ai"), 8,
                            "20.6.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicTypeMessage("as"), 9,
                            "20.6.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicTypeMessage("aw"), 10,
                            "20.6.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(
    BitsRestrictions,
    DISABLED_ADynamicallySizedTypedefInAClassMethodOrPackageFunctionIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class C;\n"
      "  typedef int qt[$];\n"
      "  typedef int ft[2];\n"
      "  function int w();\n"
      "    return $bits(qt) + $bits(ft);\n"
      "  endfunction\n"
      "endclass\n"
      "package pk;\n"
      "  typedef int dt[];\n"
      "  function int w();\n"
      "    return $bits(dt);\n"
      "  endfunction\n"
      "endpackage\n"
      "module t;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicTypeMessage("qt"), 5,
                            "20.6.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicTypeMessage("dt"), 11,
                            "20.6.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

std::string DynamicFunctionMessage(const char* name) {
  return std::string("'$bits' shall not enclose function '") + name +
         "' whose return type is dynamically sized";
}

TEST(BitsRestrictions,
     DISABLED_AFunctionReturningADynamicallySizedTypeIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  typedef int dt[];\n"
      "  typedef int at[string];\n"
      "  function dt mkd();\n"
      "    return dt'{1};\n"
      "  endfunction\n"
      "  function at mka();\n"
      "    at r;\n"
      "    return r;\n"
      "  endfunction\n"
      "  function string mks();\n"
      "    return \"a\";\n"
      "  endfunction\n"
      "  function int mki();\n"
      "    return 1;\n"
      "  endfunction\n"
      "  int a, b, c, d;\n"
      "  initial begin\n"
      "    a = $bits(mkd());\n"
      "    b = $bits(mka());\n"
      "    c = $bits(mks());\n"
      "    d = $bits(mki());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicFunctionMessage("mkd"),
                            19, "20.6.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicFunctionMessage("mka"),
                            20, "20.6.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicFunctionMessage("mks"),
                            21, "20.6.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(
    BitsRestrictions,
    DISABLED_ADynamicallySizedCallInAClassOrToAMethodOrPackageFunctionIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "package pk;\n"
      "  function string ps();\n"
      "    return \"a\";\n"
      "  endfunction\n"
      "endpackage\n"
      "class C;\n"
      "  typedef int qt[$];\n"
      "  function qt mq();\n"
      "    return {};\n"
      "  endfunction\n"
      "  static function string ms();\n"
      "    return \"a\";\n"
      "  endfunction\n"
      "  function int w();\n"
      "    return $bits(mq());\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "  int a, b;\n"
      "  initial begin\n"
      "    a = $bits(C::ms());\n"
      "    b = $bits(pk::ps());\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicFunctionMessage("mq"),
                            15, "20.6.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicFunctionMessage("ms"),
                            21, "20.6.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), DynamicFunctionMessage("ps"),
                            22, "20.6.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(BitsArguments, NoArgumentOrTwoArgumentsIsReported) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "module t;\n"
      "  typedef int q_t [$]; logic [3:0] a, b;\n"
      "  int x, y;\n"
      "  initial begin\n"
      "    x = $bits();\n"
      "    y = $bits(a, b);\n"
      "    x = $bits(a, @(posedge x));\n"
      "  end\n"
      "endmodule\n",
      f);
  for (uint32_t line : {5u, 6u, 7u}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "$bits takes exactly one argument", line,
                              "20.6.2"))
        << "line " << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(BitsArguments, OneExpressionOrOneTypeIsAccepted) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic [3:0] a;\n"
             "  int x, y;\n"
             "  initial begin\n"
             "    x = $bits(a);\n"
             "    y = $bits(logic [7:0]);\n"
             "  end\n"
             "endmodule\n"));
}

TEST(BitsConstant, DISABLED_AConversionFunctionsResultIsAConstantSize) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  localparam int A = $bits($realtobits(1.0));\n"
      "  localparam int B = $bits($bitstoreal(64'h0));\n"
      "  localparam int C = $bits($shortrealtobits(1.0));\n"
      "  localparam int D = $bits($bitstoshortreal(32'h0));\n"
      "  localparam int E = $bits($rtoi(1.0));\n"
      "  logic [$bits($realtobits(1.0)) - 1 : 0] v;\n"
      "  localparam int V = $bits(v);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "A"), 64);
  EXPECT_EQ(ParamValue(design, "B"), 64);
  EXPECT_EQ(ParamValue(design, "C"), 32);
  EXPECT_EQ(ParamValue(design, "D"), 32);
  EXPECT_EQ(ParamValue(design, "E"), 32);
  EXPECT_EQ(ParamValue(design, "V"), 64);
}

TEST(BitsConstant, DISABLED_AClassSpecializationTakesBitsAsItsValueArgument) {
  EXPECT_TRUE(
      ElabOk("class K;\n"
             "  typedef byte inner;\n"
             "endclass\n"
             "class Y #(int P = 0);\n"
             "endclass\n"
             "typedef byte bt;\n"
             "module top #(type T = K);\n"
             "  Y #($bits(type(K::inner))) y1;\n"
             "  Y #($bits(type(bt))) y2;\n"
             "  Y #($bits(T)) y3;\n"
             "  Y #($bits(K::inner)) y4;\n"
             "endmodule\n"));
}

TEST(BitsConstant, BitsOfARealVariableIsAConstantOfItsFormatsWidth) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef real rt;\n"
      "  real r;\n"
      "  shortreal s;\n"
      "  realtime q;\n"
      "  rt t;\n"
      "  real ra [3];\n"
      "  localparam int R = $bits(r);\n"
      "  localparam int S = $bits(s);\n"
      "  localparam int Q = $bits(q);\n"
      "  localparam int T = $bits(t);\n"
      "  localparam int RA = $bits(ra);\n"
      "  logic [$bits(r) - 1 : 0] v;\n"
      "  localparam int V = $bits(v);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "R"), 64);
  EXPECT_EQ(ParamValue(design, "S"), 32);
  EXPECT_EQ(ParamValue(design, "Q"), 64);
  EXPECT_EQ(ParamValue(design, "T"), 64);
  EXPECT_EQ(ParamValue(design, "RA"), 192);
  EXPECT_EQ(ParamValue(design, "V"), 64);
}

constexpr std::string_view kNotBitStream =
    "'$bits' takes only an operand of a bit-stream type, and this one is or "
    "holds ";

std::string NotBitStreamMessage(std::string_view held) {
  return std::string(kNotBitStream) + std::string(held);
}

TEST(BitsRestrictions, AnEventChandleOrVirtualInterfaceOperandIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "interface I;\n"
      "  logic s;\n"
      "endinterface\n"
      "module m;\n"
      "  typedef event ev_t;\n"
      "  typedef chandle ch_t;\n"
      "  typedef struct { int a; event e; } se_t;\n"
      "  typedef struct { int a; ch_t c; } sc_t;\n"
      "  typedef struct { int a; struct { int b; event e; } in; } sn_t;\n"
      "  event e;\n"
      "  chandle ch;\n"
      "  ev_t te;\n"
      "  event ea [2];\n"
      "  virtual I vi;\n"
      "  se_t s;\n"
      "  sc_t sc;\n"
      "  sn_t sn;\n"
      "  se_t sa [2];\n"
      "  int w;\n"
      "  localparam int PE = $bits(e);\n"
      "  localparam int PC = $bits(ch);\n"
      "  localparam int PT = $bits(ev_t);\n"
      "  localparam int PV = $bits(vi);\n"
      "  initial begin\n"
      "    w = $bits(e);\n"
      "    w = $bits(ch);\n"
      "    w = $bits(event);\n"
      "    w = $bits(chandle);\n"
      "    w = $bits(te);\n"
      "    w = $bits(ch_t);\n"
      "    w = $bits(ea);\n"
      "    w = $bits(ea[1]);\n"
      "    w = $bits(vi);\n"
      "    w = $bits(virtual I);\n"
      "    w = $bits(s);\n"
      "    w = $bits(s.e);\n"
      "    w = $bits(sc);\n"
      "    w = $bits(sn);\n"
      "    w = $bits(sn.in.e);\n"
      "    w = $bits(sa[1].e);\n"
      "    w = $bits(type(e));\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(), NotBitStreamMessage("an event"),
                 {20, 22, 25, 27, 29, 31, 32, 35, 36, 38, 39, 40, 41},
                 "20.6.2");
  ExpectErrorsOn(f.diag.Diagnostics(), NotBitStreamMessage("a chandle"),
                 {21, 26, 28, 30, 37}, "20.6.2");
  ExpectErrorsOn(f.diag.Diagnostics(),
                 NotBitStreamMessage("a virtual interface"), {23, 33, 34},
                 "20.6.2");
}

TEST(BitsRestrictions, ABitStreamOperandBesideThemIsNotReported) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  typedef struct { int a; byte b; } st_t;\n"
      "  typedef struct { int a; struct { int b; } in; } sn_t;\n"
      "  class C;\n"
      "    int x;\n"
      "    C n;\n"
      "  endclass\n"
      "  int i;\n"
      "  logic [7:0] la [2];\n"
      "  st_t s;\n"
      "  sn_t sn;\n"
      "  C h;\n"
      "  wire [3:0] nw;\n"
      "  localparam int PI = $bits(i);\n"
      "  localparam int PL = $bits(la);\n"
      "  localparam int PS = $bits(st_t);\n"
      "  localparam int PP = $bits(PI);\n"
      "  int w;\n"
      "  initial begin\n"
      "    w = $bits(i);\n"
      "    w = $bits(s);\n"
      "    w = $bits(s.a);\n"
      "    w = $bits(sn.in.b);\n"
      "    w = $bits(la[1]);\n"
      "    w = $bits(int);\n"
      "    w = $bits(type(i + 1));\n"
      "    w = $bits(h.x);\n"
      "    w = $bits(h.n.x);\n"
      "    w = $bits(nw);\n"
      "    $display(\"%0d\", $bits(i));\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  for (uint32_t line = 14; line <= 30; ++line) {
    EXPECT_FALSE(
        ReportedError(f.diag.Diagnostics(), kNotBitStream, line, "20.6.2"))
        << line;
  }
  EXPECT_EQ(ParamValue(design, "PI"), 32);
  EXPECT_EQ(ParamValue(design, "PL"), 16);
}

TEST(BitsRestrictions, AFormalOrLocalIsJudgedByItsOwnType) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int e;\n"
      "  int w;\n"
      "  function automatic int f(input event fe);\n"
      "    return $bits(fe);\n"
      "  endfunction\n"
      "  initial begin\n"
      "    event le;\n"
      "    w = $bits(le);\n"
      "    w = $bits(e);\n"
      "  end\n"
      "  initial begin\n"
      "    chandle e;\n"
      "    w = $bits(e);\n"
      "  end\n"
      "endmodule\n",
      f);
  ExpectErrorsOn(f.diag.Diagnostics(), NotBitStreamMessage("an event"), {5, 9},
                 "20.6.2");
  ExpectErrorsOn(f.diag.Diagnostics(), NotBitStreamMessage("a chandle"), {14},
                 "20.6.2");
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), kNotBitStream, 10, "20.6.2"));
}

TEST(BitsRestrictions, BitsOfAnAssociativeConstantIsNoConstant) {
  ElabFixture f;
  ElaborateSrc(
      "module m #(parameter int H [int] = '{3: 8});\n"
      "  typedef byte key_t;\n"
      "  localparam int N = 2;\n"
      "  localparam int K [key_t] = '{9: 1};\n"
      "  localparam int L [2][int] = '{'{1: 2}, '{3: 4}};\n"
      "  localparam int M [N][int] = '{'{1: 2}, '{3: 4}};\n"
      "  localparam int BH = $bits(H);\n"
      "  localparam int BK = $bits(K);\n"
      "  localparam int BL = $bits(L);\n"
      "  localparam int BM = $bits(M);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'BH' initializer is not a constant expression", 7, "6.20.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'BK' initializer is not a constant expression", 8, "6.20.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'BL' initializer is not a constant expression", 9, "6.20.4"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "localparam 'BM' initializer is not a constant expression",
                    10, "6.20.4"));
}

TEST(BitsRestrictions, BitsOfAConstantSizedByANameIsConstant) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  localparam int N = 2;\n"
      "  localparam int F [N] = '{1, 2};\n"
      "  localparam int B = $bits(F);\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "B"), 64);
}

TEST(BitsRestrictions, BitsOfAStringConstantIsNoConstant) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef string str_t;\n"
      "  localparam string S = \"abc\";\n"
      "  localparam str_t N = \"abc\";\n"
      "  localparam real R = 1.5;\n"
      "  int v;\n"
      "  localparam int BS = $bits(S);\n"
      "  localparam int BN = $bits(N);\n"
      "  localparam int BR = $bits(R) + v;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'BS' initializer is not a constant expression", 7, "6.20.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'BN' initializer is not a constant expression", 8, "6.20.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "localparam 'BR' initializer is not a constant expression", 9, "6.20.4"));
}

TEST(BitsRestrictions, BitsOfACallReturningAFixedSizeTypeIsAccepted) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  typedef int qt[$];\n"
             "  class C;\n"
             "    function int f(); return 1; endfunction\n"
             "  endclass\n"
             "  C h;\n"
             "  function int g(); return 1; endfunction\n"
             "  int w;\n"
             "  initial begin\n"
             "    w = $bits(h.f());\n"
             "    w = $bits(g());\n"
             "  end\n"
             "endmodule\n"));
}

}  // namespace
