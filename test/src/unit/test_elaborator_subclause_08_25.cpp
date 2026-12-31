#include <gtest/gtest.h>

#include <initializer_list>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_child_instance.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

TEST(ParameterizedClassElaboration, ValueParamClassOk) {
  EXPECT_TRUE(
      ElabOk("class stack #(parameter int DEPTH = 8);\n"
             "  int data;\n"
             "endclass\n"
             "module m;\n"
             "  stack s;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, TypeParamClassOk) {
  EXPECT_TRUE(
      ElabOk("class container #(type T = int);\n"
             "  T data;\n"
             "endclass\n"
             "module m;\n"
             "  container c;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, MultipleParamsOk) {
  EXPECT_TRUE(ElabOk(
      "class fifo #(parameter int WIDTH = 8, parameter int DEPTH = 16);\n"
      "  bit [WIDTH-1:0] data;\n"
      "endclass\n"
      "module m;\n"
      "  fifo f;\n"
      "endmodule\n"));
}

TEST(ParameterizedClassElaboration, ParamClassExtendsBaseOk) {
  EXPECT_TRUE(
      ElabOk("class Base;\n"
             "  int x;\n"
             "endclass\n"
             "class Derived #(parameter int N = 4) extends Base;\n"
             "  int y;\n"
             "endclass\n"
             "module m;\n"
             "  Derived d;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, ParamClassExtendsParamBaseOk) {
  EXPECT_TRUE(
      ElabOk("class C #(type T = int);\n"
             "  T data;\n"
             "endclass\n"
             "class D #(type P = int) extends C;\n"
             "  P extra;\n"
             "endclass\n"
             "module m;\n"
             "  D d;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, DefaultSpecializationOk) {
  EXPECT_TRUE(
      ElabOk("class stack #(type T = int);\n"
             "  T items;\n"
             "endclass\n"
             "module m;\n"
             "  stack is_default;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, TypedefSpecializationOk) {
  EXPECT_TRUE(
      ElabOk("class vector #(int size = 1);\n"
             "  bit [size-1:0] a;\n"
             "endclass\n"
             "typedef vector#(4) Vfour;\n"
             "module m;\n"
             "  Vfour v;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, ExtendsParameterizedBaseOk) {
  EXPECT_TRUE(
      ElabOk("class C #(type T = bit);\n"
             "  T data;\n"
             "endclass\n"
             "class D #(type P = real) extends C #(integer);\n"
             "  P extra;\n"
             "endclass\n"
             "module m;\n"
             "  D d;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, ExtendsBaseForwardingTypeParamOk) {
  EXPECT_TRUE(
      ElabOk("class C #(type T = bit);\n"
             "  T data;\n"
             "endclass\n"
             "class D #(type P = real) extends C #(P);\n"
             "  P extra;\n"
             "endclass\n"
             "module m;\n"
             "  D d;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, TypeParamAsBaseClassOk) {
  EXPECT_TRUE(
      ElabOk("class C #(type T = bit);\n"
             "endclass\n"
             "class D #(type P = C#(real)) extends P;\n"
             "endclass\n"
             "module m;\n"
             "  D d;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, MixedTypeAndValueParamsOk) {
  EXPECT_TRUE(
      ElabOk("class C #(type T = int, parameter int N = 8);\n"
             "  T data;\n"
             "  bit [N-1:0] flags;\n"
             "endclass\n"
             "module m;\n"
             "  C c;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, ExplicitDefaultSpecializationOk) {
  EXPECT_TRUE(
      ElabOk("class C #(int p = 1);\n"
             "  int data;\n"
             "endclass\n"
             "module m;\n"
             "  C #() obj;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, StructTypeParamOk) {
  EXPECT_TRUE(
      ElabOk("typedef struct { int x; int y; } point_t;\n"
             "class container #(type T = point_t);\n"
             "  T value;\n"
             "endclass\n"
             "module m;\n"
             "  container c;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, ClassAsTypeParamArgOk) {
  EXPECT_TRUE(
      ElabOk("class Packet;\n"
             "  int data;\n"
             "endclass\n"
             "class stack #(type T = int);\n"
             "  T items;\n"
             "endclass\n"
             "module m;\n"
             "  stack #(Packet) ps;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, StaticMemberInParamClassOk) {
  EXPECT_TRUE(
      ElabOk("class vector #(int size = 1);\n"
             "  bit [size-1:0] a;\n"
             "  static int count = 0;\n"
             "endclass\n"
             "module m;\n"
             "  vector #(10) v;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, MultipleSpecializationsOk) {
  EXPECT_TRUE(
      ElabOk("class vector #(int size = 1);\n"
             "  bit [size-1:0] a;\n"
             "endclass\n"
             "module m;\n"
             "  vector #(8) v8;\n"
             "  vector #(16) v16;\n"
             "  vector #(32) v32;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, TypedefChainedSpecializationOk) {
  EXPECT_TRUE(
      ElabOk("class vector #(int size = 1);\n"
             "  bit [size-1:0] a;\n"
             "endclass\n"
             "typedef vector#(4) Vfour;\n"
             "class stack #(type T = int);\n"
             "  T items;\n"
             "endclass\n"
             "typedef stack#(Vfour) Stack4;\n"
             "module m;\n"
             "  Stack4 s;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, NoDefaultSpecializationUnadornedIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class D #(int p);\n"
      "  int data;\n"
      "endclass\n"
      "module m;\n"
      "  D obj;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "has no default specialization; parameter", 5,
                            "8.25"));
}

TEST(ParameterizedClassElaboration, ExplicitOverrideForNoDefaultClassOk) {
  EXPECT_TRUE(
      ElabOk("class D #(int p);\n"
             "  int data;\n"
             "endclass\n"
             "module m;\n"
             "  D #(4) obj;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, MixedDefaultPartialOverrideOk) {
  EXPECT_TRUE(
      ElabOk("class C #(int a, int b = 2);\n"
             "  int data;\n"
             "endclass\n"
             "module m;\n"
             "  C #(5) c;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, NamedTypeArgumentReachesTheFormalItNames) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class Buf #(type T1 = int, type T2 = bit);\n"
      "  typedef T2 elem_t;\n"
      "endclass\n"
      "module m;\n"
      "  Buf#(.T2(byte))::elem_t v;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ExpectVariableWidth(FindModule(design, "m"), "v", 8u);
}

TEST(ParameterizedClassElaboration,
     OmittedNamedTypeArgumentKeepsItsDeclaredDefault) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class Buf #(type T1 = int, type T2 = bit);\n"
      "  typedef T2 elem_t;\n"
      "endclass\n"
      "module m;\n"
      "  Buf#(.T1(byte))::elem_t v;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ExpectVariableWidth(FindModule(design, "m"), "v", 1u);
}

TEST(ParameterizedClassElaboration,
     NamedTypeArgumentsResolveOutOfDeclarationOrder) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class Buf #(type T1 = int, type T2 = bit);\n"
      "  typedef T2 elem_t;\n"
      "endclass\n"
      "module m;\n"
      "  Buf#(.T2(byte), .T1(shortint))::elem_t v;\n"
      "endmodule\n",
      f, "m");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  ExpectVariableWidth(FindModule(design, "m"), "v", 8u);
}

TEST(ParameterizedClassElaboration,
     NamedArgumentNamingNoClassParameterIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class Buf #(type T1 = int, type T2 = bit);\n"
      "  typedef T2 elem_t;\n"
      "endclass\n"
      "module m;\n"
      "  Buf#(.Nope(byte))::elem_t v;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'Buf' has no parameter 'Nope'", 5,
                            "23.10.2.2"));
}

TEST(ParameterizedClassElaboration, NamedClassParameterAssignedTwiceIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class Buf #(type T1 = int, type T2 = bit);\n"
      "  typedef T2 elem_t;\n"
      "endclass\n"
      "module m;\n"
      "  Buf#(.T2(byte), .T2(shortint))::elem_t v;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parameter 'T2' of class 'Buf' is assigned more "
                            "than once",
                            5, "23.10.2.2"));
}

TEST(ParameterizedClassElaboration,
     NonConstantValueArgumentInDeclarationIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int P = 1);\n"
      "  int data;\n"
      "endclass\n"
      "module m;\n"
      "  int v;\n"
      "  C#(v) c;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'C' parameter override is not a constant", 6,
                            "23.10.2"));
}

TEST(ParameterizedClassElaboration,
     ConstantLocalparamValueArgumentInDeclarationOk) {
  EXPECT_TRUE(
      ElabOk("class C #(int P = 1);\n"
             "  int data;\n"
             "endclass\n"
             "module m;\n"
             "  localparam int K = 4;\n"
             "  C#(K) c;\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration, NonConstantValueArgumentInExtendsIsError) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int P = 1);\n"
      "  int data;\n"
      "endclass\n"
      "module m;\n"
      "  int v;\n"
      "  class D extends C#(v);\n"
      "  endclass\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'C' parameter override is not a constant", 6,
                            "23.10.2"));
}

TEST(ParameterizedClassElaboration, ForwardedFormalValueArgumentInExtendsOk) {
  EXPECT_TRUE(
      ElabOk("class C #(int P = 1);\n"
             "  int data;\n"
             "endclass\n"
             "class D #(int N = 4) extends C#(N);\n"
             "endclass\n"));
}

TEST(ParameterizedClassElaboration, ModuleLocalparamValueArgumentInExtendsOk) {
  EXPECT_TRUE(
      ElabOk("class C #(int P = 1);\n"
             "  int data;\n"
             "endclass\n"
             "module m;\n"
             "  localparam int K = 4;\n"
             "  class D extends C#(K);\n"
             "  endclass\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration,
     RealParameterSetFromAnotherIsAConstantArgumentInExtends) {
  EXPECT_TRUE(
      ElabOk("class C #(real R = 0.5);\n"
             "  int data;\n"
             "endclass\n"
             "module m;\n"
             "  parameter real A = 1.5;\n"
             "  parameter real B = A;\n"
             "  class D extends C#(B);\n"
             "  endclass\n"
             "endmodule\n"));
}

TEST(ParameterizedClassElaboration,
     ParameterThroughASpecializationFoldsWithItsParameters) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C #(int W = 8, int M = W * 2);\n"
      "  localparam int N = W * 2;\n"
      "endclass\n"
      "module m;\n"
      "  localparam int X = C#(4)::N;\n"
      "  localparam int Y = C#()::N;\n"
      "  localparam int Z = C#(.W(3))::N;\n"
      "  localparam int A = C#(4)::M;\n"
      "  localparam int B = C#(4, 5)::M;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(ParamValue(design, "X"), 8);
  EXPECT_EQ(ParamValue(design, "Y"), 16);
  EXPECT_EQ(ParamValue(design, "Z"), 6);
  EXPECT_EQ(ParamValue(design, "A"), 8);
  EXPECT_EQ(ParamValue(design, "B"), 5);
}

TEST(ParameterizedClassElaboration, ParameterArrayOfConstantsOk) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(parameter int P[2] = '{3, 4});\n"
      "  parameter int A[2] = '{1, 2};\n"
      "  localparam int M[2][2] = '{'{1, 2}, '{3, 4}};\n"
      "  localparam real R[2] = '{1.5, 0.25};\n"
      "  localparam int K[3] = '{default: 7};\n"
      "  localparam int B[2] = A;\n"
      "endclass\n"
      "module m;\n"
      "  C c;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParameterizedClassElaboration, ParameterArrayItemNotConstantIsError) {
  ElabFixture f;
  ElaborateSrc(
      "int g;\n"
      "class C;\n"
      "  parameter int A[2] = '{1, g};\n"
      "endclass\n"
      "module m;\n"
      "  C c;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class parameter 'A' value is not a constant "
                            "expression",
                            3, "6.20.2"));
}

TEST(ParameterizedClassElaboration, TypeParameterWithoutDefaultHasNoDefault) {
  ElabFixture f;
  ElaborateSrc(
      "class D #(type T);\n"
      "  T x;\n"
      "endclass\n"
      "module m;\n"
      "  D obj;\n"
      "  D #(int) ok;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "parameterized class 'D' has no default "
                            "specialization; parameter 'T' has no default "
                            "value",
                            5, "8.25"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "has no default", 6, "8.25"));
}

TEST(ParameterizedClassElaboration, NoDefaultSpecializationInEveryDeclaration) {
  ElabFixture f;
  ElaborateSrc(
      "class D #(int p);\n"
      "endclass\n"
      "class H;\n"
      "  D prop;\n"
      "  function D get(D arg); return arg; endfunction\n"
      "  D #(3) ok;\n"
      "endclass\n"
      "class E extends D; endclass\n"
      "typedef D d_t;\n"
      "D cu_var;\n"
      "package q;\n"
      "  D pkg_var;\n"
      "endpackage\n"
      "module m;\n"
      "  initial begin D blk; end\n"
      "endmodule\n",
      f);
  for (const int kLine : {4, 5, 8, 9, 10, 12, 15}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "parameterized class 'D' has no default "
                              "specialization; parameter 'p' has no default "
                              "value",
                              kLine, "8.25"))
        << kLine;
  }
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "has no default", 6, "8.25"));
}

TEST(ParameterizedClassElaboration, ABaseResolvingToNoClassIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "typedef int T;\n"
      "class B; endclass\n"
      "typedef B b_t;\n"
      "class A extends Nonexistent; endclass\n"
      "class X extends T; endclass\n"
      "class Y extends b_t; endclass\n"
      "class M extends mailbox #(int); endclass\n"
      "class C #(int N = 1, type P = int) extends P; endclass\n"
      "module m;\n"
      "  C c;\n"
      "  C #(1, B) cb;\n"
      "  G g;\n"
      "endmodule\n"
      "class G #(type Q) extends Q; endclass\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(
      diags, "class 'A' extends 'Nonexistent', which nothing declares", 4,
      "8.13"));
  EXPECT_TRUE(ReportedError(
      diags, "class 'X' extends 'T', a typedef of a type that is no class", 5,
      "8.25"));
  const char* const kSpecialization =
      "this specialization of 'C' gives its type parameter 'P', the class it "
      "extends, a type that is no class";
  EXPECT_TRUE(ReportedError(diags, kSpecialization, 10, "8.25"));
  EXPECT_FALSE(ReportedError(diags, kSpecialization, 11, "8.25"));
  EXPECT_TRUE(ReportedError(diags,
                            "parameterized class 'G' has no default "
                            "specialization; parameter 'Q' has no default "
                            "value",
                            12, "8.25"));
  EXPECT_TRUE(ReportedError(
      diags, "declaration of type 'G' does not precede this reference to it",
      12, "6.18"));
  EXPECT_FALSE(ReportedError(diags, "this specialization of 'G'", 12, "8.25"));
  for (const int kLine : {6, 7, 8}) {
    EXPECT_FALSE(ReportedError(diags, "extends", kLine, "8.13")) << kLine;
    EXPECT_FALSE(ReportedError(diags, "extends", kLine, "8.25")) << kLine;
  }
}

const char* const kNonMatchingSpecializationSrc =
    "class vector #(int size = 1); bit [size-1:0] a; endclass\n"
    "class stack #(type T = int); T items[$]; endclass\n"
    "class vb #(type VT = int, VT p = 1); endclass\n"
    "class dv extends vector #(4); endclass\n"
    "typedef int myint;\n"
    "function vector #(5) ret5(vector #(4) h); return h; endfunction\n"
    "function vector #(4) ret4(vector #(4) h); return h; endfunction\n"
    "function void take5(vector #(5) h); endfunction\n"
    "function void take4(vector #(4) h); endfunction\n"
    "module top;\n"
    "  vector #(4) a;\n"
    "  vector #(5) b;\n"
    "  vector #(2+2) c;\n"
    "  vector d0;\n"
    "  vector #(1) d;\n"
    "  stack #(int) s;\n"
    "  stack #(integer) t;\n"
    "  stack #(int) u;\n"
    "  stack #(myint) w;\n"
    "  stack #(bit [7:0]) x;\n"
    "  stack #(bit [8:1]) y;\n"
    "  stack #(byte) bb;\n"
    "  stack #(bit signed [7:0]) bs;\n"
    "  vb #(shortint, 1) v1;\n"
    "  vb #(int, 1) v2;\n"
    "  vb #(int, 1) v3;\n"
    "  dv e;\n"
    "  initial begin\n"
    "    b = a;\n"
    "    c = a;\n"
    "    d = d0;\n"
    "    t = s;\n"
    "    u = s;\n"
    "    w = s;\n"
    "    y = x;\n"
    "    bs = bb;\n"
    "    v2 = v1;\n"
    "    v3 = v2;\n"
    "    take5(a);\n"
    "    take4(a);\n"
    "    a = e;\n"
    "    b = e;\n"
    "  end\n"
    "endmodule\n";

TEST(ParameterizedClassElaboration,
     MatchingSpecializationsAssignWithoutReport) {
  ElabFixture f;
  ElaborateSrc(kNonMatchingSpecializationSrc, f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {7, 30, 31, 33, 34, 36, 38, 40, 41}) {
    EXPECT_FALSE(ErrorOnLine(diags, kLine)) << kLine;
  }
}

TEST(ParameterizedClassElaboration,
     DISABLED_NonMatchingSpecializationsAreDistinctTypes) {
  ElabFixture f;
  ElaborateSrc(kNonMatchingSpecializationSrc, f);
  const auto& diags = f.diag.Diagnostics();
  for (const int kLine : {29, 32, 35, 37, 42}) {
    EXPECT_TRUE(ReportedError(diags, "requires assignment compatible types",
                              kLine, "8.4"))
        << kLine;
  }
  for (const int kLine : {39}) {
    EXPECT_TRUE(ReportedError(diags, "assignment compatible", kLine, "13.5"))
        << kLine;
  }
  for (const int kLine : {6}) {
    EXPECT_TRUE(ReportedError(
        diags, "is not assignment-compatible with the function's return type",
        kLine, "12.8"))
        << kLine;
  }
}

TEST(ParameterizedClassElaboration,
     SpecializationOfAModulesClassDiffersPerInstanceButNotFromAPackage) {
  ElabFixture f;
  ElaborateSrc(
      "package pk;\n"
      "  class PCl #(int n = 1); endclass\n"
      "endpackage\n"
      "module sub;\n"
      "  class C #(int n = 1); endclass\n"
      "  C #(4) h;\n"
      "  pk::PCl #(4) ph;\n"
      "endmodule\n"
      "module top;\n"
      "  sub u1();\n"
      "  sub u2();\n"
      "  initial begin\n"
      "    u2.h = u1.h;\n"
      "    u2.ph = u1.ph;\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  EXPECT_TRUE(ReportedError(diags,
                            "'u2.h' and 'u1.h' have types the instances 'u2' "
                            "and 'u1' each declare for themselves",
                            13, "6.22"));
  EXPECT_FALSE(ErrorOnLine(diags, 14));
}

struct SpecializationPlace {
  std::string_view before_class;
  std::string_view after_class;
  std::string_view prefix;
};

constexpr SpecializationPlace kSpecializationPlaces[] = {
    {"", "", ""},
    {"package q;\n", "endpackage\n", "q::"},
    {"class O;\n", "endclass\n", "O::"},
};

constexpr std::string_view kSpecializationSites[] = {
    "module top;\n  %C #(%A) c;\nendmodule\n",
    "module top;\n  initial begin\n    %C #(%A) c;\n  end\nendmodule\n",
    "module top;\n  typedef %C #(%A) t;\nendmodule\n",
    "module top;\n  int v = %C #(%A)::P;\nendmodule\n",
    "module top;\n  function void f(%C #(%A) c);\n  endfunction\nendmodule\n",
    "module top;\n  function %C #(%A) f();\n  endfunction\nendmodule\n",
    "module top;\n  if (1) begin\n    %C #(%A) c;\n  end\nendmodule\n",
    "class D extends %C #(%A);\nendclass\n",
    "class D;\n  %C #(%A) c;\nendclass\n",
    "class D;\n  function void f();\n  %C #(%A) c;\n  endfunction\nendclass\n",
    "class D;\n  typedef %C #(%A) t;\nendclass\n",
    "%C #(%A) c;\n",
    "interface i;\n  %C #(%A) c;\nendinterface\n",
    "checker k;\n  %C #(%A) c;\nendchecker\n",
    "program i;\n  %C #(%A) c;\nendprogram\n",
    "module m #(type T = %C #(%A)) ();\nendmodule\n",
    "module m (input var %C #(%A) c);\nendmodule\n",
    "module top;\n  struct { %C #(%A) c; } s;\nendmodule\n",
    "module top;\n  initial for (%C #(%A) c = null; c != null;) ;\nendmodule\n",
};

constexpr std::string_view kNewSite =
    "module top;\n  initial begin\n    %C b;\n"
    "    b = %C #(%A)::new;\n  end\nendmodule\n";

std::string Replaced(std::string text, std::string_view from,
                     std::string_view to) {
  for (auto at = text.find(from); at != std::string::npos;
       at = text.find(from)) {
    text.replace(at, from.size(), to);
  }
  return text;
}

std::string SpecializedAt(const SpecializationPlace& place,
                          std::string_view site, std::string_view arguments) {
  std::string source(place.before_class);
  source +=
      "class C #(int W = 1);\n"
      "  parameter int P = 2;\n"
      "  localparam int L = 3;\n"
      "  parameter type T = int;\n"
      "endclass\n";
  source += place.after_class;
  source += Replaced(std::string(site), "%C",
                     std::string(place.prefix) + std::string("C"));
  if (!site.contains("module top;")) source += "module top;\nendmodule\n";
  return Replaced(source, "%A", arguments);
}

void ExpectSpecializationReported(std::string_view arguments,
                                  std::string_view message,
                                  std::string_view subclause) {
  for (const auto& place : kSpecializationPlaces) {
    for (std::string_view site : kSpecializationSites) {
      const std::string kSource = SpecializedAt(place, site, arguments);
      SCOPED_TRACE(kSource);
      ElabFixture f;
      ElaborateSrc(kSource, f, "top");
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message,
                                LineHolding(kSource, arguments), subclause));
    }
  }
}

TEST(SpecializationAssignments, NamedAssignmentNamesAClassPortParameter) {
  ExpectSpecializationReported(".Z(5)", "class 'C' has no parameter 'Z'",
                               "23.10.2.2");
  ExpectSpecializationReported(".P(5)", "class 'C' has no parameter 'P'",
                               "23.10.2.2");
  ExpectSpecializationReported(".L(5)", "class 'C' has no parameter 'L'",
                               "23.10.2.2");
  ExpectSpecializationReported(".T(byte)", "class 'C' has no parameter 'T'",
                               "23.10.2.2");
}

TEST(SpecializationAssignments, NamedAssignmentSetsEachParameterOnce) {
  ExpectSpecializationReported(
      ".W(4), .W(5)", "parameter 'W' of class 'C' is assigned more than once",
      "23.10.2.2");
}

TEST(SpecializationAssignments, OrderedListGivesAtMostThePortListsValues) {
  ExpectSpecializationReported("4, 5",
                               "too many positional parameter overrides for "
                               "class 'C': 2 provided, 1 allowed",
                               "23.10.2.1");
}

TEST(SpecializationAssignments, AssignmentsOfThePortParameterAreAccepted) {
  for (const auto& place : kSpecializationPlaces) {
    for (std::string_view site : kSpecializationSites) {
      for (std::string_view arguments : {".W(4)", "4", ""}) {
        const std::string kSource = SpecializedAt(place, site, arguments);
        SCOPED_TRACE(kSource);
        ElabFixture f;
        EXPECT_NE(ElaborateSrc(kSource, f, "top"), nullptr);
        EXPECT_FALSE(f.has_errors);
      }
    }
  }
}

TEST(SpecializationAssignments, PackageItemIsJudged) {
  const std::string_view kPackageSite =
      "package r;\n  %C #(%A) c;\nendpackage\nmodule top;\nendmodule\n";
  ElabFixture rejected;
  const std::string kRejected =
      SpecializedAt(kSpecializationPlaces[1], kPackageSite, ".P(5)");
  ElaborateSrc(kRejected, rejected, "top");
  EXPECT_TRUE(ReportedError(rejected.diag.Diagnostics(),
                            "class 'C' has no parameter 'P'",
                            LineHolding(kRejected, ".P(5)"), "23.10.2.2"));
  ElabFixture accepted;
  EXPECT_NE(ElaborateSrc(
                SpecializedAt(kSpecializationPlaces[1], kPackageSite, ".W(5)"),
                accepted, "top"),
            nullptr);
  EXPECT_FALSE(accepted.has_errors);
}

TEST(SpecializationAssignments, ClassOfANewIsJudged) {
  const std::string kSource =
      SpecializedAt(kSpecializationPlaces[0], kNewSite, ".Z(5)");
  ElabFixture f;
  ElaborateSrc(kSource, f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'C' has no parameter 'Z'",
                            LineHolding(kSource, ".Z(5)"), "23.10.2.2"));
}

TEST(SpecializationAssignments, InterfaceClassSpecializationsAreJudged) {
  for (std::string_view clause :
       {"class D implements I #(.Z(int));\n",
        "interface class J extends I #(.Z(int));\n"}) {
    const std::string kSource =
        "interface class I #(type T = int);\n"
        "endclass\n" +
        std::string(clause) +
        "endclass\n"
        "module top;\n"
        "endmodule\n";
    ElabFixture f;
    ElaborateSrc(kSource, f, "top");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "class 'I' has no parameter 'Z'", 3,
                              "23.10.2.2"));
  }
}

TEST(SpecializationAssignments, NameIsTheClassItsScopeDeclares) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "class C #(int W = 1);\n"
      "endclass\n"
      "module top;\n"
      "  class C #(int V = 1);\n"
      "  endclass\n"
      "  C #(.V(2)) c;\n"
      "endmodule\n"
      "module other;\n"
      "  C #(.W(2)) c;\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(SpecializationAssignments, ClassDeepInAScopeIsNotTheUnitClassOfItsName) {
  ElabFixture f;
  ElaborateSrc(
      "class C #(int V = 1);\n"
      "endclass\n"
      "package q;\n"
      "  class O;\n"
      "    class C #(int W = 1);\n"
      "      parameter int P = 2;\n"
      "    endclass\n"
      "  endclass\n"
      "endpackage\n"
      "module top;\n"
      "  int v = q::O::C #(.W(5))::P;\n"
      "endmodule\n",
      f, "top");
  EXPECT_FALSE(ReportedError(
      f.diag.Diagnostics(), "class 'C' has no parameter 'W'", 11, "23.10.2.2"));
}

TEST(SpecializationAssignments, ScopeSpecializationIsJudgedAgainstItsClass) {
  ElabFixture f;
  ElaborateSrc(
      "class O #(int W = 1);\n"
      "  class C #(int V = 1);\n"
      "  endclass\n"
      "endclass\n"
      "module top;\n"
      "  O #(.V(2))::C #(.V(3)) a;\n"
      "  O #(.W(2))::C #(.W(3)) b;\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'O' has no parameter 'V'", 6, "23.10.2.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "class 'C' has no parameter 'W'", 7, "23.10.2.2"));
}

TEST(SpecializationAssignments, SpecializationAsATypeArgumentIsJudged) {
  const std::string_view kTypeArgumentSite =
      "class E #(type T = int);\nendclass\nmodule top;\n"
      "  E #(%C #(%A)) e;\nendmodule\n";
  ElabFixture rejected;
  const std::string kRejected =
      SpecializedAt(kSpecializationPlaces[0], kTypeArgumentSite, ".Z(5)");
  ElaborateSrc(kRejected, rejected, "top");
  EXPECT_TRUE(ReportedError(rejected.diag.Diagnostics(),
                            "class 'C' has no parameter 'Z'",
                            LineHolding(kRejected, ".Z(5)"), "23.10.2.2"));
  ElabFixture accepted;
  EXPECT_NE(ElaborateSrc(SpecializedAt(kSpecializationPlaces[0],
                                       kTypeArgumentSite, ".W(5)"),
                         accepted, "top"),
            nullptr);
  EXPECT_FALSE(accepted.has_errors);
}

TEST(ParameterizedClassElaboration, AStringParameterWithNoValueIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  class C #(int N, string S);\n"
      "    localparam int M = N;\n"
      "  endclass\n"
      "  localparam int Q = C#(3)::M;\n"
      "  localparam int R = C#(3, \"ab\")::M;\n"
      "endmodule\n",
      f, "t");
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(),
                    "specialization of parameterized class 'C' gives no value "
                    "to parameter 'S', which has no default value",
                    5, "8.25"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
}

TEST(ParameterizedClassElaboration,
     ATypeParametersNameIsNoClassOfAnotherScope) {
  EXPECT_TRUE(
      ElabOk("class Base;\n"
             "  function int f(); return 1; endfunction\n"
             "endclass\n"
             "module m;\n"
             "  function automatic int f(int a); return a; endfunction\n"
             "  class T;\n"
             "  endclass\n"
             "  class C #(type T = Base) extends T;\n"
             "    function int g(); return f(); endfunction\n"
             "  endclass\n"
             "  C #(Base) c = new;\n"
             "  initial $display(\"%0d\", c.g());\n"
             "endmodule\n"));
}

}  // namespace
