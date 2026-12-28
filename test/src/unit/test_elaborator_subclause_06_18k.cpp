#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct TypeInItself {
  std::string_view form;
  std::string_view source;
  std::string_view at;
  std::string_view name = "S";
};

std::string WithoutADataType(std::string_view name) {
  return "typedef '" + std::string(name) + "' does not resolve to a data type";
}

std::string BeforeItsDeclaration(std::string_view name) {
  return "declaration of type '" + std::string(name) +
         "' does not precede this reference to it";
}

using Message = std::string (*)(std::string_view name);

void ExpectReportedOnce(std::span<const TypeInItself> types, Message message) {
  for (const TypeInItself& type : types) {
    SCOPED_TRACE(type.form);
    const std::string kSource(type.source);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message(type.name),
                              LineHolding(kSource, type.at), "6.18"))
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << kSource;
  }
}

constexpr TypeInItself kHeldWhole[] = {
    {"a member of an unpacked structure",
     "typedef struct S;\n"
     "typedef struct { S s; int i; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct {"},
    {"a member of a packed structure",
     "typedef struct S;\n"
     "typedef struct packed { S s; bit i; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct packed"},
    {"a member of a packed tagged union",
     "typedef union S;\n"
     "typedef union tagged packed { void n; S s; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef union tagged"},
    {"a member under another name",
     "typedef struct S;\n"
     "typedef S T;\n"
     "typedef struct packed { T s; bit i; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct packed"},
    {"a member named through the compilation unit",
     "typedef struct S;\n"
     "typedef struct { $unit::S s; int i; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct {"},
    {"a member that is an array",
     "typedef struct S;\n"
     "typedef struct { S s [2]; int i; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct {"},
    {"a member whose type is an array",
     "typedef struct S;\n"
     "typedef S A [2];\n"
     "typedef struct { A a; int i; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct {"},
    {"a member written in place",
     "typedef struct S;\n"
     "typedef struct { struct { S s; int j; } in; int i; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct {"},
    {"a second structure",
     "typedef struct S;\n"
     "typedef struct R;\n"
     "typedef struct { R r; int i; } S;\n"
     "typedef struct { S s; int i; } R;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct { S s;", "R"},
    {"two more structures",
     "typedef struct S;\n"
     "typedef struct R;\n"
     "typedef struct Q;\n"
     "typedef struct { R r; int i; } S;\n"
     "typedef struct { Q q; int i; } R;\n"
     "typedef struct { S s; int i; } Q;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct { S s;", "Q"},
    {"the type argument of a class whose structure is a member",
     "class G #(type T = int);\n"
     "  typedef struct { T t; int i; } B;\n"
     "endclass\n"
     "typedef struct S;\n"
     "typedef struct { G#(S)::B b; int i; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct { G#(S)::B b;"},
    {"a member of a type that is only an index",
     "typedef struct S;\n"
     "typedef struct { S s; int i; } S;\n"
     "module top;\n  int a [S];\nendmodule\n",
     "typedef struct {"},
    {"the type of an object",
     "module top;\n"
     "  typedef struct S;\n"
     "  S v;\n"
     "  typedef struct { type(v) x; int i; } S;\n"
     "endmodule\n",
     "typedef struct {"},
};

TEST(TypeInItself, AStructureOrUnionThatHoldsItselfWholeIsReportedOnce) {
  ExpectReportedOnce(kHeldWhole, WithoutADataType);
}

constexpr TypeInItself kInOtherScopes[] = {
    {"a module",
     "module top;\n"
     "  typedef struct S;\n"
     "  typedef struct { S s; int i; } S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef struct {"},
    {"a generate block",
     "module top;\n"
     "  if (1) begin : g\n"
     "    typedef struct S;\n"
     "    typedef struct { S s; int i; } S;\n"
     "    S v;\n"
     "  end\n"
     "endmodule\n",
     "typedef struct {"},
    {"a function",
     "module top;\n"
     "  function automatic void f();\n"
     "    typedef struct S;\n"
     "    typedef struct { S s; int i; } S;\n"
     "    S v;\n"
     "  endfunction\n"
     "  initial f();\n"
     "endmodule\n",
     "typedef struct {"},
};

TEST(TypeInItself, AStructureThatHoldsItselfIsReportedInEveryScope) {
  ExpectReportedOnce(kInOtherScopes, WithoutADataType);
}

constexpr TypeInItself kThroughItsScope[] = {
    {"its class",
     "class C;\n"
     "  typedef struct { C::S s; int i; } S;\n"
     "endclass\n"
     "module top;\n  C::S v;\nendmodule\n",
     "typedef struct {"},
    {"its package",
     "package p;\n"
     "  typedef struct { p::S s; int i; } S;\n"
     "endpackage\n"
     "module top;\n  p::S v;\nendmodule\n",
     "typedef struct {"},
    {"a specialization given one more argument each time",
     "class G #(type T = int);\n"
     "  typedef struct { G#(G#(T))::B b; int i; } B;\n"
     "endclass\n"
     "module top;\n  G#(int)::B v;\nendmodule\n",
     "typedef struct {", "B"},
};

TEST(TypeInItself, AStructureNamedThroughItsScopeBeforeItIsDeclaredIsReported) {
  ExpectReportedOnce(kThroughItsScope, BeforeItsDeclaration);
}

constexpr TypeInItself kSizedByItself[] = {
    {"a member's range",
     "typedef struct S;\n"
     "typedef struct packed { logic [$bits(S)-1:0] a; bit i; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct packed"},
    {"an array's size",
     "typedef S;\n"
     "typedef int S [$bits(S)];\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef int S"},
    {"an object of the type",
     "module top;\n"
     "  typedef struct S;\n"
     "  S v;\n"
     "  typedef struct packed { logic [$bits(v)-1:0] a; bit b; } S;\n"
     "endmodule\n",
     "typedef struct packed"},
    {"a class's value argument",
     "class V #(int N = 1);\n"
     "  typedef logic [N-1:0] B;\n"
     "endclass\n"
     "typedef struct S;\n"
     "typedef struct packed { V#($bits(S))::B b; bit c; } S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef struct packed"},
};

TEST(TypeInItself, AForwardTypeWhoseSizeNeedsItsOwnIsReportedOnce) {
  ExpectReportedOnce(kSizedByItself, WithoutADataType);
}

constexpr TypeInItself kNamedTooEarly[] = {
    {"its own range, in the compilation unit",
     "typedef logic [$bits(S)-1:0] S;\n"
     "module top;\n  S v;\nendmodule\n",
     "typedef logic"},
    {"its own range, in a module",
     "module top;\n"
     "  typedef logic [$bits(S)-1:0] S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef logic"},
    {"its own range, in a class",
     "class C;\n"
     "  typedef logic [$bits(S)-1:0] S;\n"
     "endclass\n"
     "module top;\n  C::S v;\nendmodule\n",
     "typedef logic"},
    {"its own range, in a package",
     "package p;\n"
     "  typedef logic [$bits(S)-1:0] S;\n"
     "endpackage\n"
     "module top;\n  p::S v;\nendmodule\n",
     "typedef logic"},
    {"its member's range",
     "module top;\n"
     "  typedef struct packed { logic [$bits(S)-1:0] a; bit b; } S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef struct"},
    {"its enumeration's base",
     "module top;\n"
     "  typedef enum logic [$bits(S)-1:0] {A} S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef enum"},
    {"its own dimension",
     "module top;\n"
     "  typedef int S [$bits(S)];\n"
     "  S v;\n"
     "endmodule\n",
     "typedef int"},
    {"its own index",
     "module top;\n"
     "  typedef int S [S];\n"
     "  S v;\n"
     "endmodule\n",
     "typedef int"},
    {"a type operator",
     "module top;\n"
     "  typedef type(S) S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef type"},
    {"the range of a type the next one sizes",
     "module top;\n"
     "  typedef logic [$bits(R)-1:0] S;\n"
     "  typedef logic [$bits(S)-1:0] R;\n"
     "  S v;\n"
     "  R w;\n"
     "endmodule\n",
     "$bits(R)", "R"},
    {"the range of a type above it, in a module",
     "module top;\n"
     "  typedef logic [$bits(U)-1:0] T;\n"
     "  typedef logic [3:0] U;\n"
     "  T v;\n"
     "endmodule\n",
     "$bits(U)", "U"},
    {"the range of a type above it, in the compilation unit",
     "typedef logic [$bits(U)-1:0] T;\n"
     "typedef logic [3:0] U;\n"
     "module top;\n  T v;\nendmodule\n",
     "$bits(U)", "U"},
};

TEST(TypeInItself, ATypedefSizedByATypeDeclaredAfterItIsReportedOnce) {
  ExpectReportedOnce(kNamedTooEarly, BeforeItsDeclaration);
}

constexpr TypeInItself kNamedWithinItsRange[] = {
    {"its own range, twice",
     "module top;\n"
     "  typedef logic [$bits(S)+$bits(S)+$bits(logic [7:0])-1:0] S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef logic"},
    {"its member's dimension",
     "module top;\n"
     "  typedef struct { int a [$bits(S)]; } S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef struct"},
    {"a class's type argument",
     "class C #(type A = int);\n"
     "  localparam int W = 3;\n"
     "endclass\n"
     "module top;\n"
     "  typedef logic [C#(S)::W-1:0] S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef logic"},
    {"a class's value argument",
     "class V #(int N = 1);\n"
     "  localparam int W = 3;\n"
     "endclass\n"
     "module top;\n"
     "  typedef logic [V#($bits(S))::W-1:0] S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef logic"},
    {"the range of a class's type argument",
     "class C #(type A = int);\n"
     "  localparam int W = 3;\n"
     "endclass\n"
     "module top;\n"
     "  typedef logic [C#(logic [$bits(S)-1:0])::W-1:0] S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef logic"},
    {"the operand of a cast to a type",
     "typedef byte T;\n"
     "module top;\n"
     "  typedef logic [T'($bits(S))-1:0] S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef logic"},
    {"the operand of a cast to a keyword",
     "module top;\n"
     "  typedef logic [int'($bits(S))-1:0] S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef logic"},
    {"the scope of a constant",
     "module top;\n"
     "  typedef logic [S::W-1:0] S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef logic"},
    {"the outer of two scopes of a constant",
     "module top;\n"
     "  typedef logic [S::C::W-1:0] S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef logic"},
    {"a class's type parameter declared after it",
     "class C #(type A = logic [$bits(B)-1:0], type B = byte);\n"
     "  A v;\n"
     "endclass\n"
     "module top;\n"
     "  C o;\n"
     "endmodule\n",
     "class C", "B"},
    {"a module's type parameter declared after it",
     "module m #(type A = logic [$bits(B)-1:0], type B = byte) ();\n"
     "  A v;\n"
     "endmodule\n"
     "module top;\n"
     "  m u ();\n"
     "endmodule\n",
     "module m", "B"},
    {"its queue's bound",
     "module top;\n"
     "  typedef int S [$:$bits(S)];\n"
     "  S v;\n"
     "endmodule\n",
     "typedef int"},
    {"a class's argument in its queue's bound",
     "class C #(type A = int);\n"
     "  localparam int W = 3;\n"
     "endclass\n"
     "module top;\n"
     "  typedef int S [$:C#(S)::W];\n"
     "  S v;\n"
     "endmodule\n",
     "typedef int"},
    {"its member's queue bound",
     "module top;\n"
     "  typedef struct { int q [$:$bits(S)]; int i; } S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef struct"},
    {"a class's argument in its member's queue bound",
     "class C #(type A = int);\n"
     "  localparam int W = 3;\n"
     "endclass\n"
     "module top;\n"
     "  typedef struct { int q [$:C#(S)::W]; int i; } S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef struct"},
    {"its member's index",
     "module top;\n"
     "  typedef struct { int a [S]; int i; } S;\n"
     "  S v;\n"
     "endmodule\n",
     "typedef struct"},
};

TEST(TypeInItself, ATypeNamedInAnArgumentACastOrAScopeIsReportedOnce) {
  ExpectReportedOnce(kNamedWithinItsRange, BeforeItsDeclaration);
}

constexpr TypeInItself kNamedTooEarlyElsewhere[] = {
    {"a variable's range",
     "module top;\n"
     "  logic [$bits(U)-1:0] v;\n"
     "  typedef logic [3:0] U;\n"
     "  initial $display(\"%0d\", $bits(v));\n"
     "endmodule\n",
     "$bits(U)", "U"},
    {"a procedure",
     "module top;\n"
     "  initial $display(\"%0d\", $bits(U));\n"
     "  typedef logic [3:0] U;\n"
     "endmodule\n",
     "$bits(U)", "U"},
    {"a cast",
     "module top;\n"
     "  logic [7:0] v;\n"
     "  assign v = U'(3);\n"
     "  typedef logic [3:0] U;\n"
     "endmodule\n",
     "U'(3)", "U"},
    {"a parameter's value",
     "module top;\n"
     "  localparam N = $bits(U);\n"
     "  typedef logic [3:0] U;\n"
     "  initial $display(\"%0d\", N);\n"
     "endmodule\n",
     "$bits(U)", "U"},
    {"the value of its own enumeration's constant",
     "module top;\n"
     "  typedef enum {A = $bits(S)} S;\n"
     "  S v;\n"
     "endmodule\n",
     "$bits(S)"},
    {"a variable's dimension",
     "module top;\n"
     "  int v [$bits(S)];\n"
     "  typedef logic [$bits(v)-1:0] S;\n"
     "  S w;\n"
     "endmodule\n",
     "$bits(S)"},
};

TEST(TypeInItself, DISABLED_ATypeNamedInAnExpressionAboveItIsReportedOnce) {
  ExpectReportedOnce(kNamedTooEarlyElsewhere, BeforeItsDeclaration);
}

TEST(TypeInItself, AnObjectSizedByItselfEndsTheTypedefThatReadsIt) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  logic [$bits(a)-1:0] a;\n"
      "  typedef logic [$bits(a)-1:0] t;\n"
      "  t v;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'a' is used before its declaration", 2, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
