#include <gtest/gtest.h>

#include <array>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"
#include "helpers_rtlir_lookup.h"

using namespace delta;

namespace {

struct Reference {
  const char* ahead;
  const char* behind;
  const char* import;
  const char* name;
};

constexpr Reference kReferences[] = {
    {"package p;\n", "endpackage\n", "", "p::x"},
    {"package p;\n", "endpackage\n", "import p::x;\n", "x"},
    {"package p;\n", "endpackage\n", "import p::*;\n", "x"},
    {"", "", "", "x"},
    {"", "", "", "$unit::x"},
};

struct Declared {
  const char* written;
  const char* type;
};

constexpr Declared kSevenBits[] = {
    {"wire [6:0] x;\n", "logic [6:0]"},
    {"tri signed [6:0] x;\n", "logic signed [6:0]"},
    {"wand [6:0] x;\n", "logic [6:0]"},
    {"trireg [6:0] x;\n", "logic [6:0]"},
    {"uwire [6:0] x;\n", "logic [6:0]"},
    {"wire logic [6:0] x;\n", "logic [6:0]"},
    {"var [6:0] x;\n", "logic [6:0]"},
    {"parameter [6:0] x = 100;\n", "logic [6:0]"},
    {"parameter signed [6:0] x = 1;\n", "logic signed [6:0]"},
};

std::string Module(const Reference& reference, const char* declaration,
                   const std::string& items) {
  return std::string(reference.ahead)
      .append(declaration)
      .append(reference.behind)
      .append("module m;\n")
      .append(reference.import)
      .append(items)
      .append("endmodule\n");
}

RtlirDesign* ElaborateWhole(const std::string& src, ElabFixture& f) {
  RtlirDesign* design = ElaborateSrc(src, f, "m");
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
  return design;
}

void ExpectMatches(const Reference& reference, const Declared& declared) {
  const std::string kSrc = Module(
      reference, declared.written,
      std::format("localparam bit SAME = type({0}) == type({1});\n"
                  "localparam bit BITS = type({0}) == type(bit [6:0]);\n",
                  reference.name, declared.type));
  SCOPED_TRACE(kSrc);
  ElabFixture f;
  RtlirDesign* design = ElaborateWhole(kSrc, f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "SAME"), 1);
  EXPECT_EQ(ParamValue(design, "BITS"), 0);
}

TEST(OutsideNetType, MatchesTheLogicTypeItsDeclarationImplies) {
  for (const Reference& reference : kReferences) {
    for (const Declared& declared : kSevenBits)
      ExpectMatches(reference, declared);
    ExpectMatches(reference, {"wire x;\n", "logic"});
  }
}

TEST(OutsideNetType, SizesAnExpressionOverIt) {
  for (const Reference& reference : kReferences) {
    for (const Declared& declared : kSevenBits) {
      const std::string kSrc =
          Module(reference, declared.written,
                 std::format("var type({{{0}, {0}}}) joined;\n"
                             "var type({0} + 1'b0) sum;\n"
                             "var type({0}[3:0]) part;\n"
                             "localparam int J = $bits(joined);\n"
                             "localparam int S = $bits(sum);\n"
                             "localparam int P = $bits(part);\n",
                             reference.name));
      SCOPED_TRACE(kSrc);
      ElabFixture f;
      RtlirDesign* design = ElaborateWhole(kSrc, f);
      ASSERT_NE(design, nullptr);
      EXPECT_EQ(ParamValue(design, "J"), 14);
      EXPECT_EQ(ParamValue(design, "S"), 7);
      EXPECT_EQ(ParamValue(design, "P"), 4);
    }
  }
}

TEST(OutsideNetType, DeclaresAFourStateVariable) {
  for (const Reference& reference : kReferences) {
    for (const Declared& declared : kSevenBits) {
      const std::string kSrc =
          Module(reference, declared.written,
                 std::format("var type({}) v;\n", reference.name));
      SCOPED_TRACE(kSrc);
      ElabFixture f;
      RtlirDesign* design = ElaborateWhole(kSrc, f);
      ASSERT_NE(design, nullptr);
      const RtlirVariable* v = FindVar(design, "m", "v");
      ASSERT_NE(v, nullptr);
      EXPECT_TRUE(v->is_4state);
      EXPECT_EQ(v->width, 7u);
    }
  }
}

TEST(OutsideNetType, IsTakenInsideAnotherPackage) {
  const std::string kSrc =
      "package p;\n"
      "  wire [6:0] x;\n"
      "endpackage\n"
      "package r;\n"
      "  import p::x;\n"
      "  wire [2:0] y;\n"
      "  var type({x, y}) joined;\n"
      "  var type(y) own;\n"
      "endpackage\n"
      "module m;\n"
      "  var type(r::joined) v;\n"
      "  localparam int J = $bits(v);\n"
      "  localparam bit SAME = type(r::own) == type(logic [2:0]);\n"
      "endmodule\n";
  ElabFixture f;
  RtlirDesign* design = ElaborateWhole(kSrc, f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "J"), 10);
  EXPECT_EQ(ParamValue(design, "SAME"), 1);
}

TEST(OutsideNetType, OfAnImplicitNetIsOneBitWide) {
  const std::string kSrc =
      "module m;\n"
      "  assign w = 1'b1;\n"
      "  var type(w) t;\n"
      "  localparam int B = $bits(t);\n"
      "endmodule\n";
  ElabFixture f;
  RtlirDesign* design = ElaborateWhole(kSrc, f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "B"), 1);
}

struct RejectedOperand {
  const char* operand;
  const char* report;
  const char* subclause;
};

constexpr const char* kConstantBounds =
    "non-indexed part-select bounds shall be constant expressions";

constexpr std::array kRejectedOperands = {
    RejectedOperand{"v[n:0]", kConstantBounds, "11.5.1"},
    RejectedOperand{"v[3:n]", kConstantBounds, "11.5.1"},
    RejectedOperand{"pk[n:0]", kConstantBounds, "11.5.1"},
    RejectedOperand{"v[0 +: n]",
                    "indexed part-select width must be a constant expression",
                    "11.5.1"},
    RejectedOperand{"v[0 +: 0]",
                    "indexed part-select width must be a positive constant",
                    "11.5.1"},
    RejectedOperand{"n[0 +: n]",
                    "indexed part-select width must be a constant expression",
                    "11.5.1"},
    RejectedOperand{"n[0 +: 0]",
                    "indexed part-select width must be a positive constant",
                    "11.5.1"},
    RejectedOperand{"rl[0]", "bit-select of a real variable is illegal",
                    "6.12"},
    RejectedOperand{"h[0]", "bit-select on class object handle is illegal",
                    "8.4"},
    RejectedOperand{"4'(rl)", "a size cast works only on an integral value",
                    "6.24.1"},
    RejectedOperand{"0'(v)",
                    "size cast target width must be a positive constant",
                    "6.24.1"},
    RejectedOperand{"signed'(rl)",
                    "a signing cast works only on an integral value", "6.24.1"},
    RejectedOperand{"{n{v}}",
                    "replication multiplier shall be a constant expression",
                    "11.4.12.1"},
    RejectedOperand{"{0{v}}",
                    "a zero replication needs a positive-size operand",
                    "11.4.12.1"},
    RejectedOperand{"{{0{v}}}",
                    "a zero replication needs a positive-size operand",
                    "11.4.12.1"},
    RejectedOperand{"str.size()",
                    "'size' is not a built-in method of the string", "6.16"},
    RejectedOperand{"en.size()",
                    "'size' is not a built-in method of the enumeration",
                    "6.19.5"},
    RejectedOperand{"dyn.pop_front()",
                    "'pop_front' is not a built-in method of the dynamic array",
                    "7.5"},
    RejectedOperand{"que.num()", "'num' is not a built-in method of the queue",
                    "7.10.2"},
    RejectedOperand{"m.size()",
                    "'size' is not a built-in method of the fixed-size array",
                    "7.12"},
    RejectedOperand{"m.sum()",
                    "array reduction method 'sum' requires a 'with' clause",
                    "7.12.3"},
    RejectedOperand{"aw.find_index with (item > 1)",
                    "'find_index' is not allowed on wildcard associative array",
                    "7.8.1"},
};

TEST(TypeOperandRules, AnOperandTheStandardForbidsIsReported) {
  for (const RejectedOperand& rejected : kRejectedOperands) {
    const std::string kSrc = std::format(
        "class C; endclass\n"
        "module m;\n"
        "  int n;\n"
        "  logic [7:0] v;\n"
        "  logic [3:0][7:0] pk;\n"
        "  real rl;\n"
        "  C h;\n"
        "  string str;\n"
        "  enum {{E0, E1}} en;\n"
        "  int dyn [];\n"
        "  int que [$];\n"
        "  int m [2][3];\n"
        "  int aw [*];\n"
        "  bit r;\n"
        "  initial r = type({}) == type(int);\n"
        "endmodule\n",
        rejected.operand);
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    ElaborateSrc(kSrc, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), rejected.report,
                              LineHolding(kSrc, "initial"),
                              rejected.subclause));
  }
}

TEST(TypeOperandRules, APartOfAnArrayOfUnpackedStructuresIsReportedAtTheArray) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  typedef struct { int a; } us_t;\n"
      "  us_t [1:0] bad;\n"
      "  bit r;\n"
      "  initial r = type(bad[1:0]) == type(int);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "packed array element type must be a single-bit type", 3, "7.4.1"));
}

struct OutsideForm {
  const char* declared;
  const char* used;
};

constexpr std::array kOutsideForms = {
    OutsideForm{"typedef type(@) t;\n", "  #t v = new(#c);\n"},
    OutsideForm{"var type(@) v;\n", "  initial #v = new(#c);\n"},
    OutsideForm{"class H;\n  typedef type(@) t;\n  t v;\nendclass\n",
                "  #H h = new;\n  initial h.v = new(#c);\n"},
    OutsideForm{"class H;\n  var type(@) v;\nendclass\n",
                "  #H h = new;\n  initial h.v = new(#c);\n"},
};

std::string Replaced(std::string text, char mark, std::string_view by) {
  for (std::size_t at = text.find(mark); at != std::string::npos;
       at = text.find(mark, at + by.size())) {
    text.replace(at, 1, by);
  }
  return text;
}

std::string OutsideDesign(const OutsideForm& form, std::string_view operand,
                          bool in_package) {
  const std::string kItems =
      "class C;\nendclass\nC c = new;\n"
      "typedef struct {\n  weak_reference #(C) w;\n} s_t;\ns_t s;\n" +
      Replaced(form.declared, '@', operand);
  const std::string kTop =
      std::format("module top;\n  #s_t s;\n{}endmodule\n", form.used);
  return in_package ? "package p;\n" + kItems + "endpackage\n" +
                          Replaced(kTop, '#', "p::")
                    : kItems + Replaced(kTop, '#', "");
}

TEST(TypeOperandRules, AHierarchicalOperandIsReportedOutsideEveryModule) {
  for (const OutsideForm& form : kOutsideForms) {
    for (const bool kInPackage : {false, true}) {
      const std::string kMember = OutsideDesign(form, "s.w", kInPackage);
      EXPECT_TRUE(ElabOk(kMember)) << kMember;
      for (std::string_view operand : {"top.s.w", "nosuch.w"}) {
        const std::string kSrc = OutsideDesign(form, operand, kInPackage);
        SCOPED_TRACE(kSrc);
        ElabFixture f;
        ElaborateSrc(kSrc, f);
        EXPECT_TRUE(ReportedError(
            f.diag.Diagnostics(),
            "type operator argument uses a hierarchical reference, which the "
            "type operator does not accept",
            LineHolding(kSrc, std::format("type({})", operand)), "6.23"));
      }
    }
  }
}

TEST(TypeOperandRules, NewIsNoOperandOfTheTypeOperator) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "class C; endclass\n"
      "module m;\n"
      "  bit r;\n"
      "  initial\n"
      "    r = type(new) == type(C);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'new' is not an expression and cannot be the "
                            "operand of the type operator",
                            5, "A.8.4"));
}

TEST(TypeOperandRules, AComparisonOfOperandsWithoutBitsIsOneBitWide) {
  const std::string kSrc =
      "class C; endclass\n"
      "module m;\n"
      "  typedef struct { int a; } us_t;\n"
      "  typedef union tagged packed { void Only; } ou_t;\n"
      "  us_t x, y;\n"
      "  ou_t a, b;\n"
      "  C h;\n"
      "  var type(x == y) of_structures;\n"
      "  var type(a == b) of_unions;\n"
      "  var type(h == null) of_handles;\n"
      "endmodule\n";
  ElabFixture f;
  RtlirDesign* design = ElaborateWhole(kSrc, f);
  ASSERT_NE(design, nullptr);
  for (const char* name : {"of_structures", "of_unions", "of_handles"}) {
    const RtlirVariable* v = FindVar(design, "m", name);
    ASSERT_NE(v, nullptr) << name;
    EXPECT_EQ(v->width, 1u) << name;
  }
}

TEST(TypeOperandRules, AMethodOfAQueuePortHasItsType) {
  const std::string kSrc =
      "module m(ref int pq [$]);\n"
      "  localparam bit SIZE = type(pq.size()) == type(int);\n"
      "  localparam bit POP = type(pq.pop_front()) == type(int);\n"
      "  localparam bit OTHER = type(pq.size()) == type(integer);\n"
      "endmodule\n";
  ElabFixture f;
  RtlirDesign* design = ElaborateWhole(kSrc, f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "SIZE"), 1);
  EXPECT_EQ(ParamValue(design, "POP"), 1);
  EXPECT_EQ(ParamValue(design, "OTHER"), 0);
}

TEST(TypeOperandRules, AFunctionIsFoundPastAMethodBodyOfItsName) {
  const std::string kSrc =
      "class C;\n"
      "  extern function int f();\n"
      "endclass\n"
      "function int C::f();\n"
      "  return 1;\n"
      "endfunction\n"
      "function byte f();\n"
      "  return 1;\n"
      "endfunction\n"
      "module m;\n"
      "  localparam bit SAME = type(f()) == type(byte);\n"
      "endmodule\n";
  ElabFixture f;
  RtlirDesign* design = ElaborateWhole(kSrc, f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "SAME"), 1);
}

TEST(TypeOperandRules, AnImportIsFoundPastAMethodBodyOfItsName) {
  const std::string kSrc =
      "class C;\n"
      "  extern function int f();\n"
      "endclass\n"
      "function int C::f();\n"
      "  return 1;\n"
      "endfunction\n"
      "import \"DPI-C\" function byte f();\n"
      "module m;\n"
      "  localparam bit SAME = type(f()) == type(byte);\n"
      "  localparam bit METHOD = type(f()) == type(int);\n"
      "endmodule\n";
  ElabFixture f;
  RtlirDesign* design = ElaborateWhole(kSrc, f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "SAME"), 1);
  EXPECT_EQ(ParamValue(design, "METHOD"), 0);
}

TEST(TypeOperandRules, AVariableIsNotCalled) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  byte v;\n"
      "  bit r;\n"
      "  initial r = type(v()) == type(byte);\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'v' names a variable or a net, and a call names "
                            "a task or a function",
                            4, "A.8.2"));
}

TEST(TypeOperandRules, ANameIsFoundInTheSecondPackageImported) {
  const std::string kSrc =
      "package a; int av; endpackage\n"
      "package b; byte bv; endpackage\n"
      "package q;\n"
      "  import a::*;\n"
      "  import b::*;\n"
      "  var type(bv) v;\n"
      "endpackage\n"
      "module m;\n"
      "  localparam bit SAME = type(q::v) == type(byte);\n"
      "endmodule\n";
  ElabFixture f;
  RtlirDesign* design = ElaborateWhole(kSrc, f);
  ASSERT_NE(design, nullptr);
  EXPECT_EQ(ParamValue(design, "SAME"), 1);
}

}  // namespace
