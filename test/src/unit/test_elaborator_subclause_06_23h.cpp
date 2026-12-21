#include <gtest/gtest.h>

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

}  // namespace
