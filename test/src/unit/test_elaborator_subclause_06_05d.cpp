#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace {

::testing::AssertionResult UsedBeforeDeclared(ElabFixture& f,
                                              std::string_view name,
                                              uint32_t line) {
  return ReportedError(f.diag.Diagnostics(),
                       std::format("'{}' is used before its declaration", name),
                       line, "6.5");
}

constexpr const char* kLaterClockDeclarations[] = {
    "  property Q(ck, x, y); @(posedge ck) x ##1 @(negedge ck) y; "
    "endproperty\n",
    "  sequence Q(ck, x, y); @(posedge ck) x ##1 @(negedge ck) y; "
    "endsequence\n",
    "  property Q(ck, x, y); @(posedge ck) x |=> @(negedge ck) y; "
    "endproperty\n",
    "  sequence S(c, z); @(negedge c) z; endsequence\n"
    "  property Q(ck, x, y); @(posedge ck) x ##1 S(ck, y); endproperty\n"};

constexpr const char* kDeclarationPlaces[] = {
    "package", "import", "unit", "module above", "interface above"};

std::string InstancedSource(std::string_view place,
                            const std::string& declaration,
                            std::string_view clock) {
  const std::string kVariables = std::format("  logic {}, a, b;\n", clock);
  const std::string kAssertion =
      std::format("  assert property ({}Q({}, a, b));\n",
                  place == "package" ? "pk::" : "", clock);
  if (place == "package" || place == "import") {
    return "package pk;\n" + declaration + "endpackage\nmodule m;\n" +
           (place == "import" ? "  import pk::*;\n" : "") + kVariables +
           kAssertion + "endmodule\n";
  }
  if (place == "unit") {
    return declaration + "module m;\n" + kVariables + kAssertion +
           "endmodule\n";
  }
  if (place == "module above") {
    return "module m;\n" + declaration + kVariables + kAssertion +
           "endmodule\n";
  }
  return "interface w;\n" + declaration + kVariables + kAssertion +
         "endinterface\nmodule m;\n  w u();\nendmodule\n";
}

TEST(DeclaredBeforeUse, AFormalInALaterClockIsNoUseOfTheSameNamedActual) {
  for (const char* place : kDeclarationPlaces) {
    for (const char* declaration : kLaterClockDeclarations) {
      const std::string kSource = InstancedSource(place, declaration, "ck");
      SCOPED_TRACE(kSource);
      EXPECT_TRUE(ElabOk(kSource));
    }
  }
}

TEST(DeclaredBeforeUse,
     AFormalBoundToAnotherNameOrOnlyInTheLeadingClockIsNoUse) {
  for (const char* place : kDeclarationPlaces) {
    for (const char* declaration : kLaterClockDeclarations) {
      const std::string kSource = InstancedSource(place, declaration, "clk");
      SCOPED_TRACE(kSource);
      EXPECT_TRUE(ElabOk(kSource));
    }
    const std::string kLeading = InstancedSource(
        place, "  property Q(ck, x, y); @(negedge ck) x; endproperty\n", "ck");
    SCOPED_TRACE(kLeading);
    EXPECT_TRUE(ElabOk(kLeading));
  }
}

constexpr const char* kDefaultedLaterClockDeclarations[] = {
    "  logic k;\n"
    "  sequence S(z, ck = k); @(negedge ck) z; endsequence\n"
    "  property Q(ck, x, y); @(posedge ck) x ##1 S(y); endproperty\n",
    "  logic k;\n"
    "  sequence S(ck = k, z); @(negedge ck) z; endsequence\n"
    "  property Q(ck, x, y); @(posedge ck) x ##1 S(, y); endproperty\n",
    "  logic k;\n"
    "  property R(z, ck = k); @(negedge ck) z; endproperty\n"
    "  property Q(ck, x, y); @(posedge ck) x |=> R(y); endproperty\n",
    "  logic k;\n"
    "  property R(ck = k, z); @(negedge ck) z; endproperty\n"
    "  property Q(ck, x, y); @(posedge ck) x |=> R(, y); endproperty\n"};

TEST(DeclaredBeforeUse,
     ANestedInstancesDefaultInALaterClockIsNoUseOfItsFormal) {
  for (const char* place : kDeclarationPlaces) {
    for (const char* declaration : kDefaultedLaterClockDeclarations) {
      const std::string kSource = InstancedSource(place, declaration, "ck");
      SCOPED_TRACE(kSource);
      EXPECT_TRUE(ElabOk(kSource));
    }
  }
}

TEST(DeclaredBeforeUse, AnActualInALaterClockAboveItsDeclarationIsReported) {
  for (const char* keyword : {"property", "sequence"}) {
    const std::string kDeclaration = std::format(
        "package pk;\n  {0} Q(ck, k, x, y); @(posedge ck) x ##1 "
        "@(negedge k) y; end{0}\nendpackage\n",
        keyword);
    SCOPED_TRACE(keyword);
    ElabFixture f;
    ElaborateSrc(kDeclaration +
                     "module m;\n"
                     "  logic ck, a, b;\n"
                     "  assert property (pk::Q(ck, late, a, b));\n"
                     "  logic late;\n"
                     "endmodule\n",
                 f);
    EXPECT_TRUE(UsedBeforeDeclared(f, "late", 6));
    EXPECT_TRUE(ElabOk(kDeclaration +
                       "module m;\n"
                       "  logic ck, a, b;\n"
                       "  logic late;\n"
                       "  assert property (pk::Q(ck, late, a, b));\n"
                       "endmodule\n"));
  }
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  logic ck, a, b;\n"
      "  assert property (@(posedge ck) a ##1 @(negedge late) b);\n"
      "  logic late;\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(UsedBeforeDeclared(f, "late", 3));
}

}  // namespace
