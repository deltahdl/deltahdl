#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>

#include "elaborator/rtlir.h"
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
    "package",         "import",        "unit",           "module above",
    "interface above", "program above", "generate above", "checker above"};

struct Instancing {
  std::string_view variables;
  std::string_view actuals;
  std::string_view below = "";
};

std::string InstancedSource(std::string_view place,
                            const std::string& declaration,
                            const Instancing& use) {
  const std::string kVariables =
      std::format("  logic {}, a, b;\n", use.variables);
  const std::string kAssertion =
      std::format("  assert property ({}Q({}, a, b));\n{}",
                  place == "package" ? "pk::" : "", use.actuals, use.below);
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
  if (place == "generate above") {
    return "module m;\n  if (1) begin : g\n" + declaration + kVariables +
           kAssertion + "  end\nendmodule\n";
  }
  const std::string kUnit(place.substr(0, place.find(' ')));
  return kUnit + " w;\n" + declaration + kVariables + kAssertion + "end" +
         kUnit + "\nmodule m;\n  w u();\nendmodule\n";
}

TEST(DeclaredBeforeUse, AFormalInALaterClockIsNoUseOfTheSameNamedActual) {
  for (const char* place : kDeclarationPlaces) {
    for (const char* declaration : kLaterClockDeclarations) {
      const std::string kSource =
          InstancedSource(place, declaration, {"ck", "ck"});
      SCOPED_TRACE(kSource);
      EXPECT_TRUE(ElabOk(kSource));
    }
  }
}

TEST(DeclaredBeforeUse,
     AFormalBoundToAnotherNameOrOnlyInTheLeadingClockIsNoUse) {
  for (const char* place : kDeclarationPlaces) {
    for (const char* declaration : kLaterClockDeclarations) {
      const std::string kSource =
          InstancedSource(place, declaration, {"clk", "clk"});
      SCOPED_TRACE(kSource);
      EXPECT_TRUE(ElabOk(kSource));
    }
    const std::string kLeading = InstancedSource(
        place, "  property Q(ck, x, y); @(negedge ck) x; endproperty\n",
        {"ck", "ck"});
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
      const std::string kSource =
          InstancedSource(place, declaration, {"ck", "ck"});
      SCOPED_TRACE(kSource);
      EXPECT_TRUE(ElabOk(kSource));
    }
  }
}

uint32_t AssertionLine(const std::string& source) {
  const auto kAbove = source.substr(0, source.find("assert property"));
  return 1 + static_cast<uint32_t>(std::ranges::count(kAbove, '\n'));
}

void ExpectLaterClockActualReported(std::string_view place) {
  for (const char* keyword : {"property", "sequence"}) {
    const std::string kDeclaration = std::format(
        "  {0} Q(ck, k, x, y); @(posedge ck) x ##1 @(negedge k) y; "
        "end{0}\n",
        keyword);
    const std::string kReported = InstancedSource(
        place, kDeclaration, {"ck", "ck, late", "  logic late;\n"});
    SCOPED_TRACE(kReported);
    ElabFixture f;
    ElaborateSrc(kReported, f);
    EXPECT_TRUE(UsedBeforeDeclared(f, "late", AssertionLine(kReported)));
    EXPECT_TRUE(
        ElabOk(InstancedSource(place, kDeclaration, {"ck, late", "ck, late"})));
  }
}

TEST(DeclaredBeforeUse, AnActualInALaterClockAboveItsDeclarationIsReported) {
  for (const char* place : kDeclarationPlaces) {
    if (std::string_view(place) != "generate above") {
      ExpectLaterClockActualReported(place);
    }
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

TEST(
    DeclaredBeforeUse,
    DISABLED_AnActualInALaterClockAboveItsDeclarationInAGenerateBlockIsReported) {
  ExpectLaterClockActualReported("generate above");
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  if (1) begin : g\n"
      "    logic ck, a, b;\n"
      "    assert property (@(posedge ck) a ##1 @(negedge late) b);\n"
      "    logic late;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(UsedBeforeDeclared(f, "late", 4));
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  if (1) begin : g\n"
             "    logic ck, a, b, late;\n"
             "    assert property (@(posedge ck) a ##1 @(negedge late) b);\n"
             "  end\n"
             "endmodule\n"));
}

std::string InTypedefPlace(std::string_view place, const std::string& body) {
  if (place == "unit") return body + "module t;\nendmodule\n";
  if (place == "generate") {
    return "module t;\n  if (1) begin : g\n" + body + "  end\nendmodule\n";
  }
  if (place == "task" || place == "function" || place == "block") {
    const std::string kOpen = place == "task"       ? "  task tk;\n"
                              : place == "function" ? "  function void f();\n"
                                                    : "  initial begin\n";
    const std::string kClose = place == "task"       ? "  endtask\n"
                               : place == "function" ? "  endfunction\n"
                                                     : "  end\n";
    return "module t;\n" + kOpen + body + kClose + "endmodule\n";
  }
  const std::string kKeyword(place);
  const std::string kUse =
      place == "interface" || place == "program" ? "  w0 u();\n" : "";
  return kKeyword + " w0;\n" + body + "end" + kKeyword + "\nmodule t;\n" +
         kUse + "endmodule\n";
}

struct TypedefPlace {
  std::string_view place;
  uint32_t line;
};

constexpr TypedefPlace kTypedefPlaces[] = {
    {"module", 2},   {"interface", 2}, {"program", 2},  {"package", 2},
    {"class", 2},    {"unit", 1},      {"generate", 3}, {"task", 3},
    {"function", 3}, {"block", 3}};

TEST(DeclaredBeforeUse,
     TypedefsWhoseTypeOperatorsNameEachOthersLaterVariablesAreReported) {
  for (const TypedefPlace& at : kTypedefPlaces) {
    const std::string kSource = InTypedefPlace(
        at.place,
        "  typedef type(w) tv;\n  tv v;\n  typedef type(v) tw;\n  tw w;\n");
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(UsedBeforeDeclared(f, "w", at.line));
  }
}

TEST(DeclaredBeforeUse,
     TypedefsWhoseTypeOperatorsNameEarlierVariablesAreAccepted) {
  for (const TypedefPlace& at : kTypedefPlaces) {
    const std::string kSource =
        InTypedefPlace(at.place,
                       "  int w;\n  typedef type(w) tv;\n  tv v;\n"
                       "  typedef type(v) tw;\n  tw x;\n");
    SCOPED_TRACE(kSource);
    EXPECT_TRUE(ElabOk(kSource));
  }
  ElabFixture f;
  const auto* design = ElaborateSrc(
      InTypedefPlace("module", "  int w;\n  typedef type(w) tv;\n  tv v;\n"),
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto& variables = design->top_modules[0]->variables;
  const auto kV = std::ranges::find(variables, "v", &RtlirVariable::name);
  ASSERT_NE(kV, variables.end());
  EXPECT_EQ(kV->width, 32u);
}

}  // namespace
