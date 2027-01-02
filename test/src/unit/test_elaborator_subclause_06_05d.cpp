#include <gtest/gtest.h>

#include <algorithm>
#include <cstdint>
#include <format>
#include <iterator>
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

TEST(DeclaredBeforeUse,
     AnActualInALaterClockAboveItsDeclarationInAGenerateBlockIsReported) {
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

struct TypedefWrapper {
  std::string_view place;
  std::string_view open;
  std::string_view close;
};

constexpr TypedefWrapper kTypedefWrappers[] = {
    {"unit", "", "module t;\n"},
    {"generate", "module t;\n  if (1) begin : g\n", "  end\n"},
    {"task", "module t;\n  task tk;\n", "  endtask\n"},
    {"function", "module t;\n  function void f();\n", "  endfunction\n"},
    {"block", "module t;\n  initial begin\n", "  end\n"}};

std::string InTypedefPlace(std::string_view place, const std::string& body) {
  const auto* wrapper =
      std::ranges::find(kTypedefWrappers, place, &TypedefWrapper::place);
  if (wrapper != std::end(kTypedefWrappers)) {
    return std::format("{}{}{}endmodule\n", wrapper->open, body,
                       wrapper->close);
  }
  const bool kInstanced = place != "package" && place != "class";
  return std::format("{0} w0;\n{1}end{0}\nmodule t;\n{2}endmodule\n", place,
                     body, kInstanced ? "  w0 u();\n" : "");
}

struct TypedefPlace {
  std::string_view place;
  uint32_t line;
  std::string_view name;
};

class TypedefsNamingVariables : public ::testing::TestWithParam<TypedefPlace> {
};

TEST_P(TypedefsNamingVariables, EachOthersLaterVariablesAreReported) {
  const std::string kSource = InTypedefPlace(
      GetParam().place,
      "  typedef type(w) tv;\n  tv v;\n  typedef type(v) tw;\n  tw w;\n");
  SCOPED_TRACE(kSource);
  ElabFixture f;
  ElaborateSrc(kSource, f);
  EXPECT_TRUE(UsedBeforeDeclared(f, "w", GetParam().line));
}

TEST_P(TypedefsNamingVariables, EarlierVariablesAreAccepted) {
  const std::string kSource =
      InTypedefPlace(GetParam().place,
                     "  int w;\n  typedef type(w) tv;\n  tv v;\n"
                     "  typedef type(v) tw;\n  tw x;\n");
  SCOPED_TRACE(kSource);
  EXPECT_TRUE(ElabOk(kSource));
}

INSTANTIATE_TEST_SUITE_P(
    EveryPlaceATypedefStands, TypedefsNamingVariables,
    ::testing::Values(TypedefPlace{"module", 2, "Module"},
                      TypedefPlace{"interface", 2, "Interface"},
                      TypedefPlace{"program", 2, "Program"},
                      TypedefPlace{"checker", 2, "Checker"},
                      TypedefPlace{"package", 2, "Package"},
                      TypedefPlace{"class", 2, "Class"},
                      TypedefPlace{"unit", 1, "CompilationUnit"},
                      TypedefPlace{"generate", 3, "GenerateBlock"},
                      TypedefPlace{"task", 3, "Task"},
                      TypedefPlace{"function", 3, "Function"},
                      TypedefPlace{"block", 3, "ProceduralBlock"}),
    [](const ::testing::TestParamInfo<TypedefPlace>& info) {
      return std::string(info.param.name);
    });

TEST(DeclaredBeforeUse, ATypeOperatorOnAnEarlierVariableTakesItsType) {
  ElabFixture f;
  const auto* design = ElaborateSrc(
      "module t;\n  int w;\n  typedef type(w) tv;\n  tv v;\nendmodule\n", f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  const auto& variables = design->top_modules[0]->variables;
  const auto kV = std::ranges::find(variables, "v", &RtlirVariable::name);
  ASSERT_NE(kV, variables.end());
  EXPECT_EQ(kV->width, 32u);
}

TEST(DeclaredBeforeUse, ANameAnOuterScopeSuppliesMayStandAboveAnInnerOne) {
  for (const char* src :
       {"package q; int other; endpackage\n"
        "package p; int x; endpackage\n"
        "import q::*;\n"
        "import p::*;\n"
        "class C;\n"
        "  function void f(); x = 1; endfunction\n"
        "  int x;\n"
        "endclass\n"
        "module t; endmodule\n",
        "let x = 3;\n"
        "class C;\n"
        "  function int f(); return x; endfunction\n"
        "  int x;\n"
        "endclass\n"
        "module t; endmodule\n",
        "package p; int x; endpackage\n"
        "import p::*;\n"
        "module t; int y; initial y = x; int x; endmodule\n",
        "package p; int x; endpackage\n"
        "int x;\n"
        "module t; int y; initial y = x; int x; endmodule\n"
        "import p::*;\n",
        "module outer;\n"
        "  int x = 4;\n"
        "  module inner; int y; initial y = x; int x; endmodule\n"
        "endmodule\n"}) {
    EXPECT_TRUE(ElabOk(src)) << src;
  }
}

struct ImportingScope {
  const char* above;
  const char* use;
  const char* below;
};

constexpr ImportingScope kImportingScopes[] = {
    {"",
     "module t;\n"
     "  int y;\n"
     "  initial y = x;  // use\n"
     "  int x;\n"
     "endmodule\n",
     ""},
    {"module t;\n",
     "  if (1) begin : g\n"
     "    int y;\n"
     "    initial y = x;  // use\n"
     "    int x;\n"
     "  end\n",
     "endmodule\n"},
    {"package r;\n",
     "  function automatic int f();\n"
     "    int y = x;  // use\n"
     "    int x;\n"
     "    return y;\n"
     "  endfunction\n",
     "endpackage\n"
     "module t; endmodule\n"},
    {"",
     "class C;\n"
     "  function void f();\n"
     "    x = 1;  // use\n"
     "  endfunction\n"
     "  int x;\n"
     "endclass\n",
     "module t; endmodule\n"},
    {"",
     "module t;\n"
     "  bit c;\n"
     "  assert property (@(posedge c) x);  // use\n"
     "  bit x;\n"
     "endmodule\n",
     ""},
    {"module t;\n"
     "  bit c;\n",
     "  if (1) begin : g\n"
     "    assert property (@(posedge c) x);  // use\n"
     "    bit x;\n"
     "  end\n",
     "endmodule\n"}};

TEST(DeclaredBeforeUse, OnlyAnImportAboveTheUseSuppliesTheName) {
  for (const char* import_decl : {"import p::*;\n", "import p::x;\n"}) {
    for (const ImportingScope& scope : kImportingScopes) {
      const std::string kAbove =
          std::format("package p; bit x; endpackage\n{}{}{}{}", scope.above,
                      import_decl, scope.use, scope.below);
      EXPECT_TRUE(ElabOk(kAbove)) << kAbove;
      const std::string kBelow =
          std::format("package p; bit x; endpackage\n{}{}{}{}", scope.above,
                      scope.use, import_decl, scope.below);
      ElabFixture f;
      ElaborateSrc(kBelow, f, "t");
      EXPECT_TRUE(UsedBeforeDeclared(f, "x", LineHolding(kBelow, "// use")))
          << kBelow;
    }
  }
}

TEST(DeclaredBeforeUse, APackageSuppliesOnlyTheImportsItExports) {
  const auto kExporting = [](std::string_view name) {
    return std::format(
        "package p; bit x, z; endpackage\n"
        "package q; import p::*; export p::{}; endpackage\n"
        "import q::*;\n"
        "module t;\n"
        "  int y;\n"
        "  initial y = x;\n"
        "  int x;\n"
        "endmodule\n",
        name);
  };
  EXPECT_TRUE(ElabOk(kExporting("x")));
  ElabFixture f;
  ElaborateSrc(kExporting("z"), f, "t");
  EXPECT_TRUE(UsedBeforeDeclared(f, "x", 6));
}

std::string WithLaterVariable(std::string_view type, std::string_view use) {
  return std::format(
      "module t;\n"
      "  {}\n"
      "  if (1) begin : g\n"
      "    int y;\n"
      "    {}\n"
      "    int T;\n"
      "  end\n"
      "endmodule\n",
      type, use);
}

TEST(TypeNamedLikeALaterVariable, IsNoDataToReadOrWriteAboveIt) {
  for (std::string_view use :
       {"initial y = T;", "initial T = 4;", "initial $display(\"%0d\", T);",
        "initial y = $clog2(T);", "initial assert (T);",
        "initial y = $bits(W[T:0]);", "assign y = T;"}) {
    ElabFixture f;
    ElaborateSrc(
        WithLaterVariable("typedef byte T; typedef logic [7:0] W;", use), f,
        "t");
    EXPECT_TRUE(UsedBeforeDeclared(f, "T", 5)) << use;
  }
}

TEST(TypeNamedLikeALaterVariable, IsNamedAboveItWhereATypeMayStand) {
  for (std::string_view use :
       {"initial y = $bits(T);", "localparam int K = $size(T);",
        "initial assert ($bits(T) == 8);", "var type(T) z;",
        "function type(T) f(); return 0; endfunction",
        "initial y = $bits(T[1:0]);", "initial y = type(T) == type(byte);"}) {
    EXPECT_TRUE(ElabOk(WithLaterVariable("typedef logic [7:0] T;", use)))
        << use;
  }
  EXPECT_TRUE(ElabOk(WithLaterVariable(
      "class T; endclass", "initial $display(\"%s\", $typename(T));")));
}

TEST(TypeNamedLikeALaterVariable, IsNotReachedWhereItIsDeclaredBelowTheUse) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  if (1) begin : g\n"
      "    localparam int K = $bits(T);\n"
      "    int T;\n"
      "  end\n"
      "  typedef byte T;\n"
      "endmodule\n",
      f, "t");
  EXPECT_TRUE(UsedBeforeDeclared(f, "T", 3));
}

TEST(WritersOfTheDesign, OnesInsideAnInstanceAndAboveItAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(module mid;
  logic a, b, c, d = 0;
  assign a = 0;
  assign b = 0;
  initial c = 0;
endmodule
module t;
  mid m();
  assign m.a = 1;
  initial m.b = 1;
  assign m.c = 1;
  assign m.d = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'm.a'", 9,
      "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'b' has both a continuous assignment and "
                            "a procedural assignment",
                            4, "10.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'm.c' has both a continuous assignment "
                            "and a procedural assignment",
                            11, "10.3.2"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "variable 'm.d' has both an initializer and a continuous assignment", 12,
      "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

TEST(WritersOfTheDesign, OnesThroughInterfacePortsAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(interface bus;
  logic v, w;
endinterface
module mid(bus b);
  assign b.v = 0;
endmodule
module low(bus b);
  assign b.w = 0;
endmodule
module t;
  bus i();
  mid m(i);
  mid n(i);
  low l(i);
  assign i.w = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'b.v'", 5,
      "6.5"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'i.w'", 15,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(WritersOfTheDesign, OnesFromBelowAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(module mid;
  assign t.v = 1;
  initial t.u = 1;
endmodule
module t;
  logic v, u;
  assign v = 0;
  assign u = 0;
  mid m();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 't.v'", 2,
      "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'u' has both a continuous assignment and "
                            "a procedural assignment",
                            8, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(WritersOfTheDesign, OutputPortsAreAmongThem) {
  ElabFixture f;
  ElaborateSrc(R"(module drv(output logic o);
  assign o = 1;
endmodule
module mid;
  logic v;
endmodule
module t;
  struct packed { logic a, b; } s;
  drv d(s.a);
  if (1) begin : g
    assign s.a = 0;
    drv e(s.b);
  end
  mid m();
  if (1) begin : h
    drv f(m.v);
  end
  assign m.v = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.a'", 11,
      "6.5"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 'm.v'", 16,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(WritersOfTheDesign, TwoOutputsOfOneInstanceAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(module drv(output logic o, p);
  assign {o, p} = 2'b10;
endmodule
module t;
  struct packed { logic a, b, c; } s;
  drv d(s.a, s.a);
  buf (s.b, s.b, 1'b1);
  drv e(s.c, );
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.a'", 6,
      "6.5"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.b'", 7,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(WritersOfTheDesign, PartsOfConcatenationsAreAmongThem) {
  ElabFixture f;
  ElaborateSrc(R"(module t;
  struct packed { logic a, b; } s, u;
  logic x, y;
  assign {s.a, x} = 2'b11;
  assign s.a = 0;
  assign {u.a, y} = 2'b11;
  initial u.a = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.a'", 5,
      "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'u.a' has both a continuous assignment "
                            "and a procedural assignment",
                            6, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(InputPortsOfOneVariable, TwoListedPortsAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(module a(.p(v), .q(v));
  input v;
  logic v;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "more than one input port assigns 'v'", 1, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InputPortsOfOneVariable, TwoUnnamedOnesOfOneBitAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(module a(v[1:0], v[0]);
  input [1:0] v;
  logic [1:0] v;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "more than one input port assigns 'v[0]'", 1,
                            "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InputPortsOfOneVariable, OnePortMayNameABitTwice) {
  ElabFixture f;
  ElaborateSrc(R"(module a(input .p({v[0], v[0]}));
  logic [1:0] v;
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(VariableOutsideModules, AnInitializedOneIsNotAssignedContinuously) {
  ElabFixture f;
  ElaborateSrc(R"(logic v = 0;
package p;
  logic w = 0;
endpackage
module t;
  assign v = 1;
  assign p::w = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' has both an initializer and a continu"
                            "ous assignment",
                            6, "10.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'p.w' has both an initializer and a conti"
                            "nuous assignment",
                            7, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(VariableOutsideModules, TwoModulesDoNotWriteOneOfAPackage) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  logic a;
  logic b;
  logic c;
endpackage
module low;
  assign p::a = 1;
  initial p::b = 1;
  always_comb p::c = 1;
endmodule
module t;
  assign p::a = 0;
  assign p::b = 0;
  always_comb p::c = 0;
  low m();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments drive overlapping "
                            "element 'p.a'",
                            12, "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'p.b' has both a continuous assignment and"
                            " a procedural assignment",
                            13, "10.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'p.c' driven by multiple always_comb/alwa"
                            "ys_latch/always_ff processes",
                            14, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(VariableOutsideModules, TwoModulesDoNotWriteOneOfTheUnit) {
  ElabFixture f;
  ElaborateSrc(R"(logic a;
logic b;
logic c;
module low;
  assign a = 1;
  initial $unit::b = 1;
  always_comb c = 1;
endmodule
module t;
  assign a = 0;
  assign b = 0;
  always_comb $unit::c = 0;
  low m();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments drive overlapping "
                            "element 'a'",
                            10, "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'b' has both a continuous assignment and a"
                            " procedural assignment",
                            11, "10.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'c' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            12, "9.2.2.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(VariableOutsideModules, TwoNamesMayStandForOne) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  logic v;
  logic w;
  logic g;
endpackage
package q;
  import p::w;
  export p::w;
endpackage
logic x;
module t;
  import p::v;
  logic y;
  if (1) begin : blk
    import p::g;
    always_comb g = 1;
  end
  assign p::g = 0;
  assign v = 1;
  assign p::v = 0;
  assign p::w = 1;
  assign q::w = 0;
  always_comb x = 1;
  always_comb $unit::x = 0;
  assign y = 1;
  initial t.y = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'g' driven by always_comb and continuous "
                            "assignment",
                            16, "10.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments drive overlapping "
                            "element 'p.v'",
                            20, "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments drive overlapping "
                            "element 'q.w'",
                            22, "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'x' driven by multiple always_comb/always"
                            "_latch/always_ff processes",
                            24, "9.2.2.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'y' has both a continuous assignment and a"
                            " procedural assignment",
                            25, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 5u);
}

TEST(VariableOutsideModules, AFunctionBesideOneWritesItToo) {
  ElabFixture f;
  ElaborateSrc(R"(logic v;
function void f();
  v = 0;
endfunction
package p;
  logic w;
  function void g();
    w = 0;
  endfunction
endpackage
module t;
  import p::*;
  assign v = 1;
  assign w = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'v' has both a continuous assignment and a"
                            " procedural assignment",
                            13, "10.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 'w' has both a continuous assignment and a"
                            " procedural assignment",
                            14, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(VariableOutsideModules, TwoInstancesDoNotWriteOne) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  logic v;
endpackage
logic w;
module low;
  assign p::v = 1;
  assign w = 1;
endmodule
module t;
  low a();
  low b();
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments drive overlapping "
                            "element 'p.v'",
                            6, "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments drive overlapping "
                            "element 'w'",
                            7, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(VariableOutsideModules, DISABLED_ABlocksImportStandsForThePackagesOwn) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  logic g;
endpackage
module t;
  if (1) begin : blk
    import p::g;
    assign g = 1;
  end
  assign p::g = 0;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "multiple continuous assignments drive overlapping "
                            "element 'p.g'",
                            9, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InputPortsOfOneVariable, AMemberOfOneIsNotAssigned) {
  ElabFixture f;
  ElaborateSrc(R"(typedef struct { logic f; logic g; } pair;
module t(input var pair s);
  assign s.f = 1;
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'s.f' is assigned by an input port and cannot be t"
                            "he target of an assignment",
                            3, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(InputPortsOfOneVariable, ThoseOfSharedBitsAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(module a(input .p(v[1:0]), input .q(v[0]));
  logic [1:0] v;
endmodule
module b(input .p(v), input .q(v));
  logic v;
endmodule
module t;
  a x(.p(2'b10), .q(1'b0));
  b y(.p(1'b1), .q(1'b1));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "more than one input port assigns 'v[0]'", 1,
                            "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "more than one input port assigns 'v'", 4, "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(InputPortsOfOneVariable, ANetMayHaveMoreThanOne) {
  ElabFixture f;
  ElaborateSrc(R"(module a(v[1], v[1]);
  input [1:0] v;
endmodule
module c(.p(v), .q(v[0]));
  input [1:0] v;
  wire [1:0] v;
endmodule
module t;
  a x(1'b1, 1'b1);
  c z(.p(2'b11), .q(1'b1));
endmodule
)",
               f);
  EXPECT_FALSE(f.has_errors);
}

TEST(InputListedInPart, IsNotAssignedInTheModule) {
  ElabFixture f;
  ElaborateSrc(R"(module a(v[1]);
  input [1:0] v;
  logic [1:0] v;
  assign v[1] = 1;
  assign v[0] = 1;
endmodule
module b(v[1]);
  input [1:0] v;
  logic [1:0] v;
  initial v[1] = 1;
endmodule
module c(v[1]);
  input [1:0] v;
  logic [1:0] v;
  initial v[0] = 1;
endmodule
module t;
  a x(1'b1);
  b y(1'b1);
  c z(1'b1);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'v[1]' is assigned by an input port and cannot be "
                            "the target of an assignment",
                            4, "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'v[0]' is assigned by an input port and cannot be "
                            "the target of an assignment",
                            5, "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' is declared as an input port and cann"
                            "ot be the target of an assignment",
                            10, "23.3.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "variable 'v' is declared as an input port and cann"
                            "ot be the target of an assignment",
                            15, "23.3.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

}  // namespace
