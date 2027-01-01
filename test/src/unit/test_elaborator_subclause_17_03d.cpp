#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_port_connection_elab.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

const char* const kNoLvalue =
    "the output actual of the formal 'failure' of checker 'c' is neither a "
    "variable nor a net lvalue";

const char* const kOutputCheckers =
    "checker c(logic clk, output bit failure);\n"
    "  a1: assert property (@(posedge clk) 1) failure = 1'b0;\n"
    "    else failure = 1'b1;\n"
    "endchecker\n"
    "checker c2(logic clk, output bit [1:0] failure);\n"
    "  a1: assert property (@(posedge clk) 1) failure = 2'b00;\n"
    "    else failure = 2'b11;\n"
    "endchecker\n";

const char* const kOutputPackage =
    "package pk;\n"
    "  typedef enum bit {E0, E1} pe_t;\n"
    "  parameter bit PP = 0;\n"
    "  bit v;\n"
    "endpackage\n";

void ExpectOutputs(const std::string& src,
                   const std::vector<std::string>& reported,
                   const std::vector<std::string>& accepted) {
  ElabFixture f;
  ElaborateSrc(src, f, "m");
  for (const auto& marker : reported) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNoLvalue,
                              LineHolding(src, marker), "17.3"))
        << marker << "\n"
        << src;
  }
  for (const auto& marker : accepted) {
    EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), LineHolding(src, marker)))
        << marker << "\n"
        << src;
  }
}

std::string OutputModule(const std::string& items) {
  return std::string(kOutputCheckers) + kOutputPackage +
         "module sub;\n  bit x;\nendmodule\n"
         "module m;\n"
         "  logic clk;\n"
         "  bit v, a, b;\n"
         "  bit [3:0] vec;\n"
         "  int i;\n"
         "  wire w;\n"
         "  wire [3:0] wv;\n"
         "  typedef bit [1:0] pair_t;\n" +
         items + "endmodule\n";
}

TEST(CheckerOutputActual, ANetAndItsConstantSelectsAreAccepted) {
  ExpectOutputs(OutputModule("  c u1(clk, w);\n"
                             "  c u2(clk, wv[1]);\n"
                             "  c2 u3(clk, wv[1:0]);\n"
                             "  c2 u4(clk, {wv[2], wv[3]});\n"
                             "  c2 u5(clk, {w, v});\n"),
                {}, {"c u1(", "c u2(", "c2 u3(", "c2 u4(", "c2 u5("});
}

TEST(CheckerOutputActual, VariableSelectsAreAccepted) {
  ExpectOutputs(OutputModule("  c u1(clk, vec[i]);\n"
                             "  c2 u2(clk, vec[3:2]);\n"
                             "  c2 u3(clk, vec[0+:2]);\n"),
                {}, {"c u1(", "c2 u2(", "c2 u3("});
}

TEST(CheckerOutputActual, AHierarchicalOrPackageVariableIsAccepted) {
  ExpectOutputs(OutputModule("  sub s();\n"
                             "  c u1(clk, s.x);\n"
                             "  c u2(clk, pk::v);\n"),
                {}, {"c u1(", "c u2("});
}

TEST(CheckerOutputActual, DISABLED_AStreamOrAnAssignmentPatternIsAccepted) {
  ExpectOutputs(OutputModule("  c2 u1(clk, {>>{a, b}});\n"
                             "  c2 u2(clk, '{a, b});\n"
                             "  c2 u3(clk, pair_t'{a, b});\n"),
                {}, {"c2 u1(", "c2 u2(", "c2 u3("});
}

TEST(CheckerOutputActual, AnImplicitConnectionToAVariableIsAccepted) {
  for (const char* instance : {"  c u(.clk, .failure);\n", "  c u(.*);\n"}) {
    SCOPED_TRACE(instance);
    ExpectOutputs(std::string(kOutputCheckers) +
                      "module m;\n"
                      "  logic clk;\n"
                      "  bit failure;\n" +
                      instance + "endmodule\n",
                  {}, {"c u("});
  }
}

const char* const kModuleForbidden[] = {
    "1'b0", "f()", "P", "LP", "A", "pk::E1", "pk::PP", "SP", "wv[i]",
};

std::string ForbiddenInstances(const char* const* forms, size_t count,
                               std::vector<std::string>& reported,
                               const std::string& indent) {
  std::string items;
  for (size_t n = 0; n < count; ++n) {
    std::string marker = "c u" + std::to_string(n) + "(";
    items += indent + marker + "clk, " + forms[n] + ");\n";
    reported.push_back(marker);
  }
  return items;
}

const char* const kModuleDeclarations =
    "  parameter bit P = 0;\n"
    "  localparam bit LP = 0;\n"
    "  typedef enum bit {A, B} e_t;\n"
    "  specparam SP = 1;\n"
    "  function bit f();\n"
    "    return 0;\n"
    "  endfunction\n";

TEST(CheckerOutputActual,
     DISABLED_ANamedConstantOrAVariableIndexedNetIsReported) {
  std::vector<std::string> reported;
  std::string items =
      kModuleDeclarations +
      ForbiddenInstances(kModuleForbidden, std::size(kModuleForbidden),
                         reported, "  ") +
      "  c uok(clk, v);\n";
  ExpectOutputs(OutputModule(items), reported, {"c uok("});
}

TEST(CheckerOutputActual, DISABLED_AConcatenationHoldingAConstantIsReported) {
  std::string src = OutputModule(std::string(kModuleDeclarations) +
                                 "  bit v1, v2, v3;\n  c2 u1(clk, {v1, P});\n"
                                 "  c2 u2(clk, {v2, 1'b0});\n"
                                 "  c2 uok(clk, {v3, a});\n");
  ElabFixture f;
  ElaborateSrc(src, f, "m");
  for (const char* marker : {"c2 u1(", "c2 u2("}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "the output actual of the formal 'failure' of "
                              "checker 'c2' is neither a variable nor a net "
                              "lvalue",
                              LineHolding(src, marker), "17.3"))
        << marker;
  }
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), LineHolding(src, "c2 uok(")));
}

TEST(CheckerOutputActual, DISABLED_AGenvarIsReported) {
  ExpectOutputs(OutputModule("  for (genvar gi = 0; gi < 1; gi++) begin : lg\n"
                             "    c ug(clk, gi);\n"
                             "  end\n"),
                {"c ug("}, {});
}

TEST(CheckerOutputActual, DISABLED_AParameterConnectedByNameIsReported) {
  ExpectOutputs(OutputModule(std::string(kModuleDeclarations) +
                             "  c u1(.clk(clk), .failure(P));\n"
                             "  c uok(.clk(clk), .failure(v));\n"),
                {"c u1("}, {"c uok("});
}

TEST(CheckerOutputActual, DISABLED_AnImplicitConnectionToAParameterIsReported) {
  ExpectOutputs(std::string(kOutputCheckers) +
                    "module m;\n"
                    "  logic clk;\n"
                    "  parameter bit failure = 0;\n"
                    "  c u1(.clk, .failure);\n"
                    "  c u2(.*);\n"
                    "endmodule\n",
                {"c u1(", "c u2("}, {});
}

const char* const kScopeForbidden[] = {"1'b0", "f()", "P", "A", "pk::E1"};

const char* const kScopeDeclarations =
    "  parameter bit P = 0;\n"
    "  typedef enum bit {A, B} e_t;\n"
    "  function bit f();\n"
    "    return 0;\n"
    "  endfunction\n"
    "  bit v;\n";

TEST(CheckerOutputActual,
     DISABLED_EachConstantIsReportedInAnInterfaceOrProgram) {
  for (const char* keyword : {"interface", "program"}) {
    SCOPED_TRACE(keyword);
    std::vector<std::string> reported;
    std::string body = ForbiddenInstances(
        kScopeForbidden, std::size(kScopeForbidden), reported, "  ");
    ExpectOutputs(std::string(kOutputCheckers) + kOutputPackage + keyword +
                      " box(input logic clk);\n" + kScopeDeclarations + body +
                      "  c uok(clk, v);\nend" + keyword +
                      "\nmodule m;\n  logic clk;\n  box b(clk);\nendmodule\n",
                  reported, {"c uok("});
  }
}

TEST(CheckerOutputActual, DISABLED_EachConstantIsReportedInAChecker) {
  const char* const kCheckerForbidden[] = {"1'b0", "f()", "A", "pk::E1",
                                           "pk::PP"};
  std::vector<std::string> reported;
  std::string body = ForbiddenInstances(
      kCheckerForbidden, std::size(kCheckerForbidden), reported, "  ");
  ExpectOutputs(std::string(kOutputCheckers) + kOutputPackage +
                    "checker box(logic clk);\n"
                    "  typedef enum bit {A, B} e_t;\n"
                    "  function bit f();\n"
                    "    return 0;\n"
                    "  endfunction\n"
                    "  bit v;\n" +
                    body +
                    "  c uok(clk, v);\n"
                    "endchecker\n"
                    "module m;\n  logic clk;\n  box b(clk);\nendmodule\n",
                reported, {"c uok("});
}

TEST(CheckerOutputActual, DISABLED_EachConstantIsReportedInAGenerateBlock) {
  const char* const kOpens[] = {
      "  if (1) begin : g\n", "  case (1)\n  1: begin : g\n",
      "  for (genvar gi = 0; gi < 1; gi++) begin : g\n"};
  const char* const kCloses[] = {"  end\n", "  end\n  endcase\n", "  end\n"};
  for (size_t n = 0; n < 3; ++n) {
    SCOPED_TRACE(kOpens[n]);
    std::vector<std::string> reported;
    std::string body = ForbiddenInstances(
        kScopeForbidden, std::size(kScopeForbidden), reported, "    ");
    reported.push_back("c uop(");
    ExpectOutputs(OutputModule(std::string(kModuleDeclarations) + kOpens[n] +
                               body + "    c uok(clk, v);\n" +
                               "    c uop(clk, a & b);\n" + kCloses[n]),
                  reported, {"c uok("});
  }
}

TEST(CheckerOutputActual,
     DISABLED_EachConstantIsReportedFromAProceduralInstance) {
  for (const char* procedure : {"always @(posedge clk)", "initial"}) {
    SCOPED_TRACE(procedure);
    std::vector<std::string> reported;
    std::string body = ForbiddenInstances(
        kScopeForbidden, std::size(kScopeForbidden), reported, "    ");
    ExpectOutputs(
        OutputModule(std::string(kModuleDeclarations) + "  " + procedure +
                     " begin\n" + body + "    c uok(clk, v);\n  end\n"),
        reported, {"c uok("});
  }
}

const char* const kPortChecker =
    "checker pc(logic clk, logic a, k = 1'b1);\n"
    "  a1: assert property (@(posedge clk) a && k);\n"
    "endchecker\n";

TEST(CheckerImplicitConnection, ANameWithNoDeclarationIsReported) {
  std::string src = std::string(kPortChecker) +
                    "module m;\n"
                    "  logic clk, a;\n"
                    "  pc u1(.clk, .a, .k);\n"
                    "  pc u2(.clk, .a, .k());\n"
                    "endmodule\n";
  ElabFixture f;
  ElaborateSrc(src, f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "implicit named port connection '.k' requires "
                            "signal 'k' to be declared in the instantiating "
                            "scope",
                            LineHolding(src, "pc u1("), "23.3.2.3"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), LineHolding(src, "pc u2(")));
}

TEST(CheckerImplicitConnection,
     AWildcardFindingNothingForAFormalWithNoDefault) {
  std::string src =
      "checker nd(logic clk, logic a, logic k);\n"
      "  a1: assert property (@(posedge clk) a && k);\n"
      "endchecker\n" +
      std::string(kPortChecker) +
      "module m;\n"
      "  logic clk, a;\n"
      "  nd u1(.*);\n"
      "  pc u2(.*);\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(src, f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "finds no declaration of 'k'",
                            LineHolding(src, "nd u1("), "23.3.2.4"));
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), LineHolding(src, "pc u2(")));
}

std::string InstanceBetween(const std::string& before, const char* list,
                            const std::string& after) {
  return "module m;\n  logic clk, a;\n" + before + "c u(" + list + ");\n" +
         after + "endmodule\n";
}

bool AcceptsEachImplicitForm(const std::string& checker,
                             const std::string& before,
                             const std::string& after) {
  bool accepted = true;
  for (const char* list : {".clk, .n", ".*", ".clk(clk), .n(n)"}) {
    const std::string kSrc = checker + InstanceBetween(before, list, after);
    ElabFixture f;
    ElaborateSrc(kSrc, f, "m");
    EXPECT_FALSE(f.diag.HasErrors()) << kSrc;
    accepted = accepted && !f.diag.HasErrors();
  }
  return accepted;
}

struct DeclaredActual {
  const char* checker;
  const char* declaration;
};

const DeclaredActual kDeclaredActuals[] = {
    {"checker c(logic clk, sequence n);\n"
     "  a1: assert property (@(posedge clk) n);\nendchecker\n",
     "sequence n;\n  a;\nendsequence\n"},
    {"checker c(logic clk, property n);\n"
     "  a1: assert property (@(posedge clk) n);\nendchecker\n",
     "property n;\n  a;\nendproperty\n"},
    {"checker c(event n, logic clk);\n"
     "  a1: assert property (@n clk);\nendchecker\n",
     "clocking n @(posedge clk);\nendclocking\n"},
};

TEST(CheckerImplicitConnection, AnAssertionItemsDeclarationIsTheActual) {
  for (const DeclaredActual& each : kDeclaredActuals) {
    const std::string kDeclaration = each.declaration;
    EXPECT_TRUE(AcceptsEachImplicitForm(each.checker, kDeclaration, ""));
    EXPECT_TRUE(AcceptsEachImplicitForm(
        each.checker, "if (1) begin : g\n" + kDeclaration, "end\n"));
    EXPECT_TRUE(AcceptsEachImplicitForm(
        each.checker, kDeclaration + "if (1) begin : g\n", "end\n"));
    EXPECT_TRUE(AcceptsEachImplicitForm(
        each.checker,
        "for (genvar i = 0; i < 2; i++) begin : g\n" + kDeclaration, "end\n"));
  }
}

std::vector<std::string> ModulesDeclaringOutOfScope(
    std::string_view declaration) {
  const std::string kBlock =
      std::format("if (1) begin : g\n{}end\n", declaration);
  return {
      "module m;\n  logic clk, a;\nc u(.*);\nendmodule\n",
      std::format("module m;\n  logic clk, a;\n{}c u(.*);\nendmodule\n",
                  kBlock),
      std::format("module m;\n  logic clk, a;\n{}"
                  "if (1) begin : h\nc u(.*);\nend\nendmodule\n",
                  kBlock),
  };
}

TEST(CheckerImplicitConnection, AnAssertionItemOutOfScopeIsNoActual) {
  for (const DeclaredActual& each : kDeclaredActuals) {
    for (const std::string& module :
         ModulesDeclaringOutOfScope(each.declaration)) {
      const std::string kSrc = each.checker + module;
      SCOPED_TRACE(kSrc);
      ElabFixture f;
      ElaborateSrc(kSrc, f, "m");
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                                "finds no declaration of 'n'",
                                LineHolding(kSrc, "c u("), "23.3.2.4"));
    }
  }
}

TEST(CheckerImplicitConnection, AClockingBlocksOwnPropertyIsNoActual) {
  const std::string kSrc =
      "checker c(logic clk, property n);\n"
      "  a1: assert property (@(posedge clk) n);\nendchecker\n"
      "module m;\n  logic clk, a;\n  clocking cb @(posedge clk);\n"
      "    property n;\n      a;\n    endproperty\n  endclocking\n"
      "  c u(.*);\nendmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "finds no declaration of 'n'",
                            LineHolding(kSrc, "c u("), "23.3.2.4"));
}

TEST(CheckerImplicitConnection, ASequenceIsNoActualOfAnOutputOrOfAModule) {
  const std::string kSequence = "  sequence n;\n    a;\n  endsequence\n";
  const std::string kModule = "module m;\n  logic clk, a;\n" + kSequence;
  const std::string kChecker =
      "checker c(logic clk, output bit n);\n"
      "  always_ff @(posedge clk) n <= 1;\nendchecker\n";
  const std::string kChild = "module c(input logic clk, n);\nendmodule\n";
  for (const std::string& child : {kChecker, kChild}) {
    const std::string kSrc = child + kModule + "  c u(.*);\nendmodule\n";
    SCOPED_TRACE(kSrc);
    ElabFixture f;
    ElaborateSrc(kSrc, f, "m");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "since the instantiating scope declares 'n' as "
                              "something that is no signal",
                              LineHolding(kSrc, "c u("), "23.3.2.4"));
  }
}

struct InputKind {
  const char* formals;
  const char* property;
};

const InputKind kInputKinds[] = {
    {"x, y", "@(posedge clk) x && y"},
    {"logic x, logic y", "@(posedge clk) x && y"},
    {"logic x, event y", "@y x"},
    {"logic x, sequence y", "@(posedge clk) x ##0 y"},
    {"logic x, property y", "@(posedge clk) x |-> y"},
};

std::string OmissionChecker(const InputKind& kind,
                            const std::string& default_of_y) {
  return std::string("checker c(") + kind.formals + default_of_y +
         ");\n  a1: assert property (" + kind.property + ");\nendchecker\n";
}

std::string InModule(const std::string& checker, const std::string& items) {
  return "module m;\n  logic clk, a, b;\n" + checker + items + "endmodule\n";
}

void ExpectOmissionReported(const std::string& src, const std::string& formal) {
  SCOPED_TRACE(src);
  ElabFixture f;
  ElaborateSrc(src, f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the checker instance gives no actual to the "
                            "formal '" +
                                formal + "', which has no default",
                            LineHolding(src, "c u("), "17.3"));
}

void ExpectNoErrors(const std::string& src) {
  SCOPED_TRACE(src);
  ElabFixture f;
  ElaborateSrc(src, f, "m");
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(CheckerOmittedActual, DISABLED_AnInputWithNoDefaultLeftOutIsReported) {
  for (const InputKind& kind : kInputKinds) {
    const std::string kChecker = OmissionChecker(kind, "");
    for (const char* instance : {"c u(a);\n", "c u(a, );\n", "c u();\n",
                                 "c u(.x(a));\n", "c u(.x(a), .y());\n"}) {
      ExpectOmissionReported(InModule(kChecker, instance), "y");
    }
    ExpectOmissionReported(InModule(kChecker, "c u(, b);\n"), "x");
  }
}

TEST(CheckerOmittedActual, AnInputGivenAnActualOrADefaultIsAccepted) {
  for (const InputKind& kind : kInputKinds) {
    for (const char* instance : {"c u(a, b);\n", "c u(.x(a), .y(b));\n"}) {
      ExpectNoErrors(InModule(OmissionChecker(kind, ""), instance));
    }
    for (const char* instance : {"c u(a);\n", "c u(.x(a));\n"}) {
      ExpectNoErrors(InModule(OmissionChecker(kind, " = b"), instance));
    }
  }
}

std::vector<std::string> OmissionPlaces(const std::string& instance) {
  const std::string kChecker = OmissionChecker(kInputKinds[1], "");
  const std::string kSelfClocked =
      "checker c(logic x, logic y);\n  a1: assert property (@(posedge x) y);\n"
      "endchecker\n";
  const std::string kElement = "\n  logic clk, a, b;\n" + kChecker + instance;
  return {
      "interface i;" + kElement +
          "endinterface\nmodule m;\n  i u1();\nendmodule\n",
      "program p;" + kElement + "endprogram\nmodule m;\n  p u1();\nendmodule\n",
      InModule("checker outer;\n" + kChecker + instance + "endchecker\n",
               "outer o();\n"),
      kSelfClocked + InModule("", "if (1) begin : g\n" + instance + "end\n"),
      InModule(kChecker, "always @(posedge clk) begin\n" + instance + "end\n"),
      "package pk;\n" + kSelfClocked + "endpackage\n" +
          InModule("import pk::*;\n", instance),
      kSelfClocked + InModule("", instance),
  };
}

TEST(CheckerOmittedActual, DISABLED_AnInputLeftOutIsReportedInEachPlace) {
  for (const std::string& src : OmissionPlaces("c u(a);\n")) {
    ExpectOmissionReported(src, "y");
  }
}

TEST(CheckerOmittedActual, AnInputGivenAnActualIsAcceptedInEachPlace) {
  for (const std::string& src : OmissionPlaces("c u(a, b);\n")) {
    ExpectNoErrors(src);
  }
}

std::string CheckerOfX(std::string_view formals) {
  return std::format(
      "checker c({}, logic clk);\n"
      "  a1: assert property (@(posedge clk) x);\n"
      "endchecker\n",
      formals);
}

std::string ConnectingX(std::string_view formals, std::string_view declaration,
                        std::string_view instance) {
  return std::format(
      "{}"
      "module m;\n"
      "  logic clk, w;\n"
      "  {}\n"
      "  {}\n"
      "endmodule\n",
      CheckerOfX(formals), declaration, instance);
}

struct FormalOfX {
  const char* formals;
  const char* named;
};

TEST(CheckerImplicitConnection, AFormalWithNoDataTypeTakesAnyVariable) {
  for (const FormalOfX& formal :
       {FormalOfX{.formals = "x", .named = "c u(.x, .clk);"},
        FormalOfX{.formals = "w, x", .named = "c u(.w, .x, .clk);"},
        FormalOfX{.formals = "untyped x", .named = "c u(.x, .clk);"},
        FormalOfX{.formals = "sequence x", .named = "c u(.x, .clk);"},
        FormalOfX{.formals = "property x", .named = "c u(.x, .clk);"}}) {
    for (const char* declaration :
         {"bit x;", "bit [3:0] x;", "logic signed [3:0] x;", "logic [7:0] x;",
          "int x;", "real x;", "parameter int x = 3;"}) {
      ExpectNoErrors(ConnectingX(formal.formals, declaration, formal.named));
      ExpectNoErrors(ConnectingX(formal.formals, declaration, "c u(.*);"));
    }
  }
}

TEST(CheckerImplicitConnection, AFormalWithNoDataTypeTakesAnyVariableAnywhere) {
  for (const char* instance : {"c u(.x, .clk);", "c u(.*);"}) {
    const std::string kItems =
        std::format("  logic clk;\n  bit [3:0] x;\n  {}\n", instance);
    for (const std::string& place :
         {std::format("interface i;\n{}endinterface\n"
                      "module m;\n  i u1();\nendmodule\n",
                      kItems),
          std::format("program p;\n{}endprogram\n"
                      "module m;\n  p u1();\nendmodule\n",
                      kItems),
          std::format("checker outer;\n{}endchecker\n"
                      "module m;\n  outer o();\nendmodule\n",
                      kItems),
          std::format("module m;\n  if (1) begin : g\n{}  end\nendmodule\n",
                      kItems),
          std::format("module m;\n  logic clk;\n  bit [3:0] x;\n"
                      "  if (1) begin : g\n    {}\n  end\nendmodule\n",
                      instance),
          std::format("module m;\n  logic clk;\n  bit [3:0] x;\n"
                      "  always @(posedge clk) begin\n    {}\n  end\n"
                      "endmodule\n",
                      instance)}) {
      ExpectNoErrors(CheckerOfX("x") + place);
    }
  }
}

TEST(CheckerImplicitConnection, AFormalWithADataTypeNeedsAnEquivalentOne) {
  struct Mismatch {
    const char* declaration;
    const char* difference;
  };
  for (const char* formals : {"logic [3:0] x", "w, logic [3:0] x"}) {
    ExpectNoErrors(ConnectingX(formals, "logic [3:0] x;", "c u(.*);"));
    for (const Mismatch& each :
         {Mismatch{.declaration = "bit [7:0] x;",
                   .difference = "(port width 4, signal width 8)"},
          Mismatch{.declaration = "bit [3:0] x;",
                   .difference = "(the port and the signal differ in signing "
                                 "or in their number of states)"}}) {
      ElabFixture wildcard;
      ElaborateSrc(ConnectingX(formals, each.declaration, "c u(.*);"), wildcard,
                   "m");
      EXPECT_TRUE(ReportedError(
          wildcard.diag.Diagnostics(),
          std::format("implicit .* port connection '.x' requires equivalent "
                      "data types {}",
                      each.difference),
          7, "23.3.2.4"));
      ElabFixture named;
      ElaborateSrc(ConnectingX(formals, each.declaration, "c u(.x, .*);"),
                   named, "m");
      EXPECT_TRUE(ReportedError(
          named.diag.Diagnostics(),
          std::format("implicit named port connection '.x' requires "
                      "equivalent data types {}",
                      each.difference),
          7, "23.3.2.3"));
    }
  }
}

TEST(CheckerNettypeConnection, AFormalWithNoDataTypeTakesANetOfAnyNettype) {
  const std::string kNettype = "nettype logic [7:0] nt;\n";
  for (const char* instance : {"c u(x, clk);", "c u(.x(x), .clk(clk));",
                               "c u(.x, .clk);", "c u(.*);"}) {
    for (const char* formal :
         {"x", "untyped x", "sequence x", "property x", "logic [7:0] x"}) {
      ExpectNoErrors(kNettype + ConnectingX(formal, "nt x;", instance));
    }
  }
  ElabFixture f;
  ElaborateSrc(kNettype + ConnectingX("logic [3:0] x", "nt x;", "c u(x, clk);"),
               f, "m");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'x' joins user-defined nettype 'nt' to a "
                            "connection whose data type does not match it",
                            8, "23.3.3"));
}

TEST(CheckerImplicitConnection, ATypeOfTheBlockHidesTheModulesVariable) {
  ExpectNoSignalAt(
      R"(checker c(logic clk, logic n); a1: assert property (@(posedge clk) n); endchecker
module t; logic clk = 0, n = 1; always @(posedge clk) begin typedef int n; c u(.*); end endmodule
)",
      {{2, "n"}});
}

TEST(CheckerImplicitConnection, ATypeOfTheBlockHidesAnImportedVariable) {
  ExpectNoSignalAt(R"(package p; integer n = 3; endpackage
checker c(logic clk, integer n = 7); a1: assert property (@(posedge clk) n == 3) $display("imported"); else $display("default"); endchecker
module t; import p::*; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  wire w = n == 1;
  always @(posedge clk) begin typedef logic n; c u(.*); end
endmodule
)",
                   {{5, "n"}});
}

void ExpectRefusedAt(const std::string& source, uint32_t line,
                     const std::string& message, const char* subclause) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, line, subclause));
}

TEST(CheckerImplicitConnection, AProceduralInstanceNeedsAnEquivalentTypeToo) {
  ExpectRefusedAt(
      R"(checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; byte n = 3; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) c u(.*); endmodule
)",
      3,
      "implicit .* port connection '.n' requires equivalent data types (port "
      "width 32, signal width 8)",
      "23.3.2.4");
}

TEST(CheckerImplicitConnection, DISABLED_ALocalOfAnotherTypeIsReported) {
  ExpectRefusedAt(
      R"(checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin automatic byte n = 3; c u(.clk, .n); end endmodule
)",
      3,
      "implicit named port connection '.n' requires equivalent data types "
      "(port width 32, signal width 8)",
      "23.3.2.3");
  ExpectRefusedAt(
      R"(checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3) $display("pass"); else $display("fail"); endchecker
module t; logic clk = 0; initial begin #5 clk = 1; #1 $finish(0); end
  always @(posedge clk) begin automatic byte n = 3; c u(.*); end endmodule
)",
      3,
      "implicit .* port connection '.n' requires equivalent data types (port "
      "width 32, signal width 8)",
      "23.3.2.4");
}

TEST(CheckerImplicitConnection, ATwoStateFormalGivenFourStatesIsReported) {
  ExpectRefusedAt(
      R"(checker c(logic clk, bit [7:0] n); a1: assert property (@(posedge clk) n == 3); endchecker
module t; logic clk = 0; logic [7:0] n = 3; c u(.clk, .n); endmodule
)",
      2,
      "implicit named port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      "23.3.2.3");
  ExpectRefusedAt(
      R"(checker c(logic clk, int n); a1: assert property (@(posedge clk) n == 3); endchecker
module t; logic clk = 0; integer n = 3; c u(.*); endmodule
)",
      2,
      "implicit .* port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      "23.3.2.4");
}

TEST(CheckerImplicitConnection, DISABLED_ATypeOfTheBlockIsNoActual) {
  ExpectRefusedAt(
      R"(checker c(logic clk, logic n); a1: assert property (@(posedge clk) n); endchecker
module t; logic clk = 0, n = 1; always @(posedge clk) begin typedef int n; c u(.clk, .n); end endmodule
)",
      2,
      "implicit named port connection '.n' requires signal 'n' to be declared "
      "in the instantiating scope",
      "23.3.2.3");
  ExpectRefusedAt(
      R"(checker c(logic clk, logic n); a1: assert property (@(posedge clk) n); endchecker
module t; logic clk = 0, n = 1; always @(posedge clk) begin typedef int n; c u(.clk(clk), .n(n)); end endmodule
)",
      2, "'n'", "23.3.2.2");
}

TEST(CheckerImplicitConnection,
     FourStateVariablesOnTwoStateFormalsAreReported) {
  ElabFixture f;
  ElaborateSrc(R"(checker c(logic clk, int n);
  a1: assert property (@(posedge clk) n == 3);
endchecker
checker d(logic clk, bit [7:0] k);
  a1: assert property (@(posedge clk) k == 3);
endchecker
module t;
  logic clk = 0;
  integer n = 3;
  logic [7:0] k = 3;
  c u(.*);
  c v(.clk, .n);
  d w(.*);
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      11, "23.3.2.4"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit named port connection '.n' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      12, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "implicit .* port connection '.k' requires equivalent data types (the "
      "port and the signal differ in signing or in their number of states)",
      13, "23.3.2.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

}  // namespace
