#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <vector>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_diagnostic_view.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

using Messages = std::vector<std::string>;

Messages ElabMessagesOf(const std::string& source, ElabFixture& ef) {
  ElaborateSrc(source, ef, "t");
  Messages messages;
  for (const size_t kIndex :
       ef.diag.Diagnostics().Matching([](const Diagnostic& diag) {
         return diag.subclause == "20.10.1";
       })) {
    messages.push_back(ef.diag.Diagnostics()[kIndex].message);
  }
  std::ranges::sort(messages);
  return messages;
}

Messages ElabMessagesOf(const std::string& source) {
  SCOPED_TRACE(source);
  ElabFixture ef;
  return ElabMessagesOf(source, ef);
}

Messages InfosIn(const std::vector<std::string>& scopes) {
  Messages messages;
  messages.reserve(scopes.size());
  for (const std::string& scope : scopes)
    messages.push_back("elaboration INFO in scope '" + scope + "': x");
  return messages;
}

struct NamedScopes {
  std::string source;
  std::vector<std::string> scopes;
};

TEST(ElabSeverityTask, AMessageInNestedGenerateBlocksNamesEachBlock) {
  EXPECT_EQ(ElabMessagesOf("module t;\n"
                           "  if (1) begin : a_\n"
                           "    for (genvar i = 2; i < 3; i++) begin : b\n"
                           "      if (1) begin $info(\"x\"); end\n"
                           "    end\n"
                           "  end\n"
                           "endmodule\n"),
            InfosIn({"t.a_.b[2].genblk1"}));
}

TEST(ElabSeverityTask, AMessageNamesTheInstancePathNotTheDefinition) {
  ElabFixture ef;
  ElaborateSrc(
      "interface I;\n"
      "  $info(\"i\");\n"
      "endinterface\n"
      "checker c;\n"
      "  $info(\"c\");\n"
      "endchecker\n"
      "module sub;\n"
      "  $info(\"s\");\n"
      "  if (1) begin : gb\n"
      "    $info(\"g\");\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  I i();\n"
      "  c c1();\n"
      "  sub u();\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.i': i", 2,
                              "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.c1': c", 5,
                              "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.u': s", 8,
                              "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.u.gb': g", 10,
                              "20.10.1"));
}

TEST(ElabSeverityTask, AMessageInAGenerateLoopIterationNamesItWithBrackets) {
  ElabFixture ef;
  ElaborateSrc(
      "module t;\n"
      "  for (genvar i = 0; i < 2; i++) begin\n"
      "    $info(\"hi %0d\", i);\n"
      "  end\n"
      "  for (genvar j = 0; j < 1; j++) begin : L\n"
      "    $info(\"named\");\n"
      "  end\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.genblk1[0]': hi 0",
                              3, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.genblk1[1]': hi 1",
                              3, "20.10.1"));
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration INFO in scope 't.L[0]': named", 6,
                              "20.10.1"));
}

TEST(ElabSeverityTask,
     AConstantFunctionReachingATaskNamesTheScopeItIsFoldedIn) {
  ElabFixture ef;
  ElaborateSrc(
      "module sub;\n"
      "  function automatic int cf(int x);\n"
      "    if (x > 3) $warning(\"big %0d\", x);\n"
      "    return x;\n"
      "  endfunction\n"
      "  localparam int P = cf(5);\n"
      "endmodule\n"
      "module t;\n"
      "  sub u();\n"
      "endmodule\n",
      ef, "t");
  EXPECT_TRUE(ReportedWarning(ef.diag.Diagnostics(),
                              "elaboration WARNING in scope 't.u.cf': big 5", 3,
                              "20.10.1"));
}

TEST(ElabSeverityTask, EachInstanceOfADefinitionHasItsOwnMessage) {
  const std::string kSub = "module sub; $info(\"x\"); endmodule\n";
  for (const NamedScopes& each : {
           NamedScopes{.source = "sub a[1:0]();",
                       .scopes = {"t.a[0]", "t.a[1]"}},
           NamedScopes{
               .source = "sub a[0:1][2:1]();",
               .scopes = {"t.a[0][1]", "t.a[0][2]", "t.a[1][1]", "t.a[1][2]"}},
           NamedScopes{.source = "sub u(), v();", .scopes = {"t.u", "t.v"}},
           NamedScopes{.source = "for (genvar i = 1; i < 3; i++) begin : L\n"
                                 "  sub u();\n"
                                 "end",
                       .scopes = {"t.L[1].u", "t.L[2].u"}},
           NamedScopes{.source = "if (1) sub v();", .scopes = {"t.genblk1.v"}},
           NamedScopes{.source = "module mid; sub u(); endmodule\n"
                                 "mid m(), n();",
                       .scopes = {"t.m.u", "t.n.u"}},
           NamedScopes{.source = "module own; $info(\"x\"); endmodule",
                       .scopes = {"t.own"}},
       }) {
    EXPECT_EQ(
        ElabMessagesOf(kSub + "module t;\n" + each.source + "\nendmodule\n"),
        InfosIn(each.scopes))
        << each.source;
  }
}

TEST(ElabSeverityTask, EveryKindOfInstanceIsNamedByItsPath) {
  for (const NamedScopes& each : {
           NamedScopes{.source = "interface I; $info(\"x\"); endinterface\n"
                                 "module t; I i[2](); endmodule\n",
                       .scopes = {"t.i[0]", "t.i[1]"}},
           NamedScopes{.source = "program G; $info(\"x\"); endprogram\n"
                                 "module t; G g(); endmodule\n",
                       .scopes = {"t.g"}},
           NamedScopes{.source = "checker in; $info(\"x\"); endchecker\n"
                                 "checker out; in c2(); endchecker\n"
                                 "module t; out c1(); endmodule\n",
                       .scopes = {"t.c1.c2"}},
           NamedScopes{.source = "module chk; $info(\"x\"); endmodule\n"
                                 "module sub; endmodule\n"
                                 "module t; sub u(), v(); endmodule\n"
                                 "bind sub chk c1();\n",
                       .scopes = {"t.u.c1", "t.v.c1"}},
           NamedScopes{.source = "module chk; $info(\"x\"); endmodule\n"
                                 "module sub; endmodule\n"
                                 "module t; sub u(), v(); endmodule\n"
                                 "bind t.v chk c1();\n",
                       .scopes = {"t.v.c1"}},
       }) {
    EXPECT_EQ(ElabMessagesOf(each.source), InfosIn(each.scopes)) << each.source;
  }
}

TEST(ElabSeverityTask, ADefparamGivesItsInstanceAMessageOfItsOwn) {
  EXPECT_EQ(ElabMessagesOf("module sub #(parameter int W = 1);\n"
                           "  function automatic int twice(int n);\n"
                           "    $info(\"n\");\n"
                           "    return 2 * n;\n"
                           "  endfunction\n"
                           "  $info(\"W=%0d %0d\", W, twice(4));\n"
                           "  if (W == 7) begin : g\n"
                           "    $info(\"seven\");\n"
                           "  end\n"
                           "endmodule\n"
                           "module t;\n"
                           "  sub u();\n"
                           "  sub a[1:0]();\n"
                           "  defparam a[1].W = 7;\n"
                           "endmodule\n"),
            (Messages{"elaboration INFO in scope 't.a[0]': W=1 8",
                      "elaboration INFO in scope 't.a[0].twice': n",
                      "elaboration INFO in scope 't.a[1]': W=7 8",
                      "elaboration INFO in scope 't.a[1].g': seven",
                      "elaboration INFO in scope 't.a[1].twice': n",
                      "elaboration INFO in scope 't.u': W=1 8",
                      "elaboration INFO in scope 't.u.twice': n"}));
}

TEST(ElabSeverityTask, AMessageOfAConstantFunctionNamesTheFunction) {
  const std::string kFunctions =
      "function automatic int cf(int n);\n"
      "  $info(\"x\");\n"
      "  return n;\n"
      "endfunction\n"
      "function automatic int twice(int n);\n"
      "  n = cf(n);\n"
      "  $info(\"x\");\n"
      "  return 2 * n;\n"
      "endfunction\n";
  for (const NamedScopes& each : {
           NamedScopes{.source = "localparam int P = cf(1);",
                       .scopes = {"t.cf"}},
           NamedScopes{.source = "localparam int P = cf(1), Q = cf(2);",
                       .scopes = {"t.cf"}},
           NamedScopes{.source = "localparam int P = twice(1);",
                       .scopes = {"t.cf", "t.twice"}},
           NamedScopes{.source = "logic [cf(3):0] v;", .scopes = {"t.cf"}},
           NamedScopes{.source = "if (cf(1)) begin : g logic v; end",
                       .scopes = {"t.cf"}},
           NamedScopes{.source = "if (1) begin : g\n"
                                 "  localparam int P = cf(1);\n"
                                 "end",
                       .scopes = {"t.cf"}},
       }) {
    EXPECT_EQ(ElabMessagesOf("module t;\n" + kFunctions + each.source +
                             "\nendmodule\n"),
              InfosIn(each.scopes))
        << each.source;
  }
}

TEST(ElabSeverityTask, AMessageOfAConstantFunctionNamesItsBlocksAndLabels) {
  for (const NamedScopes& each : {
           NamedScopes{.source = "begin : b $info(\"x\"); end",
                       .scopes = {"t.f.b"}},
           NamedScopes{.source = "begin $info(\"x\"); end", .scopes = {"t.f"}},
           NamedScopes{.source = "begin : b begin : c $info(\"x\"); end end",
                       .scopes = {"t.f.b.c"}},
           NamedScopes{.source = "begin : b end $info(\"x\");",
                       .scopes = {"t.f"}},
           NamedScopes{.source = "l: $info(\"x\");", .scopes = {"t.f.l"}},
           NamedScopes{.source = "l: if (n == 1) $info(\"x\");",
                       .scopes = {"t.f.l"}},
           NamedScopes{.source = "l: for (int i = 0; i < 2; i++) $info(\"x\");",
                       .scopes = {"t.f.l"}},
           NamedScopes{.source = "for (int i = 0; i < 2; i++) begin : b\n"
                                 "  if (i == 1) break;\n"
                                 "  $info(\"x\");\n"
                                 "end\n"
                                 "begin : c $info(\"x\"); end",
                       .scopes = {"t.f.b", "t.f.c"}},
       }) {
    EXPECT_EQ(ElabMessagesOf("module t;\n"
                             "function automatic int f(int n);\n" +
                             each.source +
                             "\nreturn n;\n"
                             "endfunction\n"
                             "localparam int P = f(1);\n"
                             "endmodule\n"),
              InfosIn(each.scopes))
        << each.source;
  }
}

TEST(ElabSeverityTask, EachInstanceFoldsItsConstantFunctionItself) {
  EXPECT_EQ(ElabMessagesOf("module sub #(parameter int W = 1);\n"
                           "  function automatic int f(int n);\n"
                           "    $info(\"n=%0d\", n);\n"
                           "    return n;\n"
                           "  endfunction\n"
                           "  localparam int P = f(W);\n"
                           "endmodule\n"
                           "module t;\n"
                           "  sub u();\n"
                           "  sub #(2) v();\n"
                           "  sub w[1:0]();\n"
                           "endmodule\n"),
            (Messages{"elaboration INFO in scope 't.u.f': n=1",
                      "elaboration INFO in scope 't.v.f': n=2",
                      "elaboration INFO in scope 't.w[0].f': n=1",
                      "elaboration INFO in scope 't.w[1].f': n=1"}));
}

TEST(ElabSeverityTask, EachCallOfAConstantFunctionShowsTheValuesOfItsOwn) {
  EXPECT_EQ(ElabMessagesOf("module t;\n"
                           "  function automatic int f(int n);\n"
                           "    $info(\"n=%0d\", n);\n"
                           "    return n;\n"
                           "  endfunction\n"
                           "  localparam int P = f(1), Q = f(2);\n"
                           "endmodule\n"),
            (Messages{"elaboration INFO in scope 't.f': n=1",
                      "elaboration INFO in scope 't.f': n=2"}));
}

TEST(ElabSeverityTask, EachArgumentThatIsNoConstantIsReported) {
  struct Case {
    const char* arguments;
    uint32_t errors;
  };
  for (const Case& each : {Case{.arguments = "v, 3", .errors = 1},
                           Case{.arguments = "3, v", .errors = 1},
                           Case{.arguments = "v, v", .errors = 2},
                           Case{.arguments = "3, 3", .errors = 0}}) {
    ElabFixture ef;
    ElaborateSrc(std::format("module t;\n"
                             "  int v;\n"
                             "  $info(\"%0d %0d\", {});\n"
                             "endmodule\n",
                             each.arguments),
                 ef, "t");
    EXPECT_EQ(ef.diag.ErrorCount(), each.errors) << each.arguments;
    EXPECT_EQ(ReportedError(ef.diag.Diagnostics(),
                            "argument to $info must be a constant expression",
                            3, "20.10.1"),
              each.errors != 0)
        << each.arguments;
  }
}

TEST(ElabSeverityTask, AMessageIsPrintedBesideAnInstanceOfNoKnownModule) {
  ElabFixture ef;
  EXPECT_EQ(ElabMessagesOf("module sub; $info(\"x\"); endmodule\n"
                           "module t;\n"
                           "  nosuch u();\n"
                           "  sub v();\n"
                           "  $info(\"x\");\n"
                           "endmodule\n",
                           ef),
            InfosIn({"t", "t.v"}));
  EXPECT_TRUE(ReportedError(ef.diag.Diagnostics(), "unknown module 'nosuch'", 3,
                            "23.3.2"));
  EXPECT_EQ(ef.diag.ErrorCount(), 1U);
}

TEST(ElabSeverityTask, AFunctionOfAPackageOrTheUnitHasOneScopeInEveryModule) {
  EXPECT_EQ(ElabMessagesOf("package pk;\n"
                           "  function automatic int pf(int n);\n"
                           "    begin : b $info(\"x\"); end\n"
                           "    return n;\n"
                           "  endfunction\n"
                           "endpackage\n"
                           "function automatic int uf(int n);\n"
                           "  $info(\"x\");\n"
                           "  return n;\n"
                           "endfunction\n"
                           "module sub;\n"
                           "  import pk::*;\n"
                           "  localparam int P = pf(1), Q = uf(1);\n"
                           "endmodule\n"
                           "module t;\n"
                           "  localparam int P = pk::pf(1), Q = $unit::uf(1);\n"
                           "  sub u();\n"
                           "endmodule\n"),
            InfosIn({"$unit::uf", "pk::pf.b"}));
}

TEST(ElabSeverityTask, AFunctionAClassOfTheUnitCallsNamesItsOwnScope) {
  EXPECT_EQ(ElabMessagesOf("function automatic int uf(int n);\n"
                           "  $info(\"x\");\n"
                           "  return n;\n"
                           "endfunction\n"
                           "class C;\n"
                           "  localparam int K = uf(1);\n"
                           "endclass\n"
                           "module t;\n"
                           "  localparam int P = C::K;\n"
                           "endmodule\n"),
            InfosIn({"$unit::uf"}));
}

TEST(ElabSeverityTask, AnErrorOrFatalOfAConstantFunctionBlocksSimulation) {
  struct Case {
    const char* task;
    bool blocks;
  };
  for (const Case& each : {Case{.task = "$fatal(1);", .blocks = true},
                           Case{.task = "$error;", .blocks = true},
                           Case{.task = "$warning;", .blocks = false},
                           Case{.task = "$info;", .blocks = false}}) {
    ElabFixture ef;
    const auto* design =
        ElaborateSrc(std::string("module t;\n"
                                 "  function automatic int f(int n);\n    ") +
                         each.task +
                         "\n    return n;\n"
                         "  endfunction\n"
                         "  localparam int P = f(1);\n"
                         "endmodule\n",
                     ef, "t");
    ASSERT_NE(design, nullptr);
    EXPECT_EQ(design->simulation_blocked, each.blocks) << each.task;
    EXPECT_EQ(ef.diag.ErrorCount(), each.blocks ? 1U : 0U) << each.task;
  }
}

}  // namespace
