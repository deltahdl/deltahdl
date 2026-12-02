#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct FunctionScope {
  const char* opening;
  const char* closing;
};

struct BodyLine {
  const char* statement;
  const char* report;
};

std::string FunctionWithin(const FunctionScope& scope,
                           const std::vector<std::string>& body) {
  std::string src = scope.opening;
  src += "  function void f();\n";
  for (const auto& statement : body) src += "    " + statement + "\n";
  return src + "  endfunction\n" + scope.closing;
}

int FirstBodyLineOf(const FunctionScope& scope) {
  std::string opening = scope.opening;
  return static_cast<int>(std::count(opening.begin(), opening.end(), '\n')) + 2;
}

template <std::size_t S, std::size_t L>
void ExpectEachLineReported(const FunctionScope (&scopes)[S],
                            const BodyLine (&lines)[L]) {
  std::vector<std::string> body;
  for (const auto& line : lines) body.emplace_back(line.statement);
  for (const auto& scope : scopes) {
    std::string src = FunctionWithin(scope, body);
    ElabFixture f;
    ElaborateSrc(src, f);
    for (std::size_t k = 0; k < L; ++k) {
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), lines[k].report,
                                FirstBodyLineOf(scope) + static_cast<int>(k),
                                "13.4"))
          << lines[k].statement << "\n"
          << src;
    }
  }
}

template <std::size_t S>
void ExpectBodyAccepted(const FunctionScope (&scopes)[S],
                        const std::vector<std::string>& body) {
  for (const auto& scope : scopes) {
    std::string src = FunctionWithin(scope, body);
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_FALSE(f.diag.HasErrors()) << src;
  }
}

void ExpectCallAccepted(const std::string& src) {
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_FALSE(f.diag.HasErrors()) << src;
}

constexpr const char* kTimeControlInFunction =
    "time-controlling statement is not allowed inside a function";
constexpr const char* kBlockingForkInFunction =
    "only fork/join_none is permitted inside a function";
constexpr const char* kTaskEnableInFunction = "function cannot enable a task";

constexpr FunctionScope kElementAndClassTimeScopes[] = {
    {"module m;\n  event e, e2;\n  bit b, c;\n", "endmodule\n"},
    {"interface i;\n  event e, e2;\n  bit b, c;\n",
     "endinterface\nmodule m;\n  i u();\nendmodule\n"},
    {"program p;\n  event e, e2;\n  bit b, c;\n", "endprogram\n"},
    {"module m;\n  event e, e2;\n  bit b, c;\n  if (1) begin : g\n",
     "  end\nendmodule\n"},
    {"module m;\n  event e, e2;\n  bit b, c;\n"
     "  for (genvar k = 0; k < 2; k++) begin : g\n",
     "  end\nendmodule\n"},
    {"class C;\n  event e, e2;\n  bit b, c;\n",
     "endclass\nmodule m;\nendmodule\n"},
    {"module m;\n  class C;\n  event e, e2;\n  bit b, c;\n",
     "  endclass\nendmodule\n"},
    {"checker ck(logic clk);\n  event e, e2;\n  bit b, c;\n",
     "endchecker\nmodule m;\n  logic clk;\n  ck u(clk);\nendmodule\n"}};

constexpr FunctionScope kPackageAndUnitTimeScopes[] = {
    {"package q;\n  event e, e2;\n  bit b, c;\n",
     "endpackage\nmodule m;\nendmodule\n"},
    {"event e, e2;\nbit b, c;\n", "module m;\nendmodule\n"},
    {"package q;\n  class C;\n  event e, e2;\n  bit b, c;\n",
     "  endclass\nendpackage\nmodule m;\nendmodule\n"}};

constexpr FunctionScope kNestedClassTimeScopes[] = {
    {"class O;\n  class C;\n  event e, e2;\n  bit b, c;\n",
     "  endclass\nendclass\nmodule m;\nendmodule\n"},
    {"module m;\n  class O;\n  class C;\n  event e, e2;\n  bit b, c;\n",
     "  endclass\n  endclass\nendmodule\n"},
    {"package q;\n  class O;\n  class C;\n  event e, e2;\n  bit b, c;\n",
     "  endclass\n  endclass\nendpackage\nmodule m;\nendmodule\n"}};

constexpr FunctionScope kClockedScopes[] = {
    {"module m;\n  bit c;\n  default clocking cb @(posedge c); endclocking\n",
     "endmodule\n"},
    {"interface i;\n  bit c;\n"
     "  default clocking cb @(posedge c); endclocking\n",
     "endinterface\nmodule m;\n  i u();\nendmodule\n"},
    {"program p;\n  bit c;\n  default clocking cb @(posedge c); endclocking\n",
     "endprogram\n"},
    {"module m;\n  bit c;\n  default clocking cb @(posedge c); endclocking\n"
     "  if (1) begin : g\n",
     "  end\nendmodule\n"}};

constexpr BodyLine kTimeControls[] = {
    {"#1;", kTimeControlInFunction},
    {"@(e);", kTimeControlInFunction},
    {"wait (b);", kTimeControlInFunction},
    {"wait fork;", kTimeControlInFunction},
    {"wait_order (e, e2);", kTimeControlInFunction},
    {"expect (@(posedge c) b);", kTimeControlInFunction},
    {"b = #1 b;", kTimeControlInFunction},
    {"b = @(e) b;", kTimeControlInFunction},
    {"b <= #1 b;", kTimeControlInFunction},
    {"fork join", kBlockingForkInFunction},
    {"fork join_any", kBlockingForkInFunction}};

constexpr BodyLine kCycleDelays[] = {{"##1;", kTimeControlInFunction}};

TEST(FunctionTimeControlElaboration,
     EveryTimeControlInAFunctionIsReportedInEveryPlace) {
  ExpectEachLineReported(kElementAndClassTimeScopes, kTimeControls);
}

TEST(FunctionTimeControlElaboration,
     EveryTimeControlInAPackageUnitOrPackageClassFunctionIsReported) {
  ExpectEachLineReported(kPackageAndUnitTimeScopes, kTimeControls);
}

TEST(FunctionTimeControlElaboration,
     EveryTimeControlInANestedClassFunctionIsReported) {
  ExpectEachLineReported(kNestedClassTimeScopes, kTimeControls);
}

TEST(FunctionTimeControlElaboration,
     ACycleDelayInAFunctionIsReportedInEveryClockedPlace) {
  ExpectEachLineReported(kClockedScopes, kCycleDelays);
}

TEST(FunctionTimeControlElaboration,
     StatementsThatDoNotBlockAreAcceptedInAFunctionInEveryPlace) {
  std::vector<std::string> body = {"b <= 1;", "-> e;",
                                   "fork #1 b = 0; join_none"};
  ExpectBodyAccepted(kElementAndClassTimeScopes, body);
  ExpectBodyAccepted(kPackageAndUnitTimeScopes, body);
  ExpectBodyAccepted(kNestedClassTimeScopes, body);
}

constexpr FunctionScope kElementTaskScopes[] = {
    {"module m;\n  task t; endtask\n", "endmodule\n"},
    {"interface i;\n  task t; endtask\n",
     "endinterface\nmodule m;\n  i u();\nendmodule\n"},
    {"program p;\n  task t; endtask\n", "endprogram\n"}};

constexpr FunctionScope kNestedPackageUnitAndClassTaskScopes[] = {
    {"module m;\n  task t; endtask\n  if (1) begin : g\n",
     "  end\nendmodule\n"},
    {"module m;\n  for (genvar k = 0; k < 2; k++) begin : g\n"
     "  task t; endtask\n",
     "  end\nendmodule\n"},
    {"package pk;\n  task t; endtask\n", "endpackage\nmodule m;\nendmodule\n"},
    {"task t; endtask\n", "module m;\nendmodule\n"},
    {"class C;\n  task t; endtask\n", "endclass\nmodule m;\nendmodule\n"},
    {"module m;\n  class C;\n  task t; endtask\n", "  endclass\nendmodule\n"},
    {"package q;\n  class C;\n  task t; endtask\n",
     "  endclass\nendpackage\nmodule m;\nendmodule\n"},
    {"class O;\n  class C;\n  task t; endtask\n",
     "  endclass\nendclass\nmodule m;\nendmodule\n"},
    {"class O;\n  static task t; endtask\n  class C;\n",
     "  endclass\nendclass\nmodule m;\nendmodule\n"},
    {"module m;\n  class O;\n  class C;\n  task t; endtask\n",
     "  endclass\n  endclass\nendmodule\n"},
    {"package q;\n  class O;\n  class C;\n  task t; endtask\n",
     "  endclass\n  endclass\nendpackage\nmodule m;\nendmodule\n"}};

constexpr FunctionScope kClassTaskScopes[] = {
    {"class C;\n  task t; endtask\n", "endclass\nmodule m;\nendmodule\n"},
    {"module m;\n  class C;\n  task t; endtask\n", "  endclass\nendmodule\n"},
    {"class B;\n  task t; endtask\nendclass\nclass C extends B;\n",
     "endclass\nmodule m;\nendmodule\n"}};

constexpr BodyLine kOwnTaskEnable[] = {{"t();", kTaskEnableInFunction}};

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledFromAModuleInterfaceOrProgramFunctionIsReported) {
  ExpectEachLineReported(kElementTaskScopes, kOwnTaskEnable);
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledFromAGeneratePackageUnitOrClassFunctionIsReported) {
  ExpectEachLineReported(kNestedPackageUnitAndClassTaskScopes, kOwnTaskEnable);
}

TEST(FunctionTaskEnableElaboration,
     AClassTaskEnabledThroughThisSuperOrInheritanceIsReported) {
  constexpr BodyLine kThisEnable[] = {{"this.t();", kTaskEnableInFunction}};
  constexpr BodyLine kSuperEnable[] = {{"super.t();", kTaskEnableInFunction}};
  constexpr FunctionScope kDerivedScope[] = {kClassTaskScopes[2]};
  ExpectEachLineReported(kClassTaskScopes, kThisEnable);
  ExpectEachLineReported(kDerivedScope, kSuperEnable);
  ExpectEachLineReported(kDerivedScope, kOwnTaskEnable);
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledInsideForkJoinNoneOfAFunctionIsAcceptedInEveryPlace) {
  std::vector<std::string> body = {"fork t(); join_none"};
  ExpectBodyAccepted(kElementTaskScopes, body);
  ExpectBodyAccepted(kNestedPackageUnitAndClassTaskScopes, body);
  ExpectBodyAccepted(kClassTaskScopes,
                     {"fork this.t(); join_none", "fork t(); join_none"});
  constexpr FunctionScope kDerivedScope[] = {kClassTaskScopes[2]};
  ExpectBodyAccepted(kDerivedScope, {"fork super.t(); join_none"});
}

constexpr FunctionScope kNamedTaskScopes[] = {
    {"class K;\n  task t; endtask\nendclass\nmodule m;\n  K h;\n",
     "endmodule\n"},
    {"module c;\n  task t; endtask\nendmodule\nmodule m;\n  c u1();\n",
     "endmodule\n"},
    {"interface i;\n  task t; endtask\nendinterface\nmodule n(i b);\n",
     "endmodule\nmodule m;\n  i u();\n  n k(u);\nendmodule\n"},
    {"module m;\n  process p;\n", "endmodule\n"}};

constexpr const char* kNamedTaskEnables[] = {"h.t();", "u1.t();", "b.t();",
                                             "p.await();"};

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAHandleAHierarchicalNameOrAPortIsReported) {
  for (std::size_t k = 0; k < 4; ++k) {
    BodyLine lines[] = {{kNamedTaskEnables[k], kTaskEnableInFunction}};
    FunctionScope scope[] = {kNamedTaskScopes[k]};
    ExpectEachLineReported(scope, lines);
  }
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAHandleAHierarchicalNameOrAPortInForkJoinNoneIsOk) {
  for (std::size_t k = 0; k < 3; ++k) {
    FunctionScope scope[] = {kNamedTaskScopes[k]};
    ExpectBodyAccepted(
        scope, {std::string("fork ") + kNamedTaskEnables[k] + " join_none"});
  }
}

struct NamedEnable {
  FunctionScope scope;
  const char* enable;
};

constexpr FunctionScope kSemaphoreScope = {"module m;\n  semaphore s;\n",
                                           "endmodule\n"};
constexpr FunctionScope kMailboxScope = {"module m;\n  mailbox mb;\n  int v;\n",
                                         "endmodule\n"};

constexpr NamedEnable kOtherNamedTaskEnables[] = {
    {kSemaphoreScope, "s.get();"},
    {kMailboxScope, "mb.put(v);"},
    {kMailboxScope, "mb.get(v);"},
    {kMailboxScope, "mb.peek(v);"},
    {{"package pk;\n  task t; endtask\nendpackage\n"
      "module m;\n  import pk::t;\n",
      "endmodule\n"},
     "t();"},
    {{"package pk;\n  task t; endtask\nendpackage\n"
      "module m;\n  import pk::*;\n",
      "endmodule\n"},
     "t();"},
    {{"class K;\n  static task t; endtask\nendclass\nmodule m;\n",
      "endmodule\n"},
     "K::t();"},
    {{"interface i;\n  task t; endtask\nendinterface\n"
      "module m;\n  i u();\n  virtual i vi;\n",
      "endmodule\n"},
     "vi.t();"},
    {{"class K;\n  task t; endtask\nendclass\n"
      "module m;\n  typedef K KT;\n  KT h;\n",
      "endmodule\n"},
     "h.t();"},
    {{"module m;\n  import \"DPI-C\" task t();\n", "endmodule\n"}, "t();"},
    {{"task t; endtask\nmodule m;\n  function void t(); endfunction\n",
      "endmodule\n"},
     "$unit::t();"},
    {{"class K;\n  task t; endtask\nendclass\nclass K2;\n"
      "  function void t(); endfunction\nendclass\nK h;\nmodule m;\n"
      "  K2 h;\n",
      "endmodule\n"},
     "$unit::h.t();"},
    {{"module c;\n  task t; endtask\nendmodule\nmodule m;\n  c u1();\n",
      "endmodule\n"},
     "$root.m.u1.t();"},
    {{"module c;\n  task t; endtask\nendmodule\nmodule b;\n  c u2();\n"
      "endmodule\nmodule m;\n  b u1();\n",
      "endmodule\n"},
     "u1.u2.t();"},
    {{"package pk;\n  class K;\n    task t; endtask\n  endclass\n"
      "  typedef K KT;\nendpackage\nmodule m;\n  pk::KT h;\n",
      "endmodule\n"},
     "h.t();"},
    {{"module m;\n  task t; endtask\n  class d extends semaphore;\n",
      "  endclass\nendmodule\n"},
     "t();"},
    {{"class K;\n  task t; endtask\nendclass\ntypedef K KT;\n"
      "module m;\n  typedef KT KT;\n  KT h;\n",
      "endmodule\n"},
     "h.t();"},
    {{"package pk;\n  class K;\n    task t; endtask\n  endclass\n"
      "  typedef K KT;\nendpackage\nmodule m;\n  import pk::*;\n  KT h;\n",
      "endmodule\n"},
     "h.t();"},
    {{"class K;\n  task t; endtask\nendclass\ntypedef K KT;\nKT h;\n",
      "module m;\nendmodule\n"},
     "h.t();"},
    {{"package q;\n  class K;\n    task t; endtask\n  endclass\n"
      "  typedef K KT;\n  KT h;\n",
      "endpackage\nmodule m;\nendmodule\n"},
     "h.t();"},
    {{"class K;\n  task t; endtask\nendclass\n"
      "class C;\n  typedef K KT;\n  KT h;\n",
      "endclass\nmodule m;\nendmodule\n"},
     "h.t();"},
    {{"class K;\n  task t; endtask\nendclass\n"
      "class C;\n  function K h(); return null; endfunction\n",
      "endclass\nmodule m;\nendmodule\n"},
     "h.t();"},
    {{"class K;\n  task t; endtask\nendclass\n"
      "class C;\n  function K h(); return null; endfunction\n",
      "endclass\nmodule m;\nendmodule\n"},
     "h().t();"},
    {{"class K;\n  task t; endtask\nendclass\n"
      "module m;\n  function K get(); return null; endfunction\n",
      "endmodule\n"},
     "get().t();"}};

TEST(FunctionTaskEnableElaboration,
     ABuiltInImportedStaticOrInterfaceHandleTaskIsReported) {
  for (const auto& named : kOtherNamedTaskEnables) {
    BodyLine lines[] = {{named.enable, kTaskEnableInFunction}};
    FunctionScope scope[] = {named.scope};
    ExpectEachLineReported(scope, lines);
  }
}

TEST(FunctionTaskEnableElaboration,
     ABuiltInImportedStaticOrInterfaceHandleTaskInForkJoinNoneIsOk) {
  for (const auto& named : kOtherNamedTaskEnables) {
    FunctionScope scope[] = {named.scope};
    ExpectBodyAccepted(scope,
                       {std::string("fork ") + named.enable + " join_none"});
  }
}

TEST(FunctionTaskEnableElaboration,
     ABuiltInClassFunctionIsCalledFreelyThroughAHandle) {
  constexpr FunctionScope kBuiltIns[] = {
      {"module m;\n  semaphore s;\n  mailbox mb;\n  int v;\n", "endmodule\n"}};
  ExpectBodyAccepted(kBuiltIns,
                     {"s.put();", "void'(s.try_get());", "void'(mb.num());",
                      "void'(mb.try_put(v));", "void'(mb.try_get(v));",
                      "void'(mb.try_peek(v));"});
}

TEST(FunctionTaskEnableElaboration,
     AClassFunctionHidingAModuleTaskOfItsNameIsCalledFreely) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task t; endtask\n"
      "  class B;\n"
      "    function void t(); endfunction\n"
      "  endclass\n"
      "  class K extends B;\n"
      "    function void f(); t(); this.t(); endfunction\n"
      "  endclass\n"
      "  class L;\n"
      "    function void t(); endfunction\n"
      "    function void f(); t(); this.t(); endfunction\n"
      "  endclass\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FunctionTaskEnableElaboration,
     APackageFunctionHidingAUnitTaskOfItsNameIsCalledFreely) {
  ElabFixture f;
  ElaborateSrc(
      "task t; endtask\n"
      "package pk;\n"
      "  function void t(); endfunction\n"
      "  function void f(); t(); endfunction\n"
      "endpackage\n"
      "module m;\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

std::string OutOfBlockMethod(const std::string& body) {
  const std::string kClass =
      "class C;\n  event e;\n  task t; endtask\n"
      "  extern function void f();\nendclass\n";
  const std::string kMethod =
      "function void C::f();\n" + body + "endfunction\n";
  return kClass + kMethod;
}

int LineHolding(const std::string& src, std::string_view text) {
  const auto kBefore =
      src.begin() + static_cast<std::ptrdiff_t>(src.find(text));
  return static_cast<int>(std::count(src.begin(), kBefore, '\n')) + 1;
}

std::vector<std::string> OutOfBlockMethodPlaces(const std::string& body) {
  const std::string kMethod = OutOfBlockMethod(body);
  return {kMethod + "module m;\nendmodule\n",
          "package q;\n" + kMethod + "endpackage\nmodule m;\nendmodule\n",
          "module m;\n" + kMethod + "endmodule\n"};
}

TEST(FunctionTimeControlElaboration,
     AnOutOfBlockMethodBodyIsCheckedWhereverItsClassIsDeclared) {
  for (const std::string& src : OutOfBlockMethodPlaces("  @(e);\n  t();\n")) {
    ElabFixture f;
    ElaborateSrc(src, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTimeControlInFunction,
                              LineHolding(src, "@(e);"), "13.4"))
        << src;
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kTaskEnableInFunction,
                              LineHolding(src, "t();"), "13.4"))
        << src;
  }
}

TEST(FunctionTimeControlElaboration,
     AnOutOfBlockMethodBodyForkingWithoutJoinIsAccepted) {
  for (const std::string& src :
       OutOfBlockMethodPlaces("  fork @(e); t(); join_none\n")) {
    ExpectCallAccepted(src);
  }
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAHandleOfALocallyDefinedTypeIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "class K;\n  task t; endtask\nendclass\n"
      "module m;\n"
      "  function void f();\n"
      "    typedef K KT;\n"
      "    KT h;\n"
      "    h.t();\n"
      "  endfunction\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), kTaskEnableInFunction, 8, "13.4"));
}

TEST(FunctionTaskEnableElaboration,
     AChainedBuiltInCallInAContinuousAssignmentIsAccepted) {
  ExpectCallAccepted(
      "module m;\n"
      "  string s = \"a\";\n"
      "  int n;\n"
      "  assign n = s.toupper().len();\n"
      "endmodule\n");
}

TEST(FunctionTaskEnableElaboration,
     AFunctionNamedLikeAnOutOfBlockTaskOfItsScopeIsCalledFreely) {
  const std::string kScope =
      "class C;\n  extern task t();\nendclass\n"
      "task C::t(); endtask\n"
      "function void t(); endfunction\n"
      "function void f(); t(); endfunction\n";
  ExpectCallAccepted(kScope + "module m;\nendmodule\n");
  ExpectCallAccepted("package q;\n" + kScope +
                     "endpackage\nmodule m;\nendmodule\n");
}

TEST(FunctionProcessControlElaboration,
     AFunctionMaySuspendResumeAndKillAProcessInEveryPlace) {
  constexpr FunctionScope kProcessScopes[] = {
      {"module m;\n", "endmodule\n"},
      {"interface i;\n", "endinterface\nmodule m;\n  i u();\nendmodule\n"},
      {"program p0;\n", "endprogram\n"},
      {"module m;\n  if (1) begin : g\n", "  end\nendmodule\n"},
      {"package q;\n", "endpackage\nmodule m;\nendmodule\n"},
      {"", "module m;\nendmodule\n"},
      {"class C;\n", "endclass\nmodule m;\nendmodule\n"}};
  ExpectBodyAccepted(kProcessScopes,
                     {"process p;", "p = process::self();", "p.suspend();",
                      "p.resume();", "p.kill();"});
}

struct RestrictedCall {
  const char* src;
  int line;
  const char* report;
};

constexpr const char* kOutputInContinuousAssignment =
    "has output argument; cannot be called in a continuous assignment";
constexpr const char* kOutputInInitializer =
    "has output argument; cannot be called in a declaration's initializer";
constexpr const char* kOutputInEventExpression =
    "has output argument; cannot be called in an event expression";

void ExpectRestrictedCallReported(const RestrictedCall& call) {
  ElabFixture f;
  ElaborateSrc(call.src, f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), call.report, call.line, "13.4"))
      << call.src;
}

constexpr RestrictedCall kReportedOutputCalls[] = {
    {"interface i;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  assign z = f(y);\nendinterface\nmodule m;\n  i u();\nendmodule\n",
     4, kOutputInContinuousAssignment},
    {"program p;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  assign z = f(y);\nendprogram\n",
     4, kOutputInContinuousAssignment},
    {"module m;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  if (1) begin : g\n    assign z = f(y);\n  end\nendmodule\n",
     5, kOutputInContinuousAssignment},
    {"module m;\n  int y;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  wire [31:0] z = f(y);\nendmodule\n",
     4, kOutputInInitializer},
    {"interface i;\n  int y;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  int z = f(y);\nendinterface\nmodule m;\n  i u();\nendmodule\n",
     4, kOutputInInitializer},
    {"program p;\n  int y;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  int z = f(y);\nendprogram\n",
     4, kOutputInInitializer},
    {"module m;\n  int y;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  if (1) begin : g\n    int z = f(y);\n  end\nendmodule\n",
     5, kOutputInInitializer},
    {"interface i;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  initial @(f(y)) z = 1;\nendinterface\nmodule m;\n  i u();\n"
     "endmodule\n",
     4, kOutputInEventExpression},
    {"program p;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  initial @(f(y)) z = 1;\nendprogram\n",
     4, kOutputInEventExpression},
    {"module m;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  if (1) begin : g\n    initial @(f(y)) z = 1;\n  end\nendmodule\n",
     5, kOutputInEventExpression},
    {"module m;\n  int y, z;\n  bit c;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  initial @(posedge c iff f(y)) z = 1;\nendmodule\n",
     5, kOutputInEventExpression},
    {"module m;\n  int y, z;\n"
     "  function int f(inout int o); return o; endfunction\n"
     "  initial @(f(y)) z = 1;\nendmodule\n",
     4, "has inout argument; cannot be called in an event expression"},
    {"module m;\n  int y, z;\n"
     "  function automatic int f(ref int o); return o; endfunction\n"
     "  initial @(f(y)) z = 1;\nendmodule\n",
     4, "has ref argument; cannot be called in an event expression"},
    {"module m;\n  int y, z;\n"
     "  function int f(inout int o); return o; endfunction\n"
     "  initial assign z = f(y);\nendmodule\n",
     4,
     "has inout argument; cannot be called in a procedural continuous "
     "assignment"},
    {"module m;\n  int y, z;\n"
     "  function automatic int f(ref int o); return o; endfunction\n"
     "  initial force z = f(y);\nendmodule\n",
     4,
     "has ref argument; cannot be called in a procedural continuous "
     "assignment"},
    {"module m;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  initial force z = f(y);\nendmodule\n",
     4,
     "has output argument; cannot be called in a procedural continuous "
     "assignment"}};

TEST(FunctionRestrictedCallElaboration,
     AnOutputInoutOrRefFunctionOutsideAProceduralStatementIsReported) {
  for (const auto& call : kReportedOutputCalls) {
    ExpectRestrictedCallReported(call);
  }
}

constexpr RestrictedCall kUnreportedOutputCalls[] = {
    {"package q;\n  int y;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  int z = f(y);\nendpackage\nmodule m;\nendmodule\n",
     4, kOutputInInitializer},
    {"int y;\n"
     "function int f(output int o); o = 1; return 1; endfunction\n"
     "int z = f(y);\nmodule m;\nendmodule\n",
     3, kOutputInInitializer},
    {"package q;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  task automatic t(); @(f(y)) z = 1; endtask\nendpackage\n"
     "module m;\nendmodule\n",
     4, kOutputInEventExpression},
    {"int y, z;\n"
     "function int f(output int o); o = 1; return 1; endfunction\n"
     "task automatic t(); @(f(y)) z = 1; endtask\nmodule m;\nendmodule\n",
     3, kOutputInEventExpression},
    {"class C;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  task t(); @(f(y)) z = 1; endtask\nendclass\nmodule m;\nendmodule\n",
     4, kOutputInEventExpression},
    {"module m;\n  class C;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  task t(); @(f(y)) z = 1; endtask\n  endclass\nendmodule\n",
     5, kOutputInEventExpression},
    {"package q;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "endpackage\nmodule m;\n  int y, z;\n  assign z = q::f(y);\n"
     "endmodule\n",
     6, kOutputInContinuousAssignment},
    {"function int f(output int o); o = 1; return 1; endfunction\n"
     "module m;\n  int y, z;\n  assign z = f(y);\nendmodule\n",
     4, kOutputInContinuousAssignment},
    {"class C;\n"
     "  static function int f(output int o); o = 1; return 1; endfunction\n"
     "endclass\nmodule m;\n  int y, z;\n  assign z = C::f(y);\nendmodule\n",
     6, kOutputInContinuousAssignment},
    {"interface i;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "endinterface\nmodule m;\n  i u();\n  int y, z;\n"
     "  assign z = u.f(y);\nendmodule\n",
     7, kOutputInContinuousAssignment},
    {"module c(input logic [31:0] a);\nendmodule\nmodule m;\n  int y;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  c u(.a(f(y)));\nendmodule\n",
     6, "has output argument; cannot be called in a port connection"},
    {"module m;\n  int y, z;\n"
     "  import \"DPI-C\" function int f(output int o);\n"
     "  assign z = f(y);\nendmodule\n",
     4, kOutputInContinuousAssignment},
    {"class C;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  extern task t();\nendclass\n"
     "task C::t(); @(f(y)) z = 1; endtask\nmodule m;\nendmodule\n",
     6, kOutputInEventExpression},
    {"package q;\nclass C;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  extern task t();\nendclass\n"
     "task C::t(); @(f(y)) z = 1; endtask\nendpackage\n"
     "module m;\nendmodule\n",
     7, kOutputInEventExpression},
    {"module m;\nclass C;\n  int y, z;\n"
     "  function int f(output int o); o = 1; return 1; endfunction\n"
     "  extern task t();\nendclass\n"
     "task C::t(); @(f(y)) z = 1; endtask\nendmodule\n",
     7, kOutputInEventExpression}};

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionOutsideAProceduralStatementIsReportedAnywhere) {
  for (const auto& call : kUnreportedOutputCalls) {
    ExpectRestrictedCallReported(call);
  }
}

std::string InputOnlyTwin(std::string src) {
  constexpr std::pair<std::string_view, std::string_view> kEdits[] = {
      {"output int o); o = 1; return 1;", "int o); return o;"},
      {"(output int o)", "(input int o)"}};
  for (const auto& [from, to] : kEdits) {
    for (size_t at = src.find(from); at != std::string::npos;
         at = src.find(from, at + to.size())) {
      src.replace(at, from.size(), to);
    }
  }
  return src;
}

TEST(FunctionRestrictedCallElaboration,
     AnInputOnlyFunctionOutsideAProceduralStatementIsAcceptedAnywhere) {
  for (const auto& call : kUnreportedOutputCalls) {
    ExpectCallAccepted(InputOnlyTwin(call.src));
  }
}

TEST(FunctionRestrictedCallElaboration,
     AConstRefOrInputFunctionAndAnyCallInAProceduralStatementAreAccepted) {
  ExpectCallAccepted(
      "module m;\n  int y, z, v;\n  wire [31:0] w;\n"
      "  function automatic int g(const ref int o); return o; endfunction\n"
      "  function int h(int o); return o; endfunction\n"
      "  int q = g(y) + h(y);\n"
      "  initial @(g(y) or h(y)) z = 2;\n"
      "  initial force w = g(y) + h(y);\nendmodule\n");
  ExpectCallAccepted(
      "package q;\n  int y;\n"
      "  function int h(int o); return o; endfunction\n"
      "  int z = h(y);\nendpackage\nmodule m;\nendmodule\n");
  ExpectCallAccepted(
      "module m;\n  int y, z, v;\n"
      "  function int f(output int o); o = 1; return 1; endfunction\n"
      "  initial z = f(y);\n"
      "  always @(z) v = f(y);\n"
      "  initial if (f(y) == 1) z = 3;\nendmodule\n");
}

}  // namespace
