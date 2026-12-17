#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_function_call_restrictions.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kRefInEventExpression =
    "has ref argument; cannot be called in an event expression";
constexpr std::string_view kRefInContinuousAssignment =
    "has ref argument; cannot be called in a continuous assignment";
constexpr std::string_view kRefInProceduralContinuousAssignment =
    "has ref argument; cannot be called in a procedural continuous "
    "assignment";
constexpr std::string_view kRefInInitializer =
    "has ref argument; cannot be called in a declaration's initializer";

std::string ClassKStatic() {
  return "class K;\n  static task t; endtask\n"
         "  static function void g(); endfunction\nendclass\n";
}

std::string ClassKP() {
  return "class KP;\n  function void put(int v); endfunction\nendclass\n";
}

struct RefCall {
  std::string src;
  std::string call;
  std::string twin;
  std::string_view report;
};

void ExpectRefCallReportedBesideTwin(const RefCall& c) {
  ExpectReported(c.src, c.report, c.call);
  ExpectAccepted(Replaced(c.src, c.call, c.twin));
}

struct SpecializedEnable {
  std::string src;
  std::string enable;
  std::vector<std::pair<std::string, std::string>> accepted_edits;
};

void ExpectSpecializedEnableReported(const SpecializedEnable& c) {
  ExpectReported(c.src, kTaskEnableInFunction, c.enable);
  ExpectAccepted(Replaced(c.src, c.enable, "fork " + c.enable + " join_none"));
  for (const auto& [kFrom, kTo] : c.accepted_edits) {
    ExpectAccepted(Replaced(c.src, kFrom, kTo));
  }
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughACastReceiverIsReported) {
  const std::vector<TaskEnableCase> kCases = {
      {ClassK() + "module m;\n  K h;\n", "endmodule\n", "K'(h).t();",
       "K'(h).g();"},
      {"class B;\n  task t; endtask\n  function void g(); endfunction\n"
       "endclass\nclass D extends B;\nendclass\nmodule m;\n  D d;\n",
       "endmodule\n", "B'(d).t();", "B'(d).g();"},
      {ClassK() + "typedef K KT;\nmodule m;\n  K h;\n", "endmodule\n",
       "KT'(h).t();", "KT'(h).g();"},
      {"package pk;\n" + ClassK() + "endpackage\nmodule m;\n  pk::K h;\n",
       "endmodule\n", "pk::K'(h).t();", "pk::K'(h).g();"},
      {"class C;\n  class D;\n    task t; endtask\n"
       "    function void g(); endfunction\n  endclass\nendclass\n"
       "module m;\n  C::D h;\n",
       "endmodule\n", "C::D'(h).t();", "C::D'(h).g();"},
      {"class P #(int W = 1);\n  task t; endtask\n"
       "  function void g(); endfunction\nendclass\nmodule m;\n  P#(8) h;\n",
       "endmodule\n", "P#(8)'(h).t();", "P#(8)'(h).g();"},
      {"module m;\n  semaphore s;\n", "endmodule\n", "semaphore'(s).get();",
       "void'(semaphore'(s).try_get());"}};
  for (const TaskEnableCase& c : kCases)
    ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughACastReceiverIsReported) {
  ExpectOutputCallReportedBesideInputOnlyTwin(
      {ClassKOut() +
           "module m;\n  K h;\n  int y, z;\n  initial @(K'(h).f(y)) z = 1;\n"
           "endmodule\n",
       "K'(h).f(y)", kOutputInEventExpression});
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAStructureOrUnionMemberIsReported) {
  const std::string kS = "typedef struct { int n; K h; } S;\n";
  const std::vector<TaskEnableCase> kCases = {
      {ClassK() + kS + "module m;\n  S st;\n", "endmodule\n", "st.h.t();",
       "st.h.g();"},
      {ClassK() + "module m;\n  struct { int n; K h; } st;\n", "endmodule\n",
       "st.h.t();", "st.h.g();"},
      {ClassK() + kS +
           "typedef struct { int n; S sub; } O;\nmodule m;\n"
           "  O st;\n",
       "endmodule\n", "st.sub.h.t();", "st.sub.h.g();"},
      {ClassK() + "module m;\n  struct { int n; struct { K h; } sub; } st;\n",
       "endmodule\n", "st.sub.h.t();", "st.sub.h.g();"},
      {ClassK() + kS + "module m;\n  S sa[2];\n", "endmodule\n", "sa[0].h.t();",
       "sa[0].h.g();"},
      {ClassK() + kS + "class C;\n  S st;\nendclass\nmodule m;\n  C c;\n",
       "endmodule\n", "c.st.h.t();", "c.st.h.g();"},
      {ClassK() + kS +
           "module m;\n  S st;\n  function S get(); return st; endfunction\n",
       "endmodule\n", "get().h.t();", "get().h.g();"},
      {"package pk;\n" + ClassK() + kS + "  S st;\nendpackage\nmodule m;\n",
       "endmodule\n", "pk::st.h.t();", "pk::st.h.g();"},
      {ClassK() + "typedef union tagged { int n; K h; } U;\nmodule m;\n"
                  "  U u;\n",
       "endmodule\n", "u.h.t();", "u.h.g();"},
      {"typedef struct { int n; mailbox mb; } S;\nmodule m;\n  S st;\n"
       "  int v;\n",
       "endmodule\n", "st.mb.put(v);", "void'(st.mb.try_put(v));"}};
  for (const TaskEnableCase& c : kCases)
    ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionTaskEnableElaboration, AReceiverNamingNothingEnablesNoTask) {
  const std::string kNoMember =
      ClassK() +
      "typedef struct { int n; K h; } S;\nmodule m;\n  S st;\n"
      "  function void f();\n    st.zz.t();\n  endfunction\n"
      "endmodule\n";
  ElabFixture member;
  ElaborateSrc(kNoMember, member);
  EXPECT_TRUE(ReportedError(member.diag.Diagnostics(),
                            "structure 'S' has no member named 'zz'",
                            LineHolding(kNoMember, "st.zz.t();"), "23.7"));
  EXPECT_FALSE(ReportedError(member.diag.Diagnostics(), kTaskEnableInFunction,
                             LineHolding(kNoMember, "st.zz.t();"), "13.4"));
  const std::string kNoNestedScope = ClassKStatic() +
                                     "class D;\nendclass\nmodule m;\n"
                                     "  function void f();\n    D::NOPE::t();\n"
                                     "  endfunction\nendmodule\n";
  ElabFixture nested;
  ElaborateSrc(kNoNestedScope, nested);
  EXPECT_FALSE(ReportedError(nested.diag.Diagnostics(), kTaskEnableInFunction,
                             LineHolding(kNoNestedScope, "t();"), "13.4"));
  const std::string kNoRootScope =
      ClassKStatic() +
      "module m;\n  function void f();\n"
      "    NOPE::K::t();\n  endfunction\nendmodule\n";
  ElabFixture root;
  ElaborateSrc(kNoRootScope, root);
  EXPECT_TRUE(ReportedError(root.diag.Diagnostics(),
                            "reference to unresolved package or scope 'NOPE'",
                            LineHolding(kNoRootScope, "NOPE::K::t();"),
                            "26.3"));
  EXPECT_FALSE(ReportedError(root.diag.Diagnostics(), kTaskEnableInFunction,
                             LineHolding(kNoRootScope, "t();"), "13.4"));
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughAStructureMemberIsReported) {
  ExpectOutputCallReportedBesideInputOnlyTwin(
      {ClassKOut() +
           "typedef struct { K h; } S;\nmodule m;\n  S st;\n  int y, z;\n"
           "  initial @(st.h.f(y)) z = 1;\nendmodule\n",
       "st.h.f(y)", kOutputInEventExpression});
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughATypedefOrInheritedClassScopeIsReported) {
  const std::vector<TaskEnableCase> kCases = {
      {ClassKStatic() + "module m;\n  typedef K KT;\n", "endmodule\n",
       "KT::t();", "KT::g();"},
      {ClassKStatic() + "typedef K KT;\nmodule m;\n", "endmodule\n", "KT::t();",
       "KT::g();"},
      {"package pk;\n" + ClassKStatic() +
           "  typedef K KT;\nendpackage\nmodule m;\n",
       "endmodule\n", "pk::KT::t();", "pk::KT::g();"},
      {ClassKStatic() + "class C;\n  typedef K KT;\nendclass\nmodule m;\n",
       "endmodule\n", "C::KT::t();", "C::KT::g();"},
      {ClassKStatic() +
           "class B;\n  typedef K KT;\nendclass\nclass D extends B;\n"
           "endclass\nmodule m;\n",
       "endmodule\n", "D::KT::t();", "D::KT::g();"},
      {"class B;\n  class E;\n    static task t; endtask\n"
       "    static function void g(); endfunction\n  endclass\nendclass\n"
       "class D extends B;\nendclass\nmodule m;\n",
       "endmodule\n", "D::E::t();", "D::E::g();"},
      {ClassK() + "class C;\n  static K h;\nendclass\ntypedef C CT;\n"
                  "module m;\n",
       "endmodule\n", "CT::h.t();", "CT::h.g();"},
      {"class P #(int W = 1);\n  static task t; endtask\n"
       "  static function void g(); endfunction\nendclass\n"
       "typedef P#(8) PT;\nmodule m;\n",
       "endmodule\n", "PT::t();", "PT::g();"}};
  for (const TaskEnableCase& c : kCases)
    ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughATypedefClassScopeIsReported) {
  ExpectOutputCallReportedBesideInputOnlyTwin(
      {"class K;\n"
       "  static function int f(output int o); o = 1; return 1; endfunction\n"
       "endclass\ntypedef K KT;\nmodule m;\n  int y, z;\n"
       "  initial @(KT::f(y)) z = 1;\nendmodule\n",
       "KT::f(y)", kOutputInEventExpression});
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughTheHandleProcessSelfReturnsIsReported) {
  const std::string kAwait = "process::self().await();";
  const std::string kStatus = "void'(process::self().status());";
  const std::vector<TaskEnableCase> kCases = {
      {"module m;\n", "endmodule\n", kAwait, kStatus},
      {"module m;\n", "endmodule\n", "std::" + kAwait,
       "void'(std::process::self().status());"},
      {"interface i;\n", "endinterface\nmodule m;\n  i u();\nendmodule\n",
       kAwait, kStatus},
      {"program p;\n", "endprogram\n", kAwait, kStatus},
      {"package pk;\n", "endpackage\n", kAwait, kStatus},
      {"class C;\n", "endclass\nmodule m;\nendmodule\n", kAwait, kStatus},
      {"", "module m;\nendmodule\n", kAwait, kStatus},
      {"class K;\n  task t; endtask\n  function void await(); endfunction\n"
       "endclass\nclass process;\n"
       "  static function K self(); return null; endfunction\nendclass\n"
       "module m;\n",
       "endmodule\n", "process::self().t();", "process::self().await();"}};
  for (const TaskEnableCase& c : kCases)
    ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionRestrictedCallElaboration,
     AMailboxTryGetOrTryPeekIsReportedWhereARefFunctionIsBarred) {
  const std::string kMailbox =
      "module m;\n  mailbox mb = new;\n  int v, n, z;\n";
  const std::vector<RefCall> kCases = {
      {kMailbox + "  initial @(mb.try_get(v)) z = 1;\nendmodule\n",
       "mb.try_get(v)", "mb.num()", kRefInEventExpression},
      {kMailbox + "  initial @(mb.try_peek(v)) z = 1;\nendmodule\n",
       "mb.try_peek(v)", "mb.num()", kRefInEventExpression},
      {kMailbox + "  assign n = mb.try_get(v);\nendmodule\n", "mb.try_get(v)",
       "mb.num()", kRefInContinuousAssignment},
      {kMailbox + "  initial assign n = mb.try_get(v);\nendmodule\n",
       "mb.try_get(v)", "mb.num()", kRefInProceduralContinuousAssignment},
      {kMailbox + "  int w = mb.try_get(v);\nendmodule\n", "mb.try_get(v)",
       "mb.num()", kRefInInitializer},
      {"module m;\n  mailbox #(int) mb = new;\n  int v, z;\n"
       "  initial @(mb.try_get(v)) z = 1;\nendmodule\n",
       "mb.try_get(v)", "mb.num()", kRefInEventExpression},
      {"module m;\n  mailbox mbs[2];\n  int v, z;\n"
       "  initial @(mbs[0].try_get(v)) z = 1;\nendmodule\n",
       "mbs[0].try_get(v)", "mbs[0].num()", kRefInEventExpression},
      {"package pk;\n  mailbox mb = new;\nendpackage\nmodule m;\n  int v, z;\n"
       "  initial @(pk::mb.try_get(v)) z = 1;\nendmodule\n",
       "pk::mb.try_get(v)", "pk::mb.num()", kRefInEventExpression},
      {"class C;\n  static mailbox mb = new;\nendclass\nmodule m;\n"
       "  int v, z;\n  initial @(C::mb.try_get(v)) z = 1;\nendmodule\n",
       "C::mb.try_get(v)", "C::mb.num()", kRefInEventExpression}};
  for (const RefCall& c : kCases) ExpectRefCallReportedBesideTwin(c);
  ExpectAccepted(
      "module m;\n  semaphore s = new;\n  mailbox mb = new;\n  int v, z;\n"
      "  initial @(s.try_get()) z = 1;\n"
      "  initial @(mb.try_put(v)) z = 2;\nendmodule\n");
}

TEST(FunctionRestrictedCallElaboration,
     ACoverageMethodGivenItsRefPairIsReportedWhereARefFunctionIsBarred) {
  const std::string kModule =
      "module m;\n  bit a, b;\n  int c, t, z;\n  real r;\n"
      "  covergroup cg;\n    cp : coverpoint a;\n    cq : coverpoint b;\n"
      "    x : cross cp, cq;\n  endgroup\n  cg cv = new;\n";
  auto at_event = [&](const std::string& call) {
    return kModule + "  initial @(" + call + ") z = 1;\nendmodule\n";
  };
  const std::string kPackage =
      "package pk;\n  bit a;\n  covergroup cg;\n    cp : coverpoint a;\n"
      "  endgroup\nendpackage\n";
  const std::string kEmbedding =
      "class C;\n  bit a;\n  int c, t, z;\n  covergroup cg;\n"
      "    cp : coverpoint a;\n  endgroup\n"
      "  function new(); cg = new; endfunction\n";
  const std::vector<RefCall> kCases = {
      {at_event("cg::get_coverage(c, t)"), "cg::get_coverage(c, t)",
       "cg::get_coverage()", kRefInEventExpression},
      {at_event("cv.get_inst_coverage(c, t)"), "cv.get_inst_coverage(c, t)",
       "cv.get_inst_coverage()", kRefInEventExpression},
      {at_event("cg::cp::get_coverage(c, t)"), "cg::cp::get_coverage(c, t)",
       "cg::cp::get_coverage()", kRefInEventExpression},
      {at_event("cv.cp.get_inst_coverage(c, t)"),
       "cv.cp.get_inst_coverage(c, t)", "cv.cp.get_inst_coverage()",
       kRefInEventExpression},
      {at_event("cv.x.get_inst_coverage(c, t)"), "cv.x.get_inst_coverage(c, t)",
       "cv.x.get_inst_coverage()", kRefInEventExpression},
      {kModule + "  assign r = cv.get_inst_coverage(c, t);\nendmodule\n",
       "cv.get_inst_coverage(c, t)", "cv.get_inst_coverage()",
       kRefInContinuousAssignment},
      {kModule + "  real w = cg::get_coverage(c, t);\nendmodule\n",
       "cg::get_coverage(c, t)", "cg::get_coverage()", kRefInInitializer},
      {kPackage + "module m;\n  int c, t, z;\n"
                  "  initial @(pk::cg::get_coverage(c, t)) z = 1;\nendmodule\n",
       "pk::cg::get_coverage(c, t)", "pk::cg::get_coverage()",
       kRefInEventExpression},
      {kPackage + "module m;\n  pk::cg cv = new;\n  int c, t, z;\n"
                  "  initial @(cv.get_inst_coverage(c, t)) z = 1;\nendmodule\n",
       "cv.get_inst_coverage(c, t)", "cv.get_inst_coverage()",
       kRefInEventExpression},
      {kEmbedding + "endclass\nmodule m;\n  C o;\n  int c, t, z;\n"
                    "  initial @(o.cg.get_inst_coverage(c, t)) z = 1;\n"
                    "endmodule\n",
       "o.cg.get_inst_coverage(c, t)", "o.cg.get_inst_coverage()",
       kRefInEventExpression},
      {kEmbedding + "  task run();\n    @(cg.get_inst_coverage(c, t)) z = 1;\n"
                    "  endtask\nendclass\nmodule m;\nendmodule\n",
       "cg.get_inst_coverage(c, t)", "cg.get_inst_coverage()",
       kRefInEventExpression}};
  for (const RefCall& c : kCases) ExpectRefCallReportedBesideTwin(c);
}

std::string Holder(std::string_view params, std::string_view member) {
  return std::string("class H #(") + std::string(params) + ");\n  " +
         std::string(member) + " mb;\n  function void f();\n" +
         "    mb.put(1);\n  endfunction\nendclass\n";
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAPropertyTypedByAClassTypeParameterIsReported) {
  const std::string kPut = "mb.put(1);";
  const std::pair<std::string, std::string> kTryPut = {kPut,
                                                       "void'(mb.try_put(1));"};
  const std::vector<SpecializedEnable> kCases = {
      {ClassKP() + Holder("type T = int", "T") +
           "module m;\n  H #(mailbox) x;\nendmodule\n",
       kPut,
       {kTryPut, {"H #(mailbox) x;", "H #(KP) x;"}}},
      {ClassKP() + Holder("type T = mailbox", "T") +
           "module m;\n  H x;\nendmodule\n",
       kPut,
       {kTryPut, {"H x;", "H #(KP) x;"}}},
      {ClassKP() + Holder("int W = 1, type T = int", "T") +
           "module m;\n  H #(4, mailbox) x;\nendmodule\n",
       kPut,
       {kTryPut, {"H #(4, mailbox) x;", "H #(4, KP) x;"}}},
      {ClassKP() + Holder("type T = int", "T") +
           "module m;\n  H #(.T(mailbox)) x;\nendmodule\n",
       kPut,
       {kTryPut, {"H #(.T(mailbox)) x;", "H #(.T(KP)) x;"}}},
      {ClassKP() + Holder("type T = int", "T") +
           "typedef H #(mailbox) HM;\nmodule m;\n  HM x;\nendmodule\n",
       kPut,
       {kTryPut, {"typedef H #(mailbox) HM;", "typedef H #(KP) HM;"}}},
      {ClassKP() + Holder("type T = int", "T") +
           "class D extends H #(mailbox);\nendclass\nmodule m;\n  D d;\n"
           "endmodule\n",
       kPut,
       {kTryPut, {"extends H #(mailbox);", "extends H #(KP);"}}},
      {ClassKP() + "package pk;\n" + Holder("type T = int", "T") +
           "endpackage\nmodule m;\n  pk::H #(mailbox) x;\nendmodule\n",
       kPut,
       {kTryPut, {"pk::H #(mailbox) x;", "pk::H #(KP) x;"}}},
      {ClassKP() + "module m;\n" + Holder("type T = int", "T") +
           "  H #(mailbox) x;\nendmodule\n",
       kPut,
       {kTryPut, {"H #(mailbox) x;", "H #(KP) x;"}}},
      {Holder("type T = int, localparam type L = mailbox", "L") +
           "module m;\n  H #(int) x;\nendmodule\n",
       kPut,
       {kTryPut}},
      {ClassKP() + "class O;\n" + Holder("type T = int", "T") +
           "endclass\nmodule m;\n  O::H #(mailbox) x;\nendmodule\n",
       kPut,
       {kTryPut, {"O::H #(mailbox) x;", "O::H #(KP) x;"}}},
      {ClassKP() + "class H #(type T = int);\n  T mb;\n  function void f();\n"
                   "    if (mb != null) mb.put(1);\n  endfunction\nendclass\n"
                   "module m;\n  H #(mailbox) x;\nendmodule\n",
       kPut,
       {kTryPut, {"H #(mailbox) x;", "H #(KP) x;"}}}};
  for (const SpecializedEnable& c : kCases) ExpectSpecializedEnableReported(c);
  ExpectSpecializedEnableReported(
      {ClassK() +
           "class KG;\n  function void t(); endfunction\nendclass\n"
           "class H #(type T = int);\n  T mb;\n  function void f();\n"
           "    mb.t();\n  endfunction\nendclass\nmodule m;\n  H #(K) x;\n"
           "endmodule\n",
       "mb.t();",
       {{"mb.t();", "mb.g();"}, {"H #(K) x;", "H #(KG) x;"}}});
}

TEST(
    FunctionRestrictedCallElaboration,
    AnOutputFunctionCalledThroughAPropertyTypedByAClassTypeParameterIsReported) {
  ExpectOutputCallReportedBesideInputOnlyTwin(
      {ClassKOut() +
           "class H #(type T = int);\n  T h;\n  int y, z;\n  task run();\n"
           "    @(h.f(y)) z = 1;\n  endtask\nendclass\nmodule m;\n"
           "  H #(K) x;\nendmodule\n",
       "h.f(y)", kOutputInEventExpression});
}

std::string Instantiated(std::string_view header, std::string_view body,
                         std::string_view instance) {
  return ClassKP() + "module c" + std::string(header) + ";\n" +
         std::string(body) +
         "  T mb;\n  function void f();\n    mb.put(1);\n  endfunction\n"
         "endmodule\nmodule m;\n  " +
         std::string(instance) + "\nendmodule\n";
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAVariableTypedByAModuleTypeParameterIsReported) {
  const std::string kPut = "mb.put(1);";
  const std::pair<std::string, std::string> kTryPut = {kPut,
                                                       "void'(mb.try_put(1));"};
  const std::vector<SpecializedEnable> kCases = {
      {Instantiated(" #(parameter type T = int)", "", "c #(mailbox) u();"),
       kPut,
       {kTryPut, {"c #(mailbox) u();", "c #(KP) u();"}}},
      {Instantiated(" #(parameter type T = mailbox)", "", "c u();"),
       kPut,
       {kTryPut, {"c u();", "c #(KP) u();"}}},
      {Instantiated("", "  parameter type T = mailbox;\n", "c u();"),
       kPut,
       {kTryPut, {"c u();", "c #(.T(KP)) u();"}}},
      {Instantiated("", "  parameter type T = KP;\n", "c #(.T(mailbox)) u();"),
       kPut,
       {kTryPut, {"c #(.T(mailbox)) u();", "c u();"}}}};
  for (const SpecializedEnable& c : kCases) ExpectSpecializedEnableReported(c);
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAVariableTypedByAUnitOrPackageTypeParameterIsReported) {
  const std::string kPut = "mb.put(1);";
  const std::pair<std::string, std::string> kTryPut = {kPut,
                                                       "void'(mb.try_put(1));"};
  const std::pair<std::string, std::string> kToKP = {
      "parameter type T = mailbox;", "parameter type T = KP;"};
  const std::string kModule =
      "  T mb;\n  function void f();\n    mb.put(1);\n  endfunction\n"
      "endmodule\n";
  const std::vector<SpecializedEnable> kCases = {
      {ClassKP() + "parameter type T = mailbox;\nmodule m;\n" + kModule,
       kPut,
       {kTryPut, kToKP}},
      {ClassKP() +
           "package pk;\n  parameter type T = mailbox;\nendpackage\n"
           "module m;\n  import pk::*;\n" +
           kModule,
       kPut,
       {kTryPut, kToKP}}};
  for (const SpecializedEnable& c : kCases) ExpectSpecializedEnableReported(c);
}

std::string SpecializedBase(std::string_view params) {
  return ClassKP() + "class B #(" + std::string(params) +
         ");\n  T mb;\n  function T get(); return mb; endfunction\n"
         "endclass\n";
}

std::string DerivedHandle(std::string_view derived, std::string_view enable) {
  return std::string(derived) +
         "module m;\n  D d;\n  function void f();\n    " + std::string(enable) +
         "\n  endfunction\nendmodule\n";
}

std::string DerivedMethod(std::string_view header, std::string_view enable) {
  return std::string(header) + "  function void f();\n    " +
         std::string(enable) +
         "\n  endfunction\nendclass\nmodule m;\n"
         "endmodule\n";
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAMemberInheritedFromASpecializedBaseIsReported) {
  const std::string kBase = SpecializedBase("type T = int");
  const std::string kExtends = "class D extends B #(mailbox);\n";
  const std::pair<std::string, std::string> kToKP = {"extends B #(mailbox);",
                                                     "extends B #(KP);"};
  const std::vector<SpecializedEnable> kCases = {
      {DerivedHandle(kBase + kExtends + "endclass\n", "d.mb.put(1);"),
       "d.mb.put(1);",
       {{"d.mb.put(1);", "void'(d.mb.try_put(1));"}, kToKP}},
      {DerivedHandle(kBase + kExtends + "endclass\n", "d.get().put(1);"),
       "d.get().put(1);",
       {{"d.get().put(1);", "void'(d.get().try_put(1));"}, kToKP}},
      {DerivedHandle(kBase + "class D extends B #(.T(mailbox));\nendclass\n",
                     "d.mb.put(1);"),
       "d.mb.put(1);",
       {{"B #(.T(mailbox))", "B #(.T(KP))"}}},
      {DerivedHandle(SpecializedBase("int W = 1, type T = int") +
                         "class D extends B #(4, mailbox);\nendclass\n",
                     "d.mb.put(1);"),
       "d.mb.put(1);",
       {{"B #(4, mailbox)", "B #(4, KP)"}}},
      {DerivedHandle(SpecializedBase("type T = mailbox") +
                         "class D extends B;\nendclass\n",
                     "d.mb.put(1);"),
       "d.mb.put(1);",
       {{"type T = mailbox", "type T = KP"}}},
      {DerivedHandle(kBase + "class E #(type U = int) extends B #(U);\n"
                             "endclass\nclass D extends E #(mailbox);\n"
                             "endclass\n",
                     "d.mb.put(1);"),
       "d.mb.put(1);",
       {{"E #(mailbox)", "E #(KP)"}}},
      {DerivedHandle(ClassKP() + "class B;\n  mailbox mb;\nendclass\n"
                                 "class D extends B;\nendclass\n",
                     "d.mb.put(1);"),
       "d.mb.put(1);",
       {{"mailbox mb;", "KP mb;"}}},
      {DerivedMethod(kBase + kExtends, "mb.put(1);"), "mb.put(1);", {kToKP}},
      {DerivedMethod(kBase + kExtends, "get().put(1);"),
       "get().put(1);",
       {kToKP}},
      {DerivedMethod(kBase + kExtends, "super.mb.put(1);"),
       "super.mb.put(1);",
       {kToKP}}};
  for (const SpecializedEnable& c : kCases) ExpectSpecializedEnableReported(c);
}

TEST(
    FunctionRestrictedCallElaboration,
    AnOutputFunctionCalledThroughAMemberInheritedFromASpecializedBaseIsReported) {
  ExpectOutputCallReportedBesideInputOnlyTwin(
      {ClassKOut() + "class B #(type T = int);\n  T h;\nendclass\n"
                     "class D extends B #(K);\nendclass\nmodule m;\n  D d;\n"
                     "  int y, z;\n  initial @(d.h.f(y)) z = 1;\nendmodule\n",
       "d.h.f(y)", kOutputInEventExpression});
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledInsideAJoinOrJoinAnyOfASpecializedMethodIsReported) {
  for (const std::string_view kJoin : {"join", "join_any"}) {
    const std::string kSrc =
        ClassKP() +
        "class H #(type T = int);\n  T mb;\n  function void f();\n"
        "    fork mb.put(1); " +
        std::string(kJoin) +
        "\n  endfunction\nendclass\nmodule m;\n  H #(mailbox) x;\n"
        "endmodule\n";
    ExpectReported(kSrc, kTaskEnableInFunction, "fork mb.put(1);");
    ExpectAccepted(Replaced(
        kSrc, std::string("fork mb.put(1); ") + std::string(kJoin) + "\n",
        "fork mb.put(1); join_none\n"));
  }
}

void ExpectNearestDeclarationNamesTheType(const std::string& src,
                                          const std::string& enable) {
  ExpectSpecializedEnableReported(
      {Replaced(Replaced(src, "NEARER", "mailbox"), "FARTHER", "KP"),
       enable,
       {}});
  ExpectAccepted(Replaced(Replaced(src, "NEARER", "KP"), "FARTHER", "mailbox"));
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughATypeParameterIsCheckedAgainstItsNearestDeclaration) {
  const std::string kMethod =
      "  T mb;\n  function void f();\n    mb.put(1);\n  endfunction\n";
  const std::string kBase =
      "typedef FARTHER U;\nclass B #(type T = int);\n  T mb;\nendclass\n"
      "class D #(type U = int) extends B #(U);\n";
  const std::string kInstance = "endmodule\nmodule m;\n  c #(NEARER) u();\n";
  const std::vector<std::pair<std::string, std::string>> kCases = {
      {"module m #(parameter type T = FARTHER);\n  class C;\n"
       "    parameter type T = NEARER;\n" +
           kMethod + "  endclass\n",
       "mb.put(1);"},
      {"module m;\n  typedef FARTHER T;\n  class H #(type T = int);\n" +
           kMethod + "  endclass\n  H #(NEARER) x;\n",
       "mb.put(1);"},
      {"typedef FARTHER T;\nclass H #(type T = int);\n" + kMethod +
           "endclass\nmodule m;\n  H #(NEARER) x;\n",
       "mb.put(1);"},
      {"typedef FARTHER T;\nmodule c #(parameter type T = int);\n" + kMethod +
           kInstance,
       "mb.put(1);"},
      {"package pk;\n  typedef FARTHER T;\nendpackage\n"
       "module c import pk::*; #(parameter type T = int);\n" +
           kMethod + kInstance,
       "mb.put(1);"},
      {kBase + "  function void f();\n    mb.put(1);\n  endfunction\n"
               "endclass\nmodule m;\n  D #(NEARER) d;\n",
       "mb.put(1);"},
      {kBase + "endclass\nmodule m;\n  D #(NEARER) d;\n"
               "  function void f();\n    d.mb.put(1);\n  endfunction\n",
       "d.mb.put(1);"}};
  for (const auto& [kSrc, kEnable] : kCases) {
    ExpectNearestDeclarationNamesTheType(ClassKP() + kSrc + "endmodule\n",
                                         kEnable);
  }
}

TEST(
    FunctionRestrictedCallElaboration,
    AnOutputFunctionCalledThroughAVariableTypedByAModuleTypeParameterIsReported) {
  ExpectOutputCallReportedBesideInputOnlyTwin(
      {ClassKOut() +
           "module c #(parameter type T = int);\n  T h;\n  int y, z;\n"
           "  initial @(h.f(y)) z = 1;\nendmodule\nmodule m;\n"
           "  c #(K) u();\nendmodule\n",
       "h.f(y)", kOutputInEventExpression});
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAMemberOfASpecializedHandleIsReported) {
  const std::string kH = "class H #(type T = int);\n  T m;\nendclass\n";
  const std::vector<TaskEnableCase> kCases = {
      {kH + "module m;\n  H #(mailbox) x;\n", "endmodule\n", "x.m.put(1);",
       "void'(x.m.try_put(1));"},
      {"class H #(type T = mailbox);\n  T m;\nendclass\nmodule m;\n  H x;\n",
       "endmodule\n", "x.m.put(1);", "void'(x.m.try_put(1));"},
      {ClassK() + kH + "module m;\n  H #(K) x;\n", "endmodule\n", "x.m.t();",
       "x.m.g();"},
      {kH + "module m;\n  H #(.T(mailbox)) x;\n", "endmodule\n", "x.m.put(1);",
       "void'(x.m.try_put(1));"},
      {"class H #(int W = 1, type T = int);\n  T m;\nendclass\nmodule m;\n"
       "  H #(4, mailbox) x;\n",
       "endmodule\n", "x.m.put(1);", "void'(x.m.try_put(1));"},
      {kH + "typedef H #(mailbox) HM;\nmodule m;\n  HM x;\n", "endmodule\n",
       "x.m.put(1);", "void'(x.m.try_put(1));"},
      {"class H #(type T = int);\n  static T sm;\nendclass\nmodule m;\n",
       "endmodule\n", "H #(mailbox)::sm.put(1);",
       "void'(H #(mailbox)::sm.try_put(1));"},
      {"class H #(type T = int);\n  T m;\n"
       "  function T get(); return m; endfunction\nendclass\nmodule m;\n"
       "  H #(mailbox) x;\n",
       "endmodule\n", "x.get().put(1);", "void'(x.get().try_put(1));"}};
  for (const TaskEnableCase& c : kCases)
    ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughAMemberOfASpecializedHandleIsReported) {
  ExpectOutputCallReportedBesideInputOnlyTwin(
      {ClassKOut() + "class H #(type T = int);\n  T m;\nendclass\nmodule m;\n"
                     "  H #(K) x;\n  int y, z;\n  initial @(x.m.f(y)) z = 1;\n"
                     "endmodule\n",
       "x.m.f(y)", kOutputInEventExpression});
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAUnitScopedNameSearchesTheCompilationUnit) {
  const std::vector<TaskEnableCase> kCases = {
      {"class K;\n  static task t; endtask\nendclass\nmodule m;\n"
       "  class K;\n    static function void t(); endfunction\n  endclass\n",
       "endmodule\n", "$unit::K::t();", "K::t();"},
      {"class K;\n  static task t; endtask\nendclass\nclass G;\n"
       "  static function void t(); endfunction\nendclass\ntypedef K KT;\n"
       "module m;\n  typedef G KT;\n",
       "endmodule\n", "$unit::KT::t();", "KT::t();"},
      {ClassK() + "module m;\n  class K;\n    function void t(); endfunction\n"
                  "  endclass\n  $unit::K h;\n  K k;\n",
       "endmodule\n", "$unit::K'(h).t();", "K'(k).t();"}};
  for (const TaskEnableCase& c : kCases)
    ExpectEnableReportedBesideAcceptedTwins(c);
  ExpectAccepted(
      "class K;\n  static function void t(); endfunction\nendclass\n"
      "module m;\n  class K;\n    static task t; endtask\n  endclass\n"
      "  function void f();\n    $unit::K::t();\n  endfunction\nendmodule\n");
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughAUnitScopedNameSearchesTheCompilationUnit) {
  const std::string kSrc =
      "class K;\n"
      "  static function int f(output int o); o = 1; return 1; endfunction\n"
      "endclass\nmodule m;\n  class K;\n"
      "    static function int f(int o); return o; endfunction\n"
      "  endclass\n  int y, z;\n  initial @($unit::K::f(y)) z = 1;\n"
      "  initial @(K::f(y)) z = 2;\nendmodule\n";
  ExpectOutputCallReportedBesideInputOnlyTwin(
      {kSrc, "$unit::K::f(y)", kOutputInEventExpression});
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kOutputInEventExpression,
                            LineHolding(kSrc, "@($unit::K::f(y))"), "13.4"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kOutputInEventExpression,
                             LineHolding(kSrc, "@(K::f(y))"), "13.4"));
}

}  // namespace
