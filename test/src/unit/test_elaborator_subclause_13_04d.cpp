#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kTaskEnableInFunction =
    "function cannot enable a task";
constexpr std::string_view kOutputInContinuousAssignment =
    "has output argument; cannot be called in a continuous assignment";
constexpr std::string_view kOutputInEventExpression =
    "has output argument; cannot be called in an event expression";

std::string ClassK() {
  return "class K;\n  task t; endtask\n  function void g(); endfunction\n"
         "endclass\n";
}

std::string ClassKOut() {
  return "class K;\n"
         "  function int f(output int o); o = 1; return 1; endfunction\n"
         "endclass\n";
}

struct Enable {
  std::string opening;
  std::string closing;
  std::string enable;
  std::string call;
};

std::string WithFunction(const Enable& c,
                         const std::vector<std::string>& body) {
  std::string src = c.opening + "  function void f();\n";
  for (const std::string& line : body) src += "    " + line + "\n";
  return src + "  endfunction\n" + c.closing;
}

uint32_t BodyLine(const Enable& c) {
  return static_cast<uint32_t>(
             std::count(c.opening.begin(), c.opening.end(), '\n')) +
         2;
}

void ExpectEnableReportedBesideAcceptedTwins(const Enable& c) {
  const std::string kReported = WithFunction(c, {c.enable});
  ElabFixture reported;
  ElaborateSrc(kReported, reported);
  EXPECT_TRUE(ReportedError(reported.diag.Diagnostics(), kTaskEnableInFunction,
                            BodyLine(c), "13.4"))
      << kReported;
  const std::string kAccepted =
      WithFunction(c, {"fork " + c.enable + " join_none", c.call});
  ElabFixture accepted;
  ElaborateSrc(kAccepted, accepted);
  EXPECT_FALSE(accepted.diag.HasErrors()) << kAccepted;
}

struct OutputCall {
  std::string src;
  std::string call;
  std::string_view report;
};

std::string InputOnlyTwin(std::string src) {
  constexpr std::pair<std::string_view, std::string_view> kEdit = {
      "output int o); o = 1; return 1;", "int o); return o;"};
  for (size_t at = src.find(kEdit.first); at != std::string::npos;
       at = src.find(kEdit.first, at + kEdit.second.size())) {
    src.replace(at, kEdit.first.size(), kEdit.second);
  }
  return src;
}

void ExpectOutputCallReportedBesideInputOnlyTwin(const OutputCall& c) {
  ElabFixture reported;
  ElaborateSrc(c.src, reported);
  EXPECT_TRUE(ReportedError(reported.diag.Diagnostics(), c.report,
                            LineHolding(c.src, c.call), "13.4"))
      << c.src;
  const std::string kTwin = InputOnlyTwin(c.src);
  ElabFixture accepted;
  ElaborateSrc(kTwin, accepted);
  EXPECT_FALSE(accepted.diag.HasErrors()) << kTwin;
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAPackageOrClassScopeIsReported) {
  const std::vector<Enable> kCases = {
      {"package pk;\n" + ClassK() + "  K h;\nendpackage\nmodule m;\n",
       "endmodule\n", "pk::h.t();", "pk::h.g();"},
      {ClassK() + "class C;\n  static K h;\nendclass\nmodule m;\n",
       "endmodule\n", "C::h.t();", "C::h.g();"},
      {"package pk;\nclass C;\n  static task t; endtask\n"
       "  static function void g(); endfunction\nendclass\nendpackage\n"
       "module m;\n",
       "endmodule\n", "pk::C::t();", "pk::C::g();"},
      {"package pk;\n" + ClassK() +
           "class C;\n  static K h;\nendclass\nendpackage\nmodule m;\n",
       "endmodule\n", "pk::C::h.t();", "pk::C::h.g();"},
      {"class C;\nclass D;\n  static task t; endtask\n"
       "  static function void g(); endfunction\nendclass\nendclass\n"
       "module m;\n",
       "endmodule\n", "C::D::t();", "C::D::g();"},
      {"class A;\n  class E;\n  endclass\n  class B;\n    class Cc;\n"
       "      static task t; endtask\n"
       "      static function void g(); endfunction\n    endclass\n"
       "  endclass\nendclass\nmodule m;\n",
       "endmodule\n", "A::B::Cc::t();", "A::B::Cc::g();"},
      {"package pk;\nclass P #(int W = 1);\n  static task t; endtask\n"
       "  static function void g(); endfunction\nendclass\nendpackage\n"
       "module m;\n",
       "endmodule\n", "pk::P#(8)::t();", "pk::P#(8)::g();"},
      {"package pk;\n  mailbox mb = new;\nendpackage\nmodule m;\n  int v;\n",
       "endmodule\n", "pk::mb.put(v);", "void'(pk::mb.try_put(v));"},
      {"class C;\n  static semaphore s = new;\nendclass\nmodule m;\n",
       "endmodule\n", "C::s.get();", "void'(C::s.try_get());"}};
  for (const Enable& c : kCases) ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughAPackageOrClassScopeIsReported) {
  const std::string kStaticF =
      "  static function int f(output int o); o = 1; return 1; endfunction\n";
  const std::vector<OutputCall> kCases = {
      {"package pk;\n" + ClassKOut() +
           "  K h;\nendpackage\nmodule m;\n  int y, z;\n"
           "  initial @(pk::h.f(y)) z = 1;\nendmodule\n",
       "pk::h.f(y)", kOutputInEventExpression},
      {ClassKOut() +
           "class C;\n  static K h;\nendclass\nmodule m;\n  int y, z;\n"
           "  initial @(C::h.f(y)) z = 1;\nendmodule\n",
       "C::h.f(y)", kOutputInEventExpression},
      {"package pk;\n" + ClassKOut() +
           "class C;\n  static K h;\nendclass\nendpackage\nmodule m;\n"
           "  int y, z;\n  initial @(pk::C::h.f(y)) z = 1;\nendmodule\n",
       "pk::C::h.f(y)", kOutputInEventExpression},
      {"package pk;\nclass C;\n" + kStaticF +
           "endclass\nendpackage\nmodule m;\n  int y, z;\n"
           "  assign z = pk::C::f(y);\nendmodule\n",
       "pk::C::f(y)", kOutputInContinuousAssignment},
      {"class C;\nclass D;\n" + kStaticF +
           "endclass\nendclass\nmodule m;\n  int y, z;\n"
           "  assign z = C::D::f(y);\nendmodule\n",
       "C::D::f(y)", kOutputInContinuousAssignment}};
  for (const OutputCall& c : kCases) {
    ExpectOutputCallReportedBesideInputOnlyTwin(c);
  }
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAVariableOrGenerateBlockOfAnotherScopeIsReported) {
  const std::string kGenSubroutines =
      "    task t; endtask\n    function void w(); endfunction\n";
  const std::string kChildWithK =
      ClassK() + "module c;\n  K h;\nendmodule\nmodule m;\n  c u1();\n";
  const std::vector<Enable> kCases = {
      {kChildWithK, "endmodule\n", "u1.h.t();", "u1.h.g();"},
      {kChildWithK, "endmodule\n", "$root.m.u1.h.t();", "$root.m.u1.h.g();"},
      {ClassK() + "interface i;\n  K h;\nendinterface\nmodule n(i b);\n",
       "endmodule\nmodule m;\n  i u();\n  n k(u);\nendmodule\n", "b.h.t();",
       "b.h.g();"},
      {ClassK() + "interface i;\n  K h;\nendinterface\nmodule m;\n  i u();\n"
                  "  virtual i vi;\n",
       "endmodule\n", "vi.h.t();", "vi.h.g();"},
      {"module m;\n  if (1) begin : g\n" + kGenSubroutines + "  end\n",
       "endmodule\n", "g.t();", "g.w();"},
      {"module m;\n  if (0) begin : a\n  end else begin : g\n" +
           kGenSubroutines + "  end\n",
       "endmodule\n", "g.t();", "g.w();"},
      {"module m;\n  case (1)\n  0: begin : a\n  end\n  1: begin : g\n" +
           kGenSubroutines + "  end\n  endcase\n",
       "endmodule\n", "g.t();", "g.w();"},
      {"module m;\n  if (1) if (1) begin : g\n" + kGenSubroutines + "  end\n",
       "endmodule\n", "g.t();", "g.w();"},
      {"module m;\n  for (genvar k = 0; k < 2; k++) begin : g\n" +
           kGenSubroutines + "  end\n",
       "endmodule\n", "g[1].t();", "g[1].w();"},
      {"module c;\n  if (1) begin : g\n" + kGenSubroutines +
           "  end\nendmodule\nmodule m;\n  c u1();\n",
       "endmodule\n", "u1.g.t();", "u1.g.w();"},
      {ClassK() + "module m;\n  if (1) begin : e\n  end\n"
                  "  if (1) begin : g\n    K h;\n  end\n",
       "endmodule\n", "g.h.t();", "g.h.g();"},
      {"module c;\n  mailbox mb = new;\nendmodule\nmodule m;\n  c u1();\n"
       "  int v;\n",
       "endmodule\n", "u1.mb.put(v);", "void'(u1.mb.try_put(v));"},
      {"interface i;\n  semaphore s;\nendinterface\nmodule n(i b);\n",
       "endmodule\nmodule m;\n  i u();\n  n k(u);\nendmodule\n", "b.s.get();",
       "void'(b.s.try_get());"}};
  for (const Enable& c : kCases) ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughAnotherScopeIsReported) {
  const std::string kGenF =
      "    function int f(output int o); o = 1; return 1; endfunction\n";
  const std::vector<OutputCall> kCases = {
      {ClassKOut() + "module c;\n  K h;\nendmodule\nmodule m;\n  c u1();\n"
                     "  int y, z;\n  initial @(u1.h.f(y)) z = 1;\nendmodule\n",
       "u1.h.f(y)", kOutputInEventExpression},
      {"module m;\n  int y, z;\n  if (1) begin : g\n" + kGenF +
           "  end\n  assign z = g.f(y);\nendmodule\n",
       "g.f(y)", kOutputInContinuousAssignment},
      {"module m;\n  int y, z;\n"
       "  for (genvar k = 0; k < 2; k++) begin : g\n" +
           kGenF + "  end\n  assign z = g[1].f(y);\nendmodule\n",
       "g[1].f(y)", kOutputInContinuousAssignment},
      {"module c;\n  if (1) begin : g\n" + kGenF +
           "  end\nendmodule\nmodule m;\n  c u1();\n  int y, z;\n"
           "  assign z = u1.g.f(y);\nendmodule\n",
       "u1.g.f(y)", kOutputInContinuousAssignment}};
  for (const OutputCall& c : kCases) {
    ExpectOutputCallReportedBesideInputOnlyTwin(c);
  }
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAnArrayElementIsReported) {
  const std::vector<Enable> kCases = {
      {ClassK() + "module m;\n  K hs[2];\n", "endmodule\n", "hs[0].t();",
       "hs[0].g();"},
      {ClassK() + "module m;\n  K q[$];\n", "endmodule\n", "q[0].t();",
       "q[0].g();"},
      {ClassK() + "module m;\n  K d[];\n", "endmodule\n", "d[0].t();",
       "d[0].g();"},
      {ClassK() + "module m;\n  K aa[int];\n", "endmodule\n", "aa[1].t();",
       "aa[1].g();"},
      {ClassK() + "module m;\n  K hs[2][2];\n", "endmodule\n", "hs[0][1].t();",
       "hs[0][1].g();"},
      {ClassK() + "typedef K KA[2];\nmodule m;\n  KA hs;\n", "endmodule\n",
       "hs[0].t();", "hs[0].g();"},
      {ClassK() + "class C;\n  K ps[2];\nendclass\nmodule m;\n  C c;\n",
       "endmodule\n", "c.ps[0].t();", "c.ps[0].g();"},
      {"module c;\n  task t; endtask\n  function void g(); endfunction\n"
       "endmodule\nmodule m;\n  c u[2]();\n",
       "endmodule\n", "u[0].t();", "u[0].g();"},
      {"interface i;\n  task t; endtask\n  function void g(); endfunction\n"
       "endinterface\nmodule m;\n  i u();\n  virtual i vis[2];\n",
       "endmodule\n", "vis[0].t();", "vis[0].g();"},
      {"module m;\n  mailbox mbs[2];\n  int v;\n", "endmodule\n",
       "mbs[0].put(v);", "void'(mbs[0].try_put(v));"},
      {"module m;\n  semaphore ss[2];\n", "endmodule\n", "ss[1].get();",
       "void'(ss[1].try_get());"}};
  for (const Enable& c : kCases) ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughAnArrayElementIsReported) {
  const std::vector<OutputCall> kCases = {
      {ClassKOut() + "module m;\n  K hs[2];\n  int y, z;\n"
                     "  initial @(hs[0].f(y)) z = 1;\nendmodule\n",
       "hs[0].f(y)", kOutputInEventExpression},
      {"module c;\n"
       "  function int f(output int o); o = 1; return 1; endfunction\n"
       "endmodule\nmodule m;\n  c u[2]();\n  int y, z;\n"
       "  assign z = u[0].f(y);\nendmodule\n",
       "u[0].f(y)", kOutputInContinuousAssignment}};
  for (const OutputCall& c : kCases) {
    ExpectOutputCallReportedBesideInputOnlyTwin(c);
  }
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAnOperatorExpressionReceiverIsReported) {
  const std::vector<Enable> kCases = {
      {ClassK() + "module m;\n  K h1;\n  K h2;\n  bit c;\n", "endmodule\n",
       "(c ? h1 : h2).t();", "(c ? h1 : h2).g();"},
      {ClassK() + "module m;\n  K h;\n  bit c;\n", "endmodule\n",
       "(c ? null : h).t();", "(c ? null : h).g();"},
      {ClassK() + "module m;\n  K h1;\n  K h2;\n", "endmodule\n",
       "((h1 = h2)).t();", "((h1 = h2)).g();"},
      {"module m;\n  mailbox m1;\n  mailbox m2;\n  bit c;\n  int v;\n",
       "endmodule\n", "(c ? m1 : m2).put(v);",
       "void'((c ? m1 : m2).try_put(v));"},
      {"module m;\n  semaphore s1;\n  semaphore s2;\n  bit c;\n", "endmodule\n",
       "(c ? s1 : s2).get();", "void'((c ? s1 : s2).try_get());"}};
  for (const Enable& c : kCases) ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughAnOperatorExpressionReceiverIsReported) {
  ExpectOutputCallReportedBesideInputOnlyTwin(
      {ClassKOut() + "module m;\n  K h1;\n  K h2;\n  bit c;\n  int y, z;\n"
                     "  initial @((c ? h1 : h2).f(y)) z = 1;\nendmodule\n",
       "(c ? h1 : h2).f(y)", kOutputInEventExpression});
}

TEST(FunctionTaskEnableElaboration,
     ACoverageOrStringMethodIsAcceptedWhereATaskEnableIsReported) {
  const std::string kCovergroup =
      "covergroup cg with function sample(bit a);\n  cp : coverpoint a;\n"
      "endgroup\n";
  const std::vector<Enable> kCases = {
      {"package pk;\nclass C;\n  static task t; endtask\nendclass\n" +
           kCovergroup + "endpackage\nmodule m;\n",
       "endmodule\n", "pk::C::t();", "void'(pk::cg::get_coverage());"},
      {"class C;\nclass D;\n  static task t; endtask\nendclass\nendclass\n"
       "module m;\n" +
           kCovergroup,
       "endmodule\n", "C::D::t();", "void'(cg::cp::get_coverage());"},
      {ClassK() + "class C;\n  K p;\nendclass\nmodule m;\n  C h;\n" +
           kCovergroup + "  cg cv = new;\n",
       "endmodule\n", "h.p.t();", "void'(cv.cp.get_inst_coverage());"},
      {ClassK() + "module m;\n  int n;\n"
                  "  function K get(); return null; endfunction\n",
       "endmodule\n", "get().t();", "void'($sformatf(\"%0d\", n).len());"}};
  for (const Enable& c : kCases) ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionTaskEnableElaboration, ATaskReachedByAnUpwardNameIsReported) {
  const std::string kParentSubroutines =
      "  task t; endtask\n  function void g(); endfunction\n";
  const std::string kUnderM =
      "endmodule\nmodule m;\n" + kParentSubroutines + "  c u1();\nendmodule\n";
  const std::vector<Enable> kCases = {
      {"module c;\n", kUnderM, "t();", "g();"},
      {"module c;\n",
       "endmodule\nmodule b;\n  c u2();\nendmodule\nmodule m;\n" +
           kParentSubroutines + "  b u1();\nendmodule\n",
       "t();", "g();"},
      {"module c;\n", kUnderM, "m.t();", "m.g();"},
      {"module m;\n" + kParentSubroutines, "endmodule\n", "m.t();", "m.g();"},
      {"module c;\n",
       "endmodule\nmodule m;\n  if (1) begin : b\n    task t; endtask\n"
       "    function void g(); endfunction\n    c u1();\n  end\nendmodule\n",
       "t();", "g();"},
      {"module c;\n",
       "endmodule\nmodule b;\n" + kParentSubroutines +
           "  c u2();\nendmodule\nmodule m;\n  b u1();\nendmodule\n",
       "u1.t();", "u1.g();"},
      {"module c;\n",
       "endmodule\nmodule d;\n" + kParentSubroutines +
           "endmodule\nmodule m;\n  c u1();\n  d u2();\nendmodule\n",
       "u2.t();", "u2.g();"},
      {ClassK() + "module c;\n",
       "endmodule\nmodule m;\n  K h;\n  c u1();\nendmodule\n", "m.h.t();",
       "m.h.g();"},
      {"module c;\n  int v;\n",
       "endmodule\nmodule m;\n  mailbox mb = new;\n  c u1();\nendmodule\n",
       "m.mb.put(v);", "void'(m.mb.try_put(v));"}};
  for (const Enable& c : kCases) ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionTaskEnableElaboration,
     AUnitFunctionOutranksATaskOfItsNameInAnEnclosingModule) {
  ElabFixture f;
  ElaborateSrc(
      "function void t(); endfunction\n"
      "module c;\n"
      "  function void f(); t(); endfunction\n"
      "endmodule\n"
      "module m;\n"
      "  task t; endtask\n"
      "  c u1();\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionReachedByAnUpwardNameIsReported) {
  const std::string kParentF =
      "endmodule\nmodule m;\n"
      "  function int f(output int o); o = 1; return 1; endfunction\n"
      "  c u1();\nendmodule\n";
  const std::vector<OutputCall> kCases = {
      {"module c;\n  int y, z;\n  assign z = m.f(y);\n" + kParentF, "m.f(y)",
       kOutputInContinuousAssignment},
      {"module c;\n  int y, z;\n  assign z = f(y);\n" + kParentF, "f(y)",
       kOutputInContinuousAssignment}};
  for (const OutputCall& c : kCases) {
    ExpectOutputCallReportedBesideInputOnlyTwin(c);
  }
}

TEST(FunctionTaskEnableElaboration,
     ATaskEnabledThroughAHandleTypedInItsDeclaringScopeIsReported) {
  const std::vector<Enable> kCases = {
      {"package pk;\n  class K2;\n    task t; endtask\n"
       "    function void g(); endfunction\n  endclass\n"
       "  typedef K2 KT2;\n  class K;\n    KT2 p;\n  endclass\nendpackage\n"
       "module m;\n  pk::K h;\n",
       "endmodule\n", "h.p.t();", "h.p.g();"},
      {ClassK() + "class C;\n  typedef K KT;\n  KT p;\nendclass\nmodule m;\n"
                  "  C c;\n",
       "endmodule\n", "c.p.t();", "c.p.g();"},
      {ClassK() + "typedef K KT;\nKT h;\nmodule m;\n  typedef int KT;\n",
       "endmodule\n", "$unit::h.t();", "$unit::h.g();"},
      {ClassK() + "module m;\n  typedef K KT;\n  KT h;\n  class C;\n"
                  "  typedef int KT;\n",
       "  endclass\nendmodule\n", "h.t();", "h.g();"},
      {"package pk;\n" + ClassK() +
           "  typedef K KT;\n  KT h;\nendpackage\nmodule m;\n"
           "  typedef int KT;\n",
       "endmodule\n", "pk::h.t();", "pk::h.g();"},
      {ClassK() +
           "class C;\n  typedef K KT;\n  static KT h;\nendclass\nmodule m;\n"
           "  typedef int KT;\n",
       "endmodule\n", "C::h.t();", "C::h.g();"},
      {ClassK() + "class C;\n  typedef K KT;\n  class D;\n    static KT h;\n"
                  "  endclass\nendclass\nmodule m;\n  typedef int KT;\n",
       "endmodule\n", "C::D::h.t();", "C::D::h.g();"},
      {"class C;\n  class D;\n    task t; endtask\n"
       "    function void g(); endfunction\n  endclass\n  D h;\n",
       "endclass\nmodule m;\nendmodule\n", "h.t();", "h.g();"},
      {ClassK() + "module c;\n  typedef K KT;\n  KT h;\nendmodule\nmodule m;\n"
                  "  typedef int KT;\n  c u1();\n",
       "endmodule\n", "u1.h.t();", "u1.h.g();"},
      {"package pk;\n" + ClassK() +
           "  typedef K KT;\n  function KT get(); return null; endfunction\n"
           "endpackage\nmodule m;\n",
       "endmodule\n", "pk::get().t();", "pk::get().g();"},
      {"package pk;\n" + ClassK() +
           "  typedef K KT;\n  class B;\n    KT p;\n  endclass\nendpackage\n"
           "class D extends pk::B;\n  typedef int KT;\n",
       "endclass\nmodule m;\nendmodule\n", "p.t();", "p.g();"}};
  for (const Enable& c : kCases) ExpectEnableReportedBesideAcceptedTwins(c);
}

TEST(FunctionRestrictedCallElaboration,
     AnOutputFunctionCalledThroughAHandleTypedInItsDeclaringScopeIsReported) {
  const std::vector<OutputCall> kCases = {
      {"package pk;\n  class K2;\n"
       "    function int f(output int o); o = 1; return 1; endfunction\n"
       "  endclass\n  typedef K2 KT2;\n  class K;\n    KT2 p;\n  endclass\n"
       "endpackage\nmodule m;\n  pk::K h;\n  int y, z;\n"
       "  initial @(h.p.f(y)) z = 1;\nendmodule\n",
       "h.p.f(y)", kOutputInEventExpression},
      {ClassKOut() +
           "class C;\n  typedef K KT;\n  KT p;\nendclass\nmodule m;\n"
           "  C c;\n  int y, z;\n  initial @(c.p.f(y)) z = 1;\nendmodule\n",
       "c.p.f(y)", kOutputInEventExpression},
      {ClassKOut() +
           "typedef K KT;\nKT h;\nmodule m;\n  typedef int KT;\n  int y, z;\n"
           "  initial @($unit::h.f(y)) z = 1;\nendmodule\n",
       "$unit::h.f(y)", kOutputInEventExpression},
      {ClassKOut() +
           "module m;\n  typedef K KT;\n  KT h;\n  int y, z;\n  class C;\n"
           "  typedef int KT;\n  task t2(); @(h.f(y)) z = 1; endtask\n"
           "  endclass\nendmodule\n",
       "h.f(y)", kOutputInEventExpression},
      {"package pk;\n" + ClassKOut() +
           "  typedef K KT;\n  function KT get(); return null; endfunction\n"
           "endpackage\nmodule m;\n  int y, z;\n"
           "  initial @(pk::get().f(y)) z = 1;\nendmodule\n",
       "pk::get().f(y)", kOutputInEventExpression}};
  for (const OutputCall& c : kCases) {
    ExpectOutputCallReportedBesideInputOnlyTwin(c);
  }
}

}  // namespace
