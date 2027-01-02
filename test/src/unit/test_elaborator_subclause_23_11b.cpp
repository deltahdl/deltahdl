#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(BindVisibility, ImportedNamesOfTheTargetAreSeen) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  int q = 1;\n"
      "  int z = 2;\n"
      "  int e = 3;\n"
      "endpackage\n"
      "module mon(input var int v);\n"
      "endmodule\n"
      "module cpu;\n"
      "  import p::*;\n"
      "  import p::e;\n"
      "  int a;\n"
      "  initial a = q;\n"
      "endmodule\n"
      "module top;\n"
      "  cpu c();\n"
      "endmodule\n"
      "bind cpu mon r1(q);\n"
      "bind cpu mon r2(z);\n"
      "bind cpu mon r3(e);\n",
      f, "top");
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "undeclared signal 'q'", 17,
                             "23.11"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undeclared signal 'z'", 18,
                            "23.11"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "undeclared signal 'e'", 19,
                             "23.11"));
}

std::vector<std::string_view> NetsOf(const RtlirDesign* design,
                                     std::string_view module) {
  std::vector<std::string_view> names;
  for (const RtlirNet& net : design->all_modules.at(module)->nets)
    names.push_back(net.name);
  return names;
}

TEST(BindVisibility, AnOrderedNameNothingDeclaresIsAnImplicitNetOfTheTarget) {
  ElabFixture f;
  const RtlirDesign* design = ElaborateSrc(
      "module mon(input var int v);\n"
      "endmodule\n"
      "module pair(input var int v, input var int w);\n"
      "endmodule\n"
      "module cpu;\n"
      "  int a;\n"
      "endmodule\n"
      "module top;\n"
      "  cpu c();\n"
      "endmodule\n"
      "bind cpu mon r(g);\n"
      "bind cpu pair s(a, h);\n",
      f, "top");
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_EQ(NetsOf(design, "cpu"), (std::vector<std::string_view>{"g", "h"}));
}

TEST(BindVisibility, ANameOfTheTargetThatIsNoSignalIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module probe (input var int a);
endmodule
module leaf;
endmodule
module cpu;
  typedef int ty;
  class cl;
  endclass
  leaf inst ();
  if (1) begin : blk
    wire w;
  end
  genvar gv;
endmodule
bind cpu probe p1 (.a(ty));
bind cpu probe p2 (.a(cl));
bind cpu probe p3 (.a(inst));
bind cpu probe p4 (.a(blk));
bind cpu probe p5 (gv);
)",
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 5U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "references undeclared signal 'ty'", 15, "23.11"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "references undeclared signal 'cl'", 16, "23.11"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "references undeclared signal 'inst'", 17,
                            "23.11"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "references undeclared signal 'blk'", 18, "23.11"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "references undeclared signal 'gv'", 19, "23.11"));
}

TEST(BindVisibility, AFunctionOrASequenceOfTheTargetIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module probe (input var int a);
endmodule
module cpu;
  function int fn();
    return 5;
  endfunction
  sequence sq;
    1;
  endsequence
endmodule
bind cpu probe p1 (.a(fn));
bind cpu probe p2 (.a(sq));
)",
               f);
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "references undeclared signal 'fn'", 11, "23.11"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "references undeclared signal 'sq'", 12, "23.11"));
}

TEST(BindVisibility, AnEventOrAVoidFunctionIsReportedAsForAnInstance) {
  const char* const kDesign = R"(module probe (input var int a);
endmodule
module cpu;
  event ev;
  function void vf();
  endfunction
endmodule
module m;
  event ev; function void vf(); endfunction
  probe p1 (.a(ev));
  probe p2 (.a(vf));
endmodule
bind cpu probe p1 (.a(ev));
bind cpu probe p2 (.a(vf));
)";
  const char* const kEvent =
      "port connection type is not assignment compatible with port 'a'";
  const char* const kVoid = "void function 'vf' used as expression operand";
  const struct {
    const char* top;
    const char* message;
    uint32_t line;
    const char* rule;
  } kReports[] = {{"m", kEvent, 10, "23.3.3"},
                  {"m", kVoid, 11, "13.4.1"},
                  {"cpu", kEvent, 13, "23.3.3"},
                  {"cpu", kVoid, 14, "13.4.1"}};
  for (const auto& report : kReports) {
    ElabFixture f;
    ElaborateSrc(kDesign, f, report.top);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), report.message, report.line,
                              report.rule))
        << report.line;
  }
}

TEST(BindVisibility, AnImplicitNameTheBindCannotSeeIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(package p;
  logic k = 1;
endpackage
module m(input logic k);
endmodule
module n(input logic g);
endmodule
module t;
  import p::*;
endmodule
logic g = 1;
bind t m u(.k);
bind t n v(.g);
)",
               f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 2U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "implicit named port connection '.k' requires "
                            "signal 'k' to be declared",
                            12, "23.3.2.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "implicit named port connection '.g' requires "
                            "signal 'g' to be declared",
                            13, "23.3.2.3"));
}

TEST(BindVisibility, ABoundInstancesParameterIsNoConstantOutsideIt) {
  ElabFixture f;
  ElaborateSrc(
      "package pk;\n"
      "  parameter int PW = 3;\n"
      "endpackage\n"
      "module mon #(parameter int W = 4) ();\n"
      "endmodule\n"
      "module cpu;\n"
      "  mon #(.W(2)) q();\n"
      "endmodule\n"
      "module top;\n"
      "  cpu c();\n"
      "  cpu d[1:0]();\n"
      "  logic [c.r.W-1:0] v;\n"
      "  logic [1:0][c.r.W:0] w;\n"
      "  logic [c.q.W:0] q_w;\n"
      "  logic [pk::PW:0] ok;\n"
      "  logic [c.nosuch.W:0] none_w;\n"
      "endmodule\n"
      "bind cpu mon #(.W(8)) r();\n",
      f, "top");
  const char* message = "a parameter of an instance a bind made is reached";
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 12, "23.11"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 13, "23.11"));
  for (uint32_t line : {14u, 15u, 16u}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), message, line, "23.11"))
        << line;
  }
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the range of 'q_w' contains a hierarchical "
                            "reference, which is no constant expression",
                            14, "11.2.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the range of 'none_w' contains a hierarchical "
                            "reference, which is no constant expression",
                            16, "11.2.1"));
}

int BoundInElement(const RtlirDesign* design, std::string_view elem,
                   std::string_view bound) {
  int count = 0;
  for (const auto& ch : design->top_modules[0]->children) {
    if (ch.inst_name != elem || ch.resolved == nullptr) continue;
    for (const auto& gch : ch.resolved->children) {
      if (gch.inst_name == bound) ++count;
    }
  }
  return count;
}

constexpr const char* kArrayOfLeaf =
    "module chk; endmodule\n"
    "module leaf; endmodule\n"
    "module top;\n"
    "  leaf u[0:1] ();\n"
    "endmodule\n";

TEST(BindDirective, ABindIntoOneArrayElementBindsThereAlone) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      std::string(kArrayOfLeaf) + "bind top.u[1] chk c1();\n", f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(BoundInElement(design, "u[1]", "c1"), 1);
  EXPECT_EQ(BoundInElement(design, "u[0]", "c1"), 0);
}

TEST(BindDirective, AnInstanceListEntryNamingOneArrayElementBindsThereAlone) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      std::string(kArrayOfLeaf) + "bind leaf : top.u[1] chk c3();\n", f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(BoundInElement(design, "u[1]", "c3"), 1);
  EXPECT_EQ(BoundInElement(design, "u[0]", "c3"), 0);
}

TEST(BindDirective, AScopeBindReachesEveryArrayElement) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      std::string(kArrayOfLeaf) + "bind leaf chk c4();\n", f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(BoundInElement(design, "u[1]", "c4"), 1);
  EXPECT_EQ(BoundInElement(design, "u[0]", "c4"), 1);
}

TEST(BindDirective, AScopeBindAndAnElementBindTogether) {
  ElabFixture f;
  auto* design = ElaborateSrc(std::string(kArrayOfLeaf) +
                                  "bind leaf chk c4();\n"
                                  "bind top.u[1] chk c1();\n",
                              f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(BoundInElement(design, "u[1]", "c4"), 1);
  EXPECT_EQ(BoundInElement(design, "u[0]", "c4"), 1);
  EXPECT_EQ(BoundInElement(design, "u[1]", "c1"), 1);
  EXPECT_EQ(BoundInElement(design, "u[0]", "c1"), 0);
}

int BoundAnywhere(const RtlirDesign* design, std::string_view bound) {
  std::vector<const RtlirModule*> pending{design->top_modules[0]};
  int count = 0;
  while (!pending.empty()) {
    const RtlirModule* mod = pending.back();
    pending.pop_back();
    for (const auto& ch : mod->children) {
      if (ch.inst_name == bound) ++count;
      pending.push_back(ch.resolved);
    }
  }
  return count;
}

TEST(BindDirective, ATargetInstanceIsNoLikeNamedInstanceOfAnotherScope) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module chk; endmodule\n"
      "module leaf; endmodule\n"
      "module mid;\n"
      "  leaf u();\n"
      "endmodule\n"
      "module top;\n"
      "  leaf u();\n"
      "  mid m();\n"
      "  if (1) begin : g\n"
      "    leaf u();\n"
      "  end\n"
      "  bind u chk c();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(BoundInElement(design, "u", "c"), 1);
  EXPECT_EQ(BoundAnywhere(design, "c"), 1);
}

TEST(BindDirective, ARootedTargetInstanceIsAFullPath) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module chk; endmodule\n"
      "module leaf; endmodule\n"
      "module inner;\n"
      "  leaf v();\n"
      "endmodule\n"
      "module top;\n"
      "  leaf v();\n"
      "  inner top();\n"
      "  bind $root.top.v chk c();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(BoundInElement(design, "v", "c"), 1);
  EXPECT_EQ(BoundAnywhere(design, "c"), 1);
}

TEST(BindDirective, ATargetSelectReadsAParameterOfTheDirectivesModule) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module chk; endmodule\n"
      "module leaf; endmodule\n"
      "module holder #(parameter int K = 1);\n"
      "  bind top.u[K] chk c();\n"
      "endmodule\n"
      "module top;\n"
      "  holder h();\n"
      "  leaf u[0:1] ();\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  EXPECT_EQ(BoundInElement(design, "u[1]", "c"), 1);
  EXPECT_EQ(BoundInElement(design, "u[0]", "c"), 0);
}

TEST(BindDirective, AnInstanceOfAnUnknownModuleStopsNoBind) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module mon #(parameter int W = 4) ();\n"
      "endmodule\n"
      "module cpu; endmodule\n"
      "module holder;\n"
      "  bind top.c mon r();\n"
      "endmodule\n"
      "module top;\n"
      "  holder h();\n"
      "  cpu c();\n"
      "  nosuch n();\n"
      "  logic [n.r.W:0] v;\n"
      "endmodule\n",
      f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "unknown module 'nosuch'", 10,
                            "23.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "the range of 'v' contains a hierarchical "
                            "reference, which is no constant expression",
                            11, "11.2.1"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(),
                             "a parameter of an instance a bind made is "
                             "reached",
                             11, "23.11"));
  EXPECT_EQ(BoundInElement(design, "c", "r"), 1);
}

TEST(BindDirective, ATargetInsideABoundInstanceIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module other; endmodule\n"
      "module helper; endmodule\n"
      "module chk;\n"
      "  helper h();\n"
      "endmodule\n"
      "module leaf; endmodule\n"
      "module top;\n"
      "  leaf u();\n"
      "endmodule\n"
      "bind leaf chk c();\n"
      "bind helper other o();\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bind target shall not be a scope created by a "
                            "bind",
                            11, "23.11"));
}

TEST(BindDirective, ABindOfAnUnknownModuleIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module cpu; endmodule\n"
      "interface ifc; endinterface\n"
      "module top;\n"
      "  cpu c();\n"
      "  ifc i();\n"
      "endmodule\n"
      "bind cpu nosuch p();\n"
      "bind ifc missing q();\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bind refers to unknown module 'nosuch'", 7,
                            "23.3.2"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "bind refers to unknown module 'missing'", 8,
                            "23.3.2"));
}

TEST(BindDirective, ANameABindGivesAnotherInstanceIsUnresolved) {
  ElabFixture f;
  ElaborateSrc(
      "module m2; int pass = 7; endmodule\n"
      "module sub; endmodule\n"
      "module other; endmodule\n"
      "bind sub: top.s1 m2 c();\n"
      "bind other m2 d();\n"
      "module top;\n"
      "  sub s1();\n"
      "  sub s2();\n"
      "  other o();\n"
      "  bind s2 m2 g();\n"
      "  int w, x, y, z;\n"
      "  initial begin\n"
      "    w = s1.c.pass;\n"
      "    x = s2.g.pass;\n"
      "    y = s2.c.pass;\n"
      "    z = s1.d.pass;\n"
      "  end\n"
      "endmodule\n",
      f, "top");
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "'s1.c' is unresolved", 13, "23.6"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), "'s2.g' is unresolved", 14, "23.6"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference 's2.c' is unresolved: 'c' "
                            "is not declared in module 'sub'",
                            15, "23.6"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "hierarchical reference 's1.d' is unresolved: 'd' "
                            "is not declared in module 'sub'",
                            16, "23.6"));
}

TEST(BindVisibility, ANameAContinuousAssignmentImportedIsSeen) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  int q = 1;\n"
      "  int s;\n"
      "  int z = 2;\n"
      "endpackage\n"
      "module mon(input var int v);\n"
      "endmodule\n"
      "module cpu;\n"
      "  import p::*;\n"
      "  int a;\n"
      "  assign a = q;\n"
      "  assign s = a;\n"
      "endmodule\n"
      "module top;\n"
      "  cpu c();\n"
      "endmodule\n"
      "bind cpu mon r1(q);\n"
      "bind cpu mon r2(s);\n"
      "bind cpu mon r3(z);\n",
      f, "top");
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "undeclared signal 'q'", 17,
                             "23.11"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "undeclared signal 's'", 18,
                             "23.11"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "undeclared signal 'z'", 19,
                            "23.11"));
}

const RtlirModuleInst* BoundIntoCpu(const RtlirDesign* design,
                                    std::string_view name) {
  for (const auto& ch : design->all_modules.at("cpu")->children) {
    if (ch.inst_name == name) return &ch;
  }
  return nullptr;
}

std::string CpuWithBind(const std::string& bind) {
  return "module pair(input logic x, input logic y); endmodule\n"
         "module cpu;\n"
         "  wire a, w, b;\n"
         "endmodule\n"
         "module top;\n"
         "  cpu c();\n"
         "endmodule\n" +
         bind;
}

TEST(BindConnection, ABlankConnectionLeavesItsPortUnconnected) {
  ElabFixture f;
  auto* design = ElaborateSrc(CpuWithBind("bind cpu pair p(, w);\n"
                                          "bind cpu pair q(.y(w), .x());\n"),
                              f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  for (std::string_view name : {"p", "q"}) {
    const RtlirModuleInst* bound = BoundIntoCpu(design, name);
    ASSERT_NE(bound, nullptr) << name;
    ASSERT_EQ(bound->port_bindings.size(), 2u) << name;
    for (const auto& binding : bound->port_bindings) {
      EXPECT_EQ(binding.unconnected, binding.port_name == "x") << name;
      if (binding.port_name == "y") {
        ASSERT_NE(binding.connection, nullptr) << name;
        EXPECT_EQ(binding.connection->text, "w") << name;
      }
    }
  }
}

TEST(BindConnection, AConnectionNamingNoPortIsReported) {
  ElabFixture f;
  ElaborateSrc(CpuWithBind("bind cpu pair p(.x(a), .nope(b));\n"), f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "port 'nope' not found on module 'pair'", 8,
                            "23.3.2.2"));
}

TEST(BindConnection, AnOrderedConnectionPastTheLastPortIsReported) {
  ElabFixture f;
  auto* design =
      ElaborateSrc(CpuWithBind("bind cpu pair p(a, w, b);\n"), f, "top");
  ASSERT_NE(design, nullptr);
  EXPECT_TRUE(ReportedWarning(f.diag.Diagnostics(),
                              "too many ordered port connections for module "
                              "'pair' (expected 2, got 3)",
                              8, "23.3.2.1"));
  const RtlirModuleInst* bound = BoundIntoCpu(design, "p");
  ASSERT_NE(bound, nullptr);
  EXPECT_EQ(bound->port_bindings.size(), 2u);
}

struct BoundConnectionRule {
  const char* bound;
  const char* target;
  const char* refused;
  const char* accepted;
  const char* message;
  const char* subclause;
};

std::string DesignWithBind(const BoundConnectionRule& rule, const char* bind) {
  return std::string(rule.bound) + "\nmodule cpu; " + rule.target +
         " endmodule\nmodule top; cpu c[2](); endmodule\n" + bind;
}

void ExpectBoundRules(const std::vector<BoundConnectionRule>& rules) {
  for (const BoundConnectionRule& rule : rules) {
    ElabFixture refused;
    EXPECT_FALSE(ElabOk(DesignWithBind(rule, rule.refused), refused))
        << rule.target << rule.refused;
    EXPECT_TRUE(ReportedError(refused.diag.Diagnostics(), rule.message, 4,
                              rule.subclause))
        << rule.target << rule.refused;
    EXPECT_TRUE(ElabOk(DesignWithBind(rule, rule.accepted)))
        << rule.target << rule.accepted;
  }
}

TEST(BindConnection, EachRuleOfAnOrdinaryInstanceHolds) {
  ExpectBoundRules({
      {"module m(input wire x, input wire y); endmodule", "wire a, b;",
       "bind cpu m u(.x(a), .x(b), .y(b));", "bind cpu m u(.x(a), .y(a));",
       "port 'x' of module 'm' is connected more than once", "23.3.2.2"},
      {"module m(input wire x, input wire y); endmodule", "wire x;",
       "bind cpu m u(.*);", "bind cpu m u(.*, .y());",
       "implicit .* port connection finds no declaration of 'y'", "23.3.2.4"},
      {"module m(input logic [3:0] k); endmodule", "logic [7:0] k;",
       "bind cpu m u(.*);", "bind cpu m u(.k(k));",
       "implicit .* port connection '.k' requires equivalent data types",
       "23.3.2.4"},
      {"module m(input logic [3:0] k); endmodule", "logic [7:0] k;",
       "bind cpu m u(.k);", "bind cpu m u(.k(k[3:0]));",
       "implicit named port connection '.k' requires equivalent data types",
       "23.3.2.3"},
      {"module m(inout wand w); endmodule", "wor w;", "bind cpu m u(.*);",
       "bind cpu m u(.w(w));",
       "implicit .* port connection '.w' between dissimilar net types",
       "23.3.2.4"},
      {"module m(ref logic v); endmodule", "logic v;", "bind cpu m u();",
       "bind cpu m u(.v(v));", "ref port 'v' of module 'm' cannot be left",
       "23.3.3.2"},
      {"interface ifc; endinterface module m(ifc p); endmodule", "ifc p();",
       "bind cpu m u();", "bind cpu m u(.*);",
       "interface port 'p' of module 'm' cannot be left unconnected",
       "23.3.3.4"},
      {"module m(input logic x [2]); endmodule", "logic a [3]; logic b [2];",
       "bind cpu m u(.x(a));", "bind cpu m u(.x(b));",
       "unpacked array port 'x' dimension 0 has size 2", "23.3.3.5"},
      {"nettype real nt; module m(input nt x); endmodule", "nt x; wire y;",
       "bind cpu m u(.x(y));", "bind cpu m u(.*);",
       "port 'x' joins user-defined nettype 'nt'", "23.3.3"},
  });
}

TEST(BindConnection, AVariableTakesOneOutputAlone) {
  const char* const kDriver =
      "module m(output var logic o); assign o = 1; endmodule";
  const char* const kMessage = "variable 'o' driven by multiple outputs";
  ExpectBoundRules({
      {kDriver, "logic o, n;", "bind cpu m u(.o(o)); bind cpu m v(.o(o));",
       "bind cpu m u(.o(o)); bind cpu m v(.o(n));", kMessage, "23.3.3.2"},
      {kDriver, "logic o, n; m own(.o(o));", "bind cpu m u(.o(o));",
       "bind cpu m u(.o(n));", kMessage, "23.3.3.2"},
      {kDriver, "logic o, n; if (1) begin : g m own(.o(o)); end",
       "bind cpu m u(.o(o));", "bind cpu m u(.o(n));", kMessage, "23.3.3.2"},
      {kDriver, "logic o, n; m own(.o(o));", "bind top.c[1] m u(.o(o));",
       "bind top.c[1] m u(.o(n));", kMessage, "23.3.3.2"},
  });
}

void ExpectOneReport(const char* design, const char* message, uint32_t line,
                     const char* rule) {
  ElabFixture f;
  ElaborateSrc(design, f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), 1U) << design;
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, line, rule))
      << design;
}

TEST(BindConnection, AWildcardDoesNotReachIntoAGenerateBlock) {
  ExpectOneReport(R"(module m(input logic p);
  initial #1 $display("p=%b", p);
endmodule
module t;
  if (1) begin : g
    logic p = 1;
  end
endmodule
bind t m u(.*);
)",
                  "implicit .* port connection finds no declaration of 'p'", 9,
                  "23.3.2.4");
}

TEST(BindConnection, AnInoutTakesNoVariable) {
  ExpectOneReport(R"(module m(inout wire o);
endmodule
module t;
  logic o;
endmodule
bind t m u(.o(o));
)",
                  "variable 'o' cannot be connected to inout port 'o'", 6,
                  "23.3.3.3");
}

TEST(BindConnection, AVariableTheTargetAssignsTakesNoOutput) {
  ExpectOneReport(
      R"(module m(output var logic o);
  assign o = 1;
endmodule
module t;
  logic o;
  initial o = 0;
endmodule
bind t m u(.o(o));
)",
      "variable 'o' driven by output port has procedural assignments", 8,
      "6.5");
}

TEST(BindConnection, AnElementBindAndAScopeBindDriveOneVariableTwice) {
  ExpectOneReport(R"(module m(output var logic o);
  assign o = 1;
endmodule
module c;
  logic o;
endmodule
module t;
  c a[2]();
endmodule
bind t.a[1] m u(.o(o));
bind c m v(.o(o));
)",
                  "variable 'o' driven by multiple outputs", 11, "23.3.3.2");
}

TEST(BindConnection, DISABLED_AnArrayOfInterfacesOfAnotherSizeIsReported) {
  ExpectOneReport(R"(interface ifc;
  int a;
endinterface
module probe(ifc p[2]);
  initial begin
    p[0].a = 1;
    p[1].a = 2;
  end
  initial #1 $display("%0d %0d", p[0].a, p[1].a);
endmodule
module cpu;
endmodule
module t;
  cpu c();
  initial #2 $display("%0d %0d", c.p[0].a, c.p[1].a);
endmodule
bind cpu ifc p[3]();
bind cpu probe u(.*);
)",
                  "unpacked array port 'p' dimension 0 has size 2", 18,
                  "23.3.3.5");
  ExpectOneReport(R"(interface ifc;
  int a;
endinterface
module probe(ifc p[2]);
  initial begin
    p[0].a = 1;
    p[1].a = 2;
  end
  initial #1 $display("%0d %0d", p[0].a, p[1].a);
endmodule
module cpu;
endmodule
module t;
  cpu c();
  initial #2 $display("%0d %0d", c.p[0].a, c.p[1].a);
endmodule
bind cpu probe u(.*);
bind cpu ifc p[3]();
)",
                  "unpacked array port 'p' dimension 0 has size 2", 17,
                  "23.3.3.5");
}

TEST(WritersOfABoundInstance, ItsOutputPortsAreAmongThem) {
  ElabFixture f;
  ElaborateSrc(R"(module drv(output logic o);
  assign o = 1;
endmodule
module t;
  struct packed { logic a, b; } s;
  assign s.a = 0;
  assign s.b = 0;
  initial set();
  task set();
    #1;
    s.b = 1;
  endtask
endmodule
bind t drv d(.o(s.a));
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.a'", 14,
      "6.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "element 's.b' has both a continuous assignment "
                            "and a procedural assignment",
                            7, "10.3.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(WritersOfABoundInstance, OneInAnElementOfAnArrayIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module drv(output logic o);
  assign o = 1;
endmodule
module mid;
  struct packed { logic a, b; } s;
  assign s.a = 0;
endmodule
module t;
  mid m[1:0]();
endmodule
bind t.m[1] drv d(.o(s.a));
)",
               f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "multiple continuous assignments drive overlapping element 's.a'", 11,
      "6.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
