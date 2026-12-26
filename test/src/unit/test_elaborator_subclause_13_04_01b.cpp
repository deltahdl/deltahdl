#include <gtest/gtest.h>

#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_parentheses_marks.h"
#include "helpers_reported_error.h"
#include "helpers_std_object_paths.h"

using namespace delta;

namespace {

constexpr std::string_view kCallParentheses =
    "used as an implicit variable shall include its parentheses";

constexpr std::string_view kVoidOperand = "used as expression operand";

constexpr std::string_view kName = "{N}";

constexpr std::string_view kOperandForms[] = {
    "x = {N}^;",
    "x = {N}^ + 1;",
    "x = g({N}^);",
    "if ({N}^) x = 1;",
    "begin automatic int v = {N}^; end",
    "x = {N}^[0];",
    "x = {N}^.size();",
    "x = {N}^.nothing;"};

std::string OperandsOf(std::string_view name) {
  std::string uses;
  for (std::string_view form : kOperandForms) {
    std::string use(form);
    use.replace(use.find(kName), kName.size(), name);
    uses += "    " + use + "\n";
  }
  return uses;
}

std::string OperandsOf(std::initializer_list<std::string_view> names) {
  std::string uses;
  for (std::string_view name : names) uses += OperandsOf(name);
  return uses;
}

void ExpectEachMarkedOperandReported(const std::string& source) {
  ElabFixture f;
  ElaborateSrc(WithParenthesesAs(source, ""), f);
  const std::vector<uint32_t> kLines = LinesHolding(source, kParentheses);
  EXPECT_EQ(f.diag.ErrorCount(), kLines.size());
  for (uint32_t line : kLines) {
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), kVoidOperand, line, "13.4.1"))
        << line;
  }
}

TEST(FunctionReturnElaboration,
     AFunctionNamedWithoutItsParenthesesAsAnImplicitVariableIsReported) {
  ExpectEachMarkReported(
      "typedef int iq_t[$];\n"
      "typedef struct {int a;} st_t;\n"
      "function iq_t uq(); endfunction\n"
      "function st_t us(); endfunction\n"
      "class N;\n"
      "  int v;\n"
      "  N n;\n"
      "  function iq_t getq(); endfunction\n"
      "  function st_t gets(); endfunction\n"
      "  function N next(); return n; endfunction\n"
      "  static function iq_t sq(); endfunction\n"
      "  function void h();\n"
      "    int x;\n"
      "    x = getq^[0];\n"
      "    x = getq^.size();\n"
      "    x = gets^.a;\n"
      "  endfunction\n"
      "endclass\n"
      "class D extends N;\n"
      "  function void g();\n"
      "    int x;\n"
      "    x = this.getq^[0];\n"
      "    x = this.getq^.size();\n"
      "    x = this.gets^.a;\n"
      "    x = super.getq^[0];\n"
      "    x = super.getq^.size();\n"
      "    x = super.gets^.a;\n"
      "    x = N::sq^[0];\n"
      "    x = N::sq^.size();\n"
      "  endfunction\n"
      "endclass\n"
      "package p;\n"
      "  typedef int pq_t[$];\n"
      "  typedef struct {int a;} ps_t;\n"
      "  function pq_t pf(); endfunction\n"
      "  function ps_t ps(); endfunction\n"
      "  int pa = pf^[0];\n"
      "  int pb = pf^.size();\n"
      "  int pc = ps^.a;\n"
      "endpackage\n"
      "interface ifc;\n"
      "  function iq_t f(); endfunction\n"
      "  function st_t s(); endfunction\n"
      "  int x;\n"
      "  initial begin\n"
      "    x = f^[0];\n"
      "    x = f^.size();\n"
      "    x = s^.a;\n"
      "  end\n"
      "endinterface\n"
      "program prg;\n"
      "  function iq_t f(); endfunction\n"
      "  function st_t s(); endfunction\n"
      "  int x;\n"
      "  initial begin\n"
      "    x = f^[0];\n"
      "    x = f^.size();\n"
      "    x = s^.a;\n"
      "  end\n"
      "endprogram\n"
      "checker chk(logic clk);\n"
      "  function iq_t f(); endfunction\n"
      "  function st_t s(); endfunction\n"
      "  always_comb assert (f^[0]);\n"
      "  always_comb assert (f^.size());\n"
      "  always_comb assert (s^.a);\n"
      "endchecker\n"
      "module m(input logic clk);\n"
      "  function iq_t f(); endfunction\n"
      "  function st_t s(); endfunction\n"
      "  function N h(); endfunction\n"
      "  N o = new;\n"
      "  int x;\n"
      "  chk c(clk);\n"
      "  ifc i1();\n"
      "  prg p1();\n"
      "  if (1) begin : g\n"
      "    function iq_t gf(); endfunction\n"
      "    function st_t gs(); endfunction\n"
      "    initial begin\n"
      "      x = gf^[0];\n"
      "      x = gf^.size();\n"
      "      x = gs^.a;\n"
      "    end\n"
      "  end\n"
      "  initial begin\n"
      "    x = f^[0];\n"
      "    x = f^.size();\n"
      "    x = s^.a;\n"
      "    x = h^.v;\n"
      "    x = uq^[0];\n"
      "    x = uq^.size();\n"
      "    x = us^.a;\n"
      "    x = $unit::uq^[0];\n"
      "    x = p::pf^[0];\n"
      "    x = p::pf^.size();\n"
      "    x = p::ps^.a;\n"
      "    x = i1.f^[0];\n"
      "    x = i1.f^.size();\n"
      "    x = i1.s^.a;\n"
      "    x = o.getq^[0];\n"
      "    x = o.getq^.size();\n"
      "    x = o.gets^.a;\n"
      "    x = o.next^.v;\n"
      "    x = o.next^.getq().size();\n"
      "    x = o.next().getq^.size();\n"
      "    x = o.next().next^.next().v;\n"
      "  end\n"
      "endmodule\n",
      kCallParentheses, "13.4.1");
}

TEST(FunctionReturnElaboration,
     AFunctionNamedWithoutItsParenthesesBeforeAnArrayMethodIsReported) {
  ExpectEachMarkReported(
      "typedef int iq_t[$];\n"
      "typedef int ai_t[int];\n"
      "package p;\n"
      "  typedef int pq_t[$];\n"
      "  function pq_t pf(); endfunction\n"
      "endpackage\n"
      "class C;\n"
      "  function iq_t cq(); endfunction\n"
      "endclass\n"
      "module m;\n"
      "  function iq_t f(); endfunction\n"
      "  function ai_t fa(); endfunction\n"
      "  C o = new;\n"
      "  int x, k;\n"
      "  int r[$];\n"
      "  initial begin\n"
      "    x = f^.sum();\n"
      "    x = f^.sum() with (item * 2);\n"
      "    r = f^.find(e) with (e > 1);\n"
      "    r = o.cq^.max();\n"
      "    r = p::pf^.unique();\n"
      "    x = fa^.exists(5);\n"
      "    x = fa^.first(k);\n"
      "  end\n"
      "endmodule\n",
      kCallParentheses, "13.4.1");
}

TEST(FunctionReturnElaboration,
     AnAutomaticFunctionNamedWithoutItsParenthesesIsReported) {
  const char* const kSrc =
      "module m;\n"
      "  typedef int iq_t[$];\n"
      "  function automatic iq_t fq(); iq_t l; return l; endfunction\n"
      "  int x;\n"
      "  initial begin\n"
      "    x = fq.size();\n"
      "    x = fq[0];\n"
      "  end\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kCallParentheses,
                            LineHolding(kSrc, "fq.size()"), "13.4.1"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kCallParentheses,
                            LineHolding(kSrc, "fq[0]"), "13.4.1"));
}

TEST(FunctionReturnElaboration,
     AFunctionsOwnNameAndNamesOfTheSameShapeAreAccepted) {
  EXPECT_TRUE(
      ElabOk("typedef int iq_t[$];\n"
             "typedef struct {int a;} st_t;\n"
             "class N;\n"
             "  int q[$];\n"
             "  function iq_t getq();\n"
             "    getq.push_back(1);\n"
             "    getq[0] = 2;\n"
             "  endfunction\n"
             "endclass\n"
             "module sub;\n"
             "  int q[$];\n"
             "endmodule\n"
             "module m;\n"
             "  function iq_t f();\n"
             "    f.push_back(1);\n"
             "    f[0] = 2;\n"
             "  endfunction\n"
             "  function st_t s();\n"
             "    s.a = 1;\n"
             "  endfunction\n"
             "  function int F;\n"
             "    int member;\n"
             "    F = member;\n"
             "  endfunction\n"
             "  function void V;\n"
             "    int member;\n"
             "  endfunction\n"
             "  function int B;\n"
             "    begin : blk\n"
             "      int v;\n"
             "    end\n"
             "    return 0;\n"
             "  endfunction\n"
             "  N o = new;\n"
             "  int q[$];\n"
             "  st_t sv;\n"
             "  sub u();\n"
             "  int x;\n"
             "  initial begin\n"
             "    x = q[0];\n"
             "    x = q.size();\n"
             "    x = sv.a;\n"
             "    x = o.q[0];\n"
             "    x = o.q.size();\n"
             "    x = u.q[0];\n"
             "    x = u.q.size();\n"
             "    x = F.member;\n"
             "    x = V.member;\n"
             "    x = B.blk.v;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(FunctionReturnElaboration,
     AVoidFunctionNamedWithoutItsParenthesesAsAnOperandIsReported) {
  ExpectEachMarkedOperandReported(
      "function int g(int a); return a; endfunction\n"
      "function void uv; endfunction\n"
      "function void uf;\n"
      "  int x;\n" +
      OperandsOf("uv") +
      "endfunction\n"
      "package p;\n"
      "  function int g(int a); return a; endfunction\n"
      "  function void pv; endfunction\n"
      "  function void pf;\n"
      "    int x;\n" +
      OperandsOf("pv") +
      "  endfunction\n"
      "endpackage\n"
      "class B;\n"
      "  function void bv; endfunction\n"
      "  static function void sv; endfunction\n"
      "endclass\n"
      "typedef B bt;\n"
      "class C extends B;\n"
      "  int x;\n"
      "  B h;\n"
      "  function void cv; endfunction\n"
      "  function void t;\n" +
      OperandsOf({"cv", "this.cv", "super.bv", "h.bv", "B::sv"}) +
      "  endfunction\n"
      "endclass\n"
      "interface ifc;\n"
      "  int x;\n"
      "  function void iv; endfunction\n"
      "  initial begin\n" +
      OperandsOf("iv") +
      "  end\n"
      "endinterface\n"
      "program prg;\n"
      "  int x;\n"
      "  function void rv; endfunction\n"
      "  initial begin\n" +
      OperandsOf("rv") +
      "  end\n"
      "endprogram\n"
      "checker chk(logic clk);\n"
      "  function void kv; endfunction\n"
      "  always_comb assert (kv^);\n"
      "  always_comb assert (kv^ + 1);\n"
      "  always_comb assert (g(kv^));\n"
      "  always_comb assert (kv^[0]);\n"
      "  always_comb assert (kv^.size());\n"
      "  always_comb assert (kv^.nothing);\n"
      "endchecker\n"
      "module m(input logic clk);\n"
      "  function void V; endfunction\n"
      "  function void D(int a = 1); endfunction\n"
      "  int x;\n"
      "  wire w;\n"
      "  B o = new;\n"
      "  bt th = new;\n"
      "  ifc u();\n"
      "  virtual ifc vi = u;\n"
      "  prg r();\n"
      "  chk c(clk);\n"
      "  int mv = V^;\n"
      "  assign w = V^;\n"
      "  if (1) begin : gb\n"
      "    function void gv; endfunction\n"
      "    int gx = gv^;\n"
      "    initial begin\n" +
      OperandsOf("gv") +
      "    end\n"
      "  end\n"
      "  task automatic tk;\n" +
      OperandsOf("V") +
      "  endtask\n"
      "  initial begin\n" +
      OperandsOf({"V", "D", "uv", "$unit::uv", "p::pv", "u.iv", "o.bv", "th.bv",
                  "B::sv"}) +
      "    x = vi.iv^;\n"
      "    x = vi.iv^ + 1;\n"
      "    x = g(vi.iv^);\n"
      "    if (vi.iv^) x = 1;\n"
      "    begin automatic int v = vi.iv^; end\n"
      "    x = vi.iv^[0];\n"
      "  end\n"
      "endmodule\n");
}

TEST(FunctionReturnElaboration,
     AVoidFunctionNamedWithoutItsParenthesesAsAStatementIsAccepted) {
  EXPECT_TRUE(
      ElabOk("function void uv; endfunction\n"
             "function void uf;\n"
             "  uv;\n"
             "endfunction\n"
             "package p;\n"
             "  function void pv; endfunction\n"
             "  function void pf;\n"
             "    pv;\n"
             "  endfunction\n"
             "endpackage\n"
             "class B;\n"
             "  function void bv; endfunction\n"
             "  static function void sv; endfunction\n"
             "  function int nm; return 1; endfunction\n"
             "endclass\n"
             "typedef B bt;\n"
             "class C extends B;\n"
             "  B h;\n"
             "  function void cv; endfunction\n"
             "  function void t;\n"
             "    cv;\n"
             "    this.cv;\n"
             "    super.bv;\n"
             "    h.bv;\n"
             "    B::sv;\n"
             "  endfunction\n"
             "endclass\n"
             "interface ifc;\n"
             "  int x;\n"
             "  function void iv; int member; endfunction\n"
             "  initial begin\n"
             "    iv;\n"
             "    x = iv.member;\n"
             "  end\n"
             "endinterface\n"
             "program prg;\n"
             "  int x;\n"
             "  function void rv; int member; endfunction\n"
             "  initial begin\n"
             "    rv;\n"
             "    x = rv.member;\n"
             "  end\n"
             "endprogram\n"
             "module m;\n"
             "  function void V; int member; endfunction\n"
             "  function void D(int a = 1); endfunction\n"
             "  int x;\n"
             "  logic a;\n"
             "  sequence framed(sequence q);\n"
             "    q;\n"
             "  endsequence\n"
             "  sequence matched;\n"
             "    (a, V);\n"
             "  endsequence\n"
             "  sequence listed;\n"
             "    framed((a, V));\n"
             "  endsequence\n"
             "  B o = new;\n"
             "  bt th = new;\n"
             "  ifc u();\n"
             "  virtual ifc vi = u;\n"
             "  prg r();\n"
             "  int mv = V.member;\n"
             "  if (1) begin : gb\n"
             "    function void gv; int member; endfunction\n"
             "    initial begin\n"
             "      gv;\n"
             "      x = gv.member;\n"
             "    end\n"
             "  end\n"
             "  task automatic tk;\n"
             "    V;\n"
             "    x = V.member;\n"
             "  endtask\n"
             "  initial begin\n"
             "    V;\n"
             "    D;\n"
             "    uv;\n"
             "    $unit::uv;\n"
             "    p::pv;\n"
             "    u.iv;\n"
             "    vi.iv;\n"
             "    o.bv;\n"
             "    th.bv;\n"
             "    B::sv;\n"
             "    x = V.member;\n"
             "    x = o.nm;\n"
             "  end\n"
             "endmodule\n"));
}

TEST(FunctionNameOnAPath, AStructureReturnedIsReadThroughTheFunctionsName) {
  ExpectStdObjectsJudged(
      "module top;\n  typedef struct { {objects} } s_t;\n"
      "  function s_t f();\n    {use}\n  endfunction\nendmodule\n",
      "f.");
}

TEST(FunctionNameOnAPath, AFunctionOfAnotherTypeIsNamedAsAScope) {
  ExpectStdObjectsJudged(
      "class K;\n  mailbox #(int) w;\n  mailbox #(int) s;\nendclass\n"
      "module top;\n  function K f();\n    {statics}\n    {use}\n"
      "    return null;\n  endfunction\nendmodule\n",
      "f.");
}

}  // namespace
