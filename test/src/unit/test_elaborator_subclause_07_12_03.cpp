#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(BuiltinMethodElaboration, ArraySumOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  int arr [0:2] = '{1, 2, 3};\n"
             "  int total;\n"
             "  initial total = arr.sum();\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration, ArrayProductOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  int arr [0:2] = '{2, 3, 5};\n"
             "  int total;\n"
             "  initial total = arr.product();\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration, ArrayAndOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  logic [7:0] arr [0:1] = '{8'hFF, 8'h0F};\n"
             "  logic [7:0] r;\n"
             "  initial r = arr.and;\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration, ArrayOrOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  logic [7:0] arr [0:1] = '{8'h01, 8'h02};\n"
             "  logic [7:0] r;\n"
             "  initial r = arr.or;\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration, ArrayXorOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  logic [7:0] arr [0:1] = '{8'hFF, 8'h0F};\n"
             "  logic [7:0] r;\n"
             "  initial r = arr.xor;\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration, ArraySumPropertyAccessOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  int arr [0:2] = '{1, 2, 3};\n"
             "  int total;\n"
             "  initial total = arr.sum;\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration, ArraySumWithClauseOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  int arr [0:2] = '{1, 2, 3};\n"
             "  int total;\n"
             "  initial total = arr.sum with (item * 2);\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration, ReductionOverSubarraysRequiresAWithClause) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  int m[2][3];\n"
      "  int y;\n"
      "  initial begin\n"
      "    y = m.sum();\n"
      "    y = m.xor;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array reduction method 'sum' requires a 'with' "
                            "clause over an array whose elements are arrays",
                            5, "7.12.3"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "array reduction method 'xor' requires a 'with' "
                            "clause over an array whose elements are arrays",
                            6, "7.12.3"));
  EXPECT_EQ(f.diag.ErrorCount(), 2u);
}

TEST(BuiltinMethodElaboration, ReductionOverSubarraysWithAClauseIsOk) {
  EXPECT_TRUE(
      ElabOk("module m;\n"
             "  int m[2][3];\n"
             "  int a[3];\n"
             "  int y;\n"
             "  initial y = m.sum with (item.sum()) + a.sum();\n"
             "endmodule\n"));
}

TEST(BuiltinMethodElaboration, ReductionOverAnElementWithoutItsOperation) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  class C; int v; endclass\n"
      "  typedef struct { int a; } s_t;\n"
      "  string s[3];\n"
      "  C c[3];\n"
      "  s_t t[3];\n"
      "  real r[3];\n"
      "  chandle h[2];\n"
      "  event ev[2];\n"
      "  int n;\n"
      "  real x;\n"
      "  initial begin\n"
      "    n = s.sum;\n"
      "    n = c.xor;\n"
      "    n = t.and;\n"
      "    n = t.sum with (item);\n"
      "    n = t.sum with (item.a);\n"
      "    n = r.xor;\n"
      "    x = r.sum;\n"
      "    n = h.or;\n"
      "    n = ev.product;\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const char* const kReport =
      "reduces values of a type its operation is not defined for";
  const uint32_t kLines[] = {13, 14, 15, 16, 18, 20, 21};
  for (uint32_t line : kLines) {
    EXPECT_TRUE(ReportedError(diags, kReport, line, "7.12.3"));
  }
  for (const auto& d : diags) {
    EXPECT_NE(d.loc.line, 17u) << d.message;
    EXPECT_NE(d.loc.line, 19u) << d.message;
  }
}

TEST(BuiltinMethodElaboration, WithExpressionOfAnyFormNeedsTheReduction) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  class C; int v; endclass\n"
      "  typedef struct { C h; int a; real r; } s_t;\n"
      "  typedef struct packed { logic [3:0] x; } p_t;\n"
      "  typedef union { int i; real f; } u_t;\n"
      "  typedef struct { u_t u; p_t p; } w_t;\n"
      "  s_t sa[3];\n"
      "  s_t ssa[2][2];\n"
      "  w_t wa[2];\n"
      "  string tags[3];\n"
      "  int m2[2][3];\n"
      "  int ia[2];\n"
      "  C hv;\n"
      "  s_t sv;\n"
      "  int n;\n"
      "  real x;\n"
      "  function s_t mk(); return sv; endfunction\n"
      "  initial begin\n"
      "    n = sa.sum with (item.h);\n"
      "    n = sa.xor with (tags[0]);\n"
      "    n = sa.xor with (item.r);\n"
      "    n = wa.sum with (item.u);\n"
      "    n = sa.sum with (m2[0]);\n"
      "    n = sa.sum with (tags[0:1]);\n"
      "    n = sa.sum with (sa[0].h);\n"
      "    n = sa.sum with (hv);\n"
      "    n = sa.sum with (ia);\n"
      "    n = sa.sum with (item.a);\n"
      "    x = sa.sum with (item.r);\n"
      "    n = wa.xor with (item.p);\n"
      "    n = wa.sum with (item.u.i);\n"
      "    n = sa.sum with (m2[0][1]);\n"
      "    n = sa.sum with (tags[0][0]);\n"
      "    n = sa.sum with (ssa[0][1].a);\n"
      "    n = sa.sum with (ssa[0].a);\n"
      "    n = sa.sum with (sv.a);\n"
      "    n = sa.sum with (mk().a);\n"
      "    n = ia.sum with (item.x);\n"
      "    n = sa.sum with (n.x);\n"
      "    n = sa.sum with (item.zz.a);\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const char* const kReport =
      "reduces values of a type its operation is not defined for";
  for (uint32_t line = 19; line <= 27; ++line) {
    EXPECT_TRUE(ReportedError(diags, kReport, line, "7.12.3"));
  }
  EXPECT_EQ(diags.Count([kReport](const Diagnostic& d) {
    return d.message.find(kReport) != std::string::npos;
  }),
            9u);
  EXPECT_TRUE(ReportedError(diags,
                            "'x' is not a built-in method of the integral or "
                            "real value 'n'",
                            39, "23.7"));
}

TEST(BuiltinMethodElaboration,
     ReductionWithoutItsOperationReportedInSubroutinesClassesAndPackages) {
  ElabFixture f;
  ElaborateSrc(
      "package p;\n"
      "  function automatic int f1();\n"
      "    string s[3];\n"
      "    int ok[3];\n"
      "    return s.sum + ok.sum;\n"
      "  endfunction\n"
      "endpackage\n"
      "module top;\n"
      "  class C;\n"
      "    string s[3];\n"
      "    int ok[3];\n"
      "    function int g(); return s.xor + ok.xor; endfunction\n"
      "  endclass\n"
      "  function automatic int f2();\n"
      "    string s[3];\n"
      "    return s.product;\n"
      "  endfunction\n"
      "  task automatic t1(output int n);\n"
      "    int a[3];\n"
      "    string tag;\n"
      "    n = a.and with (tag);\n"
      "    n = a.or with (item);\n"
      "  endtask\n"
      "  initial begin\n"
      "    automatic int n;\n"
      "    automatic C c = new;\n"
      "    n = p::f1() + f2() + c.g();\n"
      "    t1(n);\n"
      "  end\n"
      "endmodule\n",
      f);
  const auto& diags = f.diag.Diagnostics();
  const char* const kReport =
      "reduces values of a type its operation is not defined for";
  const uint32_t kLines[] = {5, 12, 16, 21};
  for (uint32_t line : kLines) {
    EXPECT_TRUE(ReportedError(diags, kReport, line, "7.12.3")) << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 4u);
}

std::string ReducedWith(std::string_view declared, std::string_view reduction) {
  return "module t;\n  " + std::string(declared) +
         "\n  int s;\n  initial s = " + std::string(reduction) +
         ";\nendmodule\n";
}

TEST(BuiltinMethodElaboration, AReductionJudgesWhatItsWithClauseYields) {
  struct Case {
    const char* declared;
    const char* reduction;
  };
  constexpr Case kAllowed[] = {
      {.declared = "localparam int N = 4; int q[$];",
       .reduction = "q.xor() with (N'(item))"},
      {.declared = "import \"DPI-C\" function int df(int v); int q[$];",
       .reduction = "q.xor() with (df(item))"},
      {.declared = "int w[4]; int q[$];",
       .reduction = "q.xor() with (t.w[item])"},
      {.declared = "int d[];", .reduction = "d.xor() with (item.index)"}};
  for (const Case& allowed : kAllowed) {
    EXPECT_TRUE(ElabOk(ReducedWith(allowed.declared, allowed.reduction)))
        << allowed.reduction;
  }
  constexpr Case kWrong[] = {{.declared = "typedef int a_t[2]; a_t q[$];",
                              .reduction = "q.xor() with (a_t'(item))"},
                             {.declared = "typedef real r_t; int q[$];",
                              .reduction = "q.xor() with (r_t'(item))"}};
  for (const Case& wrong : kWrong) {
    ElabFixture f;
    ElaborateSrc(ReducedWith(wrong.declared, wrong.reduction), f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "array reduction method 'xor' reduces values of "
                              "a type its operation is not defined for",
                              4, "7.12.3"))
        << wrong.reduction;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << wrong.reduction;
  }
}

}  // namespace
