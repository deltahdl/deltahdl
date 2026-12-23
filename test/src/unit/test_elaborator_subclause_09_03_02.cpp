#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kReturnInFork =
    "return statement is not allowed inside a fork-join block";
constexpr std::string_view kRefInFork =
    "cannot be used inside a fork-join_any or fork-join_none block";

TEST(ParallelBlockElaboration, ForkJoinInInitialElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, b;\n"
      "  initial begin\n"
      "    fork\n"
      "      a = 1;\n"
      "      b = 0;\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration, ForkJoinAnyElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, b;\n"
      "  initial begin\n"
      "    fork\n"
      "      a = 1;\n"
      "      b = 0;\n"
      "    join_any\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration, ForkJoinNoneElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, b;\n"
      "  initial begin\n"
      "    fork\n"
      "      a = 1;\n"
      "      b = 0;\n"
      "    join_none\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration, EmptyForkJoinElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  initial begin\n"
      "    fork\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration, ReturnInForkJoinErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task t;\n"
      "    fork\n"
      "      return;\n"
      "    join\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "return statement is not allowed inside a fork-join block", 4, "9.3.2"));
}

TEST(ParallelBlockElaboration, ReturnNestedInForkErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task t;\n"
      "    fork\n"
      "      begin\n"
      "        return;\n"
      "      end\n"
      "    join\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "return statement is not allowed inside a fork-join block", 5, "9.3.2"));
}

TEST(ParallelBlockElaboration, ForkWithLocalparamElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int a;\n"
      "  initial begin\n"
      "    fork\n"
      "      localparam int N = 4;\n"
      "      a = N;\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration, ForkWithParameterElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  int a;\n"
      "  initial begin\n"
      "    fork\n"
      "      parameter int W = 8;\n"
      "      a = W;\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration, ForkWithBeginEndElaborates) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  logic a, b;\n"
      "  initial begin\n"
      "    fork\n"
      "      begin\n"
      "        a = 1;\n"
      "        b = 0;\n"
      "      end\n"
      "    join\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration, RefArgInForkJoinAnyIsIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    fork\n"
      "      v = 1;\n"
      "    join_any\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref argument 'v' cannot be used inside a "
                            "fork-join_any or fork-join_none block",
                            4, "9.3.2"));
}

TEST(ParallelBlockElaboration, RefArgInForkJoinNoneIsIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    fork\n"
      "      v = 1;\n"
      "    join_none\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref argument 'v' cannot be used inside a "
                            "fork-join_any or fork-join_none block",
                            4, "9.3.2"));
}

TEST(ParallelBlockElaboration, RefArgInPlainForkJoinAllowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    fork\n"
      "      v = 1;\n"
      "    join\n"
      "  endtask\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration, RefStaticArgInForkJoinAnyAllowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref static int v);\n"
      "    fork\n"
      "      v = 1;\n"
      "    join_any\n"
      "  endtask\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration, RefArgInForkJoinAnyBlockItemInitAllowed) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    fork\n"
      "      automatic int copy = v;\n"
      "    join_any\n"
      "  endtask\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
}

TEST(ParallelBlockElaboration,
     RefArgInARandsequenceCodeBlockInForkJoinNoneIsIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    fork\n"
      "      randsequence(main)\n"
      "        main : { v = 1; };\n"
      "      endsequence\n"
      "    join_none\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref argument 'v' cannot be used inside a "
                            "fork-join_any or fork-join_none block",
                            5, "9.3.2"));
}

TEST(ParallelBlockElaboration,
     RefArgInARandsequenceWeightCodeBlockInForkJoinNoneIsIllegal) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    fork\n"
      "      randsequence(main)\n"
      "        main : a := 5 { v = 1; };\n"
      "        a : { ; };\n"
      "      endsequence\n"
      "    join_none\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref argument 'v' cannot be used inside a "
                            "fork-join_any or fork-join_none block",
                            5, "9.3.2"));
}

TEST(ParallelBlockElaboration,
     ForkJoinNoneInAnAssertionPassStmtRejectsARefArg) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    assert (1) fork v = 1; join_none\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref argument 'v' cannot be used inside a "
                            "fork-join_any or fork-join_none block",
                            3, "9.3.2"));
}

TEST(ParallelBlockElaboration,
     ForkJoinNoneInAnAssertionFailStmtRejectsARefArg) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    assert (1) else fork v = 1; join_none\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref argument 'v' cannot be used inside a "
                            "fork-join_any or fork-join_none block",
                            3, "9.3.2"));
}

TEST(ParallelBlockElaboration,
     ForkJoinNoneInARandsequenceCodeBlockRejectsARefArg) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    randsequence(main)\n"
      "      main : { fork v = 1; join_none };\n"
      "    endsequence\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref argument 'v' cannot be used inside a "
                            "fork-join_any or fork-join_none block",
                            4, "9.3.2"));
}

TEST(ParallelBlockElaboration,
     ForkJoinNoneInARandsequenceWeightCodeBlockRejectsARefArg) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task automatic t(ref int v);\n"
      "    randsequence(main)\n"
      "      main : alt := 5 { fork v = 1; join_none };\n"
      "      alt : { ; };\n"
      "    endsequence\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "ref argument 'v' cannot be used inside a "
                            "fork-join_any or fork-join_none block",
                            4, "9.3.2"));
}

TEST(ParallelBlockElaboration,
     DISABLED_ReturnInARandsequenceCodeBlockInAForkIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task t();\n"
      "    fork\n"
      "      randsequence(main)\n"
      "        main : { return; };\n"
      "      endsequence\n"
      "    join_none\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kReturnInFork, 5, "9.3.2"));
}

TEST(ParallelBlockElaboration,
     DISABLED_ReturnInARandsequenceWeightCodeBlockInAForkIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task t();\n"
      "    fork\n"
      "      randsequence(main)\n"
      "        main : alt := 5 { return; };\n"
      "        alt : { ; };\n"
      "      endsequence\n"
      "    join_none\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kReturnInFork, 5, "9.3.2"));
}

TEST(ParallelBlockElaboration,
     DISABLED_ReturnInAForkInARandsequenceCodeBlockIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task t();\n"
      "    randsequence(main)\n"
      "      main : { fork return; join_none };\n"
      "    endsequence\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kReturnInFork, 4, "9.3.2"));
}

size_t CountReports(const ElabFixture& f, std::string_view needle) {
  return f.diag.Diagnostics().Count([needle](const Diagnostic& d) {
    return d.subclause == "9.3.2" &&
           d.message.find(needle) != std::string::npos;
  });
}

TEST(ParallelBlockElaboration, ReturnInNestedForksIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task t();\n"
      "    fork\n"
      "      fork\n"
      "        return;\n"
      "      join\n"
      "    join\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_EQ(CountReports(f,
                         "return statement is not allowed inside a "
                         "fork-join block"),
            1u);
}

TEST(ParallelBlockElaboration, RefArgInNestedForkJoinNoneIsReportedOnce) {
  ElabFixture f;
  ElaborateSrc(
      "module m;\n"
      "  task t(ref int v);\n"
      "    fork\n"
      "      fork\n"
      "        v = 1;\n"
      "      join_none\n"
      "    join_none\n"
      "  endtask\n"
      "endmodule\n",
      f);
  EXPECT_EQ(CountReports(f,
                         "ref argument 'v' cannot be used inside a "
                         "fork-join_any or fork-join_none block"),
            1u);
}

struct ForkDesign {
  const char* src;
  uint32_t line;
};

void ExpectEachReported(std::initializer_list<ForkDesign> designs,
                        std::string_view message) {
  for (const auto& d : designs) {
    ElabFixture f;
    ElaborateSrc(d.src, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, d.line, "9.3.2"))
        << d.src;
  }
}

void ExpectEachAccepted(std::initializer_list<const char*> designs) {
  for (const char* src : designs) {
    ElabFixture f;
    auto* design = ElaborateSrc(src, f);
    EXPECT_NE(design, nullptr) << src;
    EXPECT_FALSE(f.has_errors) << src;
  }
}

TEST(ParallelBlockElaboration, ReturnInForkJoinAnyAndJoinNoneErrors) {
  ExpectEachReported({{"module m;\n"
                       "  task t;\n"
                       "    fork\n"
                       "      return;\n"
                       "    join_any\n"
                       "  endtask\n"
                       "endmodule\n",
                       4},
                      {"module m;\n"
                       "  task wait_20;\n"
                       "    fork\n"
                       "      # 20;\n"
                       "      return ;\n"
                       "    join_none\n"
                       "  endtask\n"
                       "endmodule\n",
                       5}},
                     kReturnInFork);
}

TEST(ParallelBlockElaboration, ReturnInAFunctionsForkJoinNoneErrors) {
  ExpectEachReported({{"module m;\n"
                       "  function void f();\n"
                       "    fork\n"
                       "      return;\n"
                       "    join_none\n"
                       "  endfunction\n"
                       "endmodule\n",
                       4}},
                     kReturnInFork);
}

TEST(ParallelBlockElaboration, AFunctionsReturnOutsideItsForkIsAccepted) {
  ExpectEachAccepted(
      {"module m;\n"
       "  int a;\n"
       "  function void f();\n"
       "    fork\n"
       "      a = 1;\n"
       "    join_none\n"
       "    return;\n"
       "  endfunction\n"
       "endmodule\n"});
}

TEST(ParallelBlockElaboration,
     ReturnInAForkOfAClassInterfaceOrProgramTaskErrors) {
  ExpectEachReported({{"class C;\n"
                       "  task t();\n"
                       "    fork\n"
                       "      return;\n"
                       "    join\n"
                       "  endtask\n"
                       "endclass\n"
                       "module m; C c; endmodule\n",
                       4},
                      {"interface i;\n"
                       "  task t();\n"
                       "    fork\n"
                       "      return;\n"
                       "    join\n"
                       "  endtask\n"
                       "endinterface\n"
                       "module m; i u(); endmodule\n",
                       4},
                      {"program p;\n"
                       "  task t();\n"
                       "    fork\n"
                       "      return;\n"
                       "    join\n"
                       "  endtask\n"
                       "endprogram\n",
                       4}},
                     kReturnInFork);
}

TEST(ParallelBlockElaboration, DISABLED_ReturnInAForkOfAPackageTaskErrors) {
  ExpectEachReported({{"package k;\n"
                       "  task t();\n"
                       "    fork\n"
                       "      return;\n"
                       "    join\n"
                       "  endtask\n"
                       "endpackage\n"
                       "module m; endmodule\n",
                       4}},
                     kReturnInFork);
}

TEST(ParallelBlockElaboration, ReturnOutsideTheForkOrInACalledRoutineAccepted) {
  ExpectEachAccepted(
      {"module m;\n"
       "  int a;\n"
       "  task t;\n"
       "    if (a) return;\n"
       "    fork\n"
       "      a = 1;\n"
       "    join\n"
       "    return;\n"
       "  endtask\n"
       "endmodule\n",
       "module m;\n"
       "  int a;\n"
       "  function int g(); return 3; endfunction\n"
       "  task u; return; endtask\n"
       "  task t;\n"
       "    fork\n"
       "      a = g();\n"
       "      u();\n"
       "    join\n"
       "  endtask\n"
       "endmodule\n"});
}

TEST(ParallelBlockElaboration, ReturnInARandsequenceOutsideAnyForkIsAccepted) {
  ExpectEachAccepted(
      {"module m;\n"
       "  task t();\n"
       "    randsequence(main)\n"
       "      main : { return; };\n"
       "    endsequence\n"
       "  endtask\n"
       "endmodule\n"});
}

TEST(ParallelBlockElaboration, ConstRefArgInJoinAnyOrJoinNoneErrors) {
  ExpectEachReported({{"module m;\n"
                       "  int x;\n"
                       "  task automatic t(const ref int v);\n"
                       "    fork\n"
                       "      x = v;\n"
                       "    join_any\n"
                       "  endtask\n"
                       "endmodule\n",
                       5},
                      {"module m;\n"
                       "  int x;\n"
                       "  task automatic t(const ref int v);\n"
                       "    fork\n"
                       "      x = v;\n"
                       "    join_none\n"
                       "  endtask\n"
                       "endmodule\n",
                       5}},
                     kRefInFork);
}

TEST(ParallelBlockElaboration, ARefArgReadPassedOrNestedInJoinNoneErrors) {
  ExpectEachReported({{"module m;\n"
                       "  int x;\n"
                       "  task automatic t(ref int v);\n"
                       "    fork\n"
                       "      x = v;\n"
                       "    join_none\n"
                       "  endtask\n"
                       "endmodule\n",
                       5},
                      {"module m;\n"
                       "  function automatic void g(int a); endfunction\n"
                       "  task automatic t(ref int v);\n"
                       "    fork\n"
                       "      g(v);\n"
                       "    join_none\n"
                       "  endtask\n"
                       "endmodule\n",
                       5},
                      {"module m;\n"
                       "  task automatic t(ref int v);\n"
                       "    fork\n"
                       "      begin\n"
                       "        v = 1;\n"
                       "      end\n"
                       "    join_none\n"
                       "  endtask\n"
                       "endmodule\n",
                       5}},
                     kRefInFork);
}

TEST(ParallelBlockElaboration, RefStaticOrInitializerUseInJoinNoneAccepted) {
  ExpectEachAccepted(
      {"module m;\n"
       "  task automatic t(ref static int v);\n"
       "    fork\n"
       "      v = 1;\n"
       "    join_none\n"
       "  endtask\n"
       "endmodule\n",
       "module m;\n"
       "  int x;\n"
       "  task automatic t(ref int v);\n"
       "    fork\n"
       "      automatic int k = v;\n"
       "      x = k;\n"
       "    join_none\n"
       "  endtask\n"
       "endmodule\n"});
}

TEST(ParallelBlockElaboration, RefArgInAFunctionsJoinNoneErrors) {
  ExpectEachReported({{"module m;\n"
                       "  function automatic void f(ref int v);\n"
                       "    fork\n"
                       "      v = 1;\n"
                       "    join_none\n"
                       "  endfunction\n"
                       "endmodule\n",
                       4}},
                     kRefInFork);
}

TEST(ParallelBlockElaboration,
     RefArgInJoinNoneOfAClassInterfaceOrProgramTaskErrors) {
  ExpectEachReported({{"class C;\n"
                       "  task automatic t(ref int v);\n"
                       "    fork\n"
                       "      v = 1;\n"
                       "    join_none\n"
                       "  endtask\n"
                       "endclass\n"
                       "module m; C c; endmodule\n",
                       4},
                      {"interface i;\n"
                       "  task automatic t(ref int v);\n"
                       "    fork\n"
                       "      v = 1;\n"
                       "    join_none\n"
                       "  endtask\n"
                       "endinterface\n"
                       "module m; i u(); endmodule\n",
                       4},
                      {"program p;\n"
                       "  task automatic t(ref int v);\n"
                       "    fork\n"
                       "      v = 1;\n"
                       "    join_none\n"
                       "  endtask\n"
                       "endprogram\n",
                       4}},
                     kRefInFork);
}

TEST(ParallelBlockElaboration, DISABLED_RefArgInJoinNoneOfAPackageTaskErrors) {
  ExpectEachReported({{"package k;\n"
                       "  task automatic t(ref int v);\n"
                       "    fork\n"
                       "      v = 1;\n"
                       "    join_none\n"
                       "  endtask\n"
                       "endpackage\n"
                       "module m; endmodule\n",
                       4}},
                     kRefInFork);
}

TEST(ParallelBlockElaboration, NonRefFormalsInJoinNoneAccepted) {
  ExpectEachAccepted(
      {"module m;\n"
       "  int x;\n"
       "  task automatic t(input int a, output int b,\n"
       "                   inout int c);\n"
       "    fork\n"
       "      x = a;\n"
       "      b = 1;\n"
       "      c = 2;\n"
       "    join_none\n"
       "  endtask\n"
       "endmodule\n"});
}

std::string ForkUsingFormals(const std::string& direction) {
  return "module m;\n"
         "  event g;\n"
         "  int x;\n"
         "  task automatic t(" +
         direction + " int v, " + direction + " logic c, " + direction +
         " event e);\n"
         "    fork\n"
         "      begin\n"
         "        automatic int a[2];\n"
         "        @(posedge c);\n"
         "        case (x)\n"
         "          v: x = 1;\n"
         "          default: x = 2;\n"
         "        endcase\n"
         "        randcase\n"
         "          v: x = a[0];\n"
         "        endcase\n"
         "        wait_order (e, g);\n"
         "      end\n"
         "    join_none\n"
         "  endtask\n"
         "endmodule\n";
}

TEST(ParallelBlockElaboration, RefArgInEachPlaceOfAForkedStatementErrors) {
  const std::string kSource = ForkUsingFormals("ref");
  ExpectEachReported({{kSource.c_str(), 8},
                      {kSource.c_str(), 10},
                      {kSource.c_str(), 14},
                      {kSource.c_str(), 16}},
                     kRefInFork);
}

TEST(ParallelBlockElaboration, InputArgInEachPlaceOfAForkedStatementAccepted) {
  const std::string kSource = ForkUsingFormals("input");
  ExpectEachAccepted({kSource.c_str()});
}

}  // namespace
