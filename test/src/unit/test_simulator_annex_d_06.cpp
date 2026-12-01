#include <gtest/gtest.h>

#include <iostream>
#include <sstream>
#include <streambuf>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_annex_d_call_forms.h"
#include "helpers_captured_output.h"
#include "helpers_reported_error.h"
#include "helpers_sealed_design_run.h"
#include "preprocessor/protect_processing.h"

using namespace delta;

namespace {

std::string Listing(const std::string& header, const std::string& src,
                    int first, int last) {
  std::istringstream in(src);
  std::string out = header + "\n";
  std::string line;
  for (int n = 1; std::getline(in, line) && n <= last; ++n) {
    if (n >= first) out += line + "\n";
  }
  return out;
}

std::string ListingWithoutAReport(const std::string& src) {
  SimFixture f;
  std::string out = RunCaptureThroughFinals(ElaborateSrcAllTops, src, f);
  EXPECT_FALSE(f.has_errors) << src;
  return out;
}

std::string NamesNone(const std::string& arg) {
  std::string message =
      "$list takes the name of a module, task, function, or named block, and "
      "'";
  message += arg;
  message += "' is none";
  return message;
}

TEST(OptionalListSim, NoArgumentListsCurrentScope) {
  const std::string kSrc =
      "module t;\n"
      "  initial begin : blk\n"
      "    $list;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc), Listing("module t", kSrc, 1, 5));
}

TEST(OptionalListSim, NoArgumentFollowsInteractiveScope) {
  const std::string kSrc =
      "module t;\n"
      "  initial begin : blk\n"
      "    $scope(t.blk);\n"
      "    $list;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc),
            Listing("named block t.blk", kSrc, 2, 5));
}

TEST(OptionalListSim, ArgumentListsSpecificScope) {
  const std::string kSrc =
      "module t;\n"
      "  int v;\n"
      "  initial begin : blk\n"
      "    $list(t.blk);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc),
            Listing("named block t.blk", kSrc, 3, 5));
}

TEST(OptionalListSim, ArgumentAcceptsMultiLevelHierarchicalName) {
  const std::string kSrc =
      "module t;\n"
      "  initial begin : outer\n"
      "    begin : inner\n"
      "      $list(t.outer.inner);\n"
      "    end\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc),
            Listing("named block t.outer.inner", kSrc, 3, 5));
}

TEST(OptionalListSim, ArgumentOverridesCurrentScope) {
  const std::string kSrc =
      "module t;\n"
      "  initial begin : blk\n"
      "    $scope(t.blk);\n"
      "    $list(t);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc), Listing("module t", kSrc, 1, 6));
}

TEST(OptionalListSim, EachCallWritesItsListingInTurn) {
  const std::string kSrc =
      "module t;\n"
      "  initial begin : blk\n"
      "    $list(t);\n"
      "    $list(t.blk);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc),
            Listing("module t", kSrc, 1, 6) +
                Listing("named block t.blk", kSrc, 2, 5));
}

TEST(OptionalListSim, AnArgumentNamingNoScopeIsRejected) {
  const std::string kSrc =
      "module t;\n"
      "  logic v;\n"
      "  initial begin : blk\n"
      "    $list(t.blk);\n"
      "    $list(t.nope);\n"
      "    $list(t.v);\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCapture(kSrc, f), Listing("named block t.blk", kSrc, 3, 7));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), NamesNone("t.nope"), 5, "D.6"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), NamesNone("t.v"), 6, "D.6"));
  EXPECT_FALSE(
      ReportedError(f.diag.Diagnostics(), NamesNone("t.blk"), 4, "D.6"));
}

TEST(OptionalListSim, ArgumentAcceptsAnInstanceATaskAndAFunction) {
  const std::string kSrc =
      "module leaf;\n"
      "  task tk; endtask\n"
      "  function int fn; return 1; endfunction\n"
      "endmodule\n"
      "module t;\n"
      "  leaf u1();\n"
      "  initial begin\n"
      "    $list(t.u1);\n"
      "    $list(t.u1.tk);\n"
      "    $list(t.u1.fn);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc),
            Listing("module t.u1", kSrc, 1, 4) +
                Listing("task t.u1.tk", kSrc, 2, 2) +
                Listing("function t.u1.fn", kSrc, 3, 3));
}

TEST(OptionalListSim, AnInstanceArrayElementAndARootedNameAreListed) {
  const std::string kSrc =
      "module leaf;\n"
      "endmodule\n"
      "module t;\n"
      "  leaf u[0:1]();\n"
      "  initial begin : blk\n"
      "    $list(t.u[1]);\n"
      "    $list($root.t.blk);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc),
            Listing("module t.u[1]", kSrc, 1, 2) +
                Listing("named block t.blk", kSrc, 5, 8));
}

TEST(OptionalListSim, BlocksAndRoutinesInsideOthersAreListedByTheirPath) {
  const std::string kSrc =
      "module t;\n"
      "  if (1) begin : g\n"
      "    task gt; endtask\n"
      "    initial begin : gb\n"
      "    end\n"
      "  end\n"
      "  task tt;\n"
      "    begin : tb\n"
      "    end\n"
      "  endtask\n"
      "  initial begin\n"
      "    $list(t.g.gb);\n"
      "    $list(t.g.gt);\n"
      "    $list(t.tt.tb);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc),
            Listing("named block t.g.gb", kSrc, 4, 5) +
                Listing("task t.g.gt", kSrc, 3, 3) +
                Listing("named block t.tt.tb", kSrc, 8, 9));
}

struct Placement {
  const char* src;
  const char* header;
  int first;
  int last;
};

TEST(OptionalListSim, BothFormsListWithoutAReportWhereverTheyRun) {
  const Placement kPlacements[] = {
      {"module t;\n"
       "  task tk; $list; endtask\n"
       "  initial tk();\n"
       "endmodule\n",
       "module t", 1, 4},
      {"module t;\n"
       "  initial begin : blk\n"
       "    tk();\n"
       "  end\n"
       "  task tk; $list(t.blk); endtask\n"
       "endmodule\n",
       "named block t.blk", 2, 4},
      {"module t;\n"
       "  function void fn; $list; endfunction\n"
       "  initial fn();\n"
       "endmodule\n",
       "module t", 1, 4},
      {"module t;\n"
       "  initial begin : blk\n"
       "    fn();\n"
       "  end\n"
       "  function void fn; $list(t.blk); endfunction\n"
       "endmodule\n",
       "named block t.blk", 2, 4},
      {"module t;\n"
       "  class C;\n"
       "    function void m; $list; endfunction\n"
       "  endclass\n"
       "  initial begin\n"
       "    C c;\n"
       "    c = new;\n"
       "    c.m();\n"
       "  end\n"
       "endmodule\n",
       "module t", 1, 10},
      {"module t;\n"
       "  class C;\n"
       "    function void m; $list(t.blk); endfunction\n"
       "  endclass\n"
       "  initial begin : blk\n"
       "    C c;\n"
       "    c = new;\n"
       "    c.m();\n"
       "  end\n"
       "endmodule\n",
       "named block t.blk", 5, 9},
      {"module t;\n"
       "  initial begin end\n"
       "endmodule\n"
       "program p;\n"
       "  initial $list;\n"
       "endprogram\n",
       "module t", 1, 3},
      {"module t;\n"
       "  initial begin end\n"
       "endmodule\n"
       "program p;\n"
       "  initial begin : blk\n"
       "    $list(p.blk);\n"
       "  end\n"
       "endprogram\n",
       "named block p.blk", 5, 7},
      {"module t;\n"
       "  if (1) begin : g\n"
       "    initial $list;\n"
       "  end\n"
       "endmodule\n",
       "module t", 1, 5},
      {"module t;\n"
       "  if (1) begin : g\n"
       "    initial begin : gb\n"
       "      $list(t.g.gb);\n"
       "    end\n"
       "  end\n"
       "endmodule\n",
       "named block t.g.gb", 3, 5},
      {"interface ifc;\n"
       "  initial $list;\n"
       "endinterface\n"
       "module t;\n"
       "  ifc u();\n"
       "endmodule\n",
       "module t", 4, 6},
      {"interface ifc;\n"
       "  initial begin : ib\n"
       "    $list(t.u.ib);\n"
       "  end\n"
       "endinterface\n"
       "module t;\n"
       "  ifc u();\n"
       "endmodule\n",
       "named block t.u.ib", 2, 4},
      {"package pk;\n"
       "  function void show;\n"
       "    $list;\n"
       "  endfunction\n"
       "endpackage\n"
       "module t;\n"
       "  initial pk::show();\n"
       "endmodule\n",
       "module t", 6, 8},
      {"class C;\n"
       "  function void show;\n"
       "    $list;\n"
       "  endfunction\n"
       "endclass\n"
       "module t;\n"
       "  C c = new;\n"
       "  initial c.show();\n"
       "endmodule\n",
       "module t", 6, 9},
      {"function void show;\n"
       "  $list;\n"
       "endfunction\n"
       "module t;\n"
       "  initial show();\n"
       "endmodule\n",
       "module t", 4, 6},
      {"checker chk;\n"
       "  final $list;\n"
       "endchecker\n"
       "module t;\n"
       "  chk c1();\n"
       "endmodule\n",
       "module t", 4, 6},
      {"checker chk;\n"
       "  final begin : fb\n"
       "    $list(t.c1.fb);\n"
       "  end\n"
       "endchecker\n"
       "module t;\n"
       "  chk c1();\n"
       "endmodule\n",
       "named block t.c1.fb", 2, 4},
  };
  for (const Placement& placement : kPlacements) {
    EXPECT_EQ(ListingWithoutAReport(placement.src),
              Listing(placement.header, placement.src, placement.first,
                      placement.last))
        << placement.src;
  }
}

TEST(OptionalListSim, RelativeNamesListTheObjectTheyResolveTo) {
  const std::string kUp =
      "module t;\n"
      "  initial begin : blk\n"
      "    $list(blk);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kUp),
            Listing("named block t.blk", kUp, 2, 4));
  const std::string kDown =
      "module leaf;\n"
      "  initial begin : b\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  leaf u();\n"
      "  initial begin\n"
      "    $list(u);\n"
      "    $list(u.b);\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kDown),
            Listing("module t.u", kDown, 1, 4) +
                Listing("named block t.u.b", kDown, 2, 3));
}

TEST(OptionalListSim, ANameInATaskCalledFromANamedBlockIsSearchedFromTheTask) {
  const std::string kSrc =
      "module t;\n"
      "  task tk;\n"
      "    begin : tb\n"
      "    end\n"
      "    $list(tb);\n"
      "  endtask\n"
      "  initial begin : blk\n"
      "    tk;\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc),
            Listing("named block t.tk.tb", kSrc, 3, 4));
}

TEST(OptionalListSim, ANameIsSearchedUpwardAndThroughItsModuleName) {
  const std::string kSrc =
      "module leaf;\n"
      "  initial begin : b\n"
      "    $list(top_blk);\n"
      "    $list(leaf.b);\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  leaf u();\n"
      "  initial begin : top_blk\n"
      "  end\n"
      "endmodule\n";
  EXPECT_EQ(ListingWithoutAReport(kSrc),
            Listing("named block t.top_blk", kSrc, 9, 10) +
                Listing("named block t.u.b", kSrc, 2, 5));
}

TEST(OptionalListSim, AParameterOrAPackageNameIsRejected) {
  const std::string kSrc =
      "package pk;\n"
      "endpackage\n"
      "module t;\n"
      "  parameter P = 1;\n"
      "  initial begin\n"
      "    $list(t);\n"
      "    $list(t.P);\n"
      "    $list(pk);\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCapture(kSrc, f), Listing("module t", kSrc, 3, 10));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), NamesNone("t.P"), 7, "D.6"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), NamesNone("pk"), 8, "D.6"));
}

TEST(OptionalListSim, AnInstanceOfNoModuleOrAGenerateBlockIsRejected) {
  const std::string kSrc =
      "interface ifc;\n"
      "endinterface\n"
      "checker chk;\n"
      "endchecker\n"
      "program p;\n"
      "endprogram\n"
      "module t;\n"
      "  ifc u();\n"
      "  chk c1();\n"
      "  if (1) begin : g\n"
      "    int gv;\n"
      "  end\n"
      "  initial begin\n"
      "    $list(t.u);\n"
      "    $list(t.c1);\n"
      "    $list(t.g);\n"
      "    $list(p);\n"
      "    $list(t);\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(kSrc, f), Listing("module t", kSrc, 7, 20));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), NamesNone("t.u"), 14, "D.6"));
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), NamesNone("t.c1"), 15, "D.6"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), NamesNone("t.g"), 16, "D.6"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), NamesNone("p"), 17, "D.6"));
}

TEST(OptionalListSim, TheListingIsWrittenToTheOutput) {
  const std::string kSrc =
      "module listed_top;\n"
      "  initial begin : inner_blk\n"
      "    $list;\n"
      "    $scope(listed_top.inner_blk);\n"
      "    $list;\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  auto* design = ElaborateSrc(kSrc, f);
  ASSERT_NE(design, nullptr);
  CaptureStdout();
  LowerAndRun(design, f);
  EXPECT_EQ(GetCapturedStdout(),
            Listing("module listed_top", kSrc, 1, 7) +
                Listing("named block listed_top.inner_blk", kSrc, 2, 6));
}

constexpr std::string_view kListExchangeKey = "list-exchange-key";

TEST(OptionalListSim, AProtectedModuleListsNoneOfItsText) {
  const std::string kAuthored =
      "`pragma protect begin\n"
      "module secret;\n"
      "  int hidden_count;\n"
      "endmodule\n"
      "`pragma protect end\n"
      "module clear;\n"
      "  int shown_count;\n"
      "endmodule\n"
      "module t;\n"
      "  secret u();\n"
      "  clear c();\n"
      "  initial begin\n"
      "    $list(t.u);\n"
      "    $list(t.c);\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  std::ostringstream captured;
  std::streambuf* old_buf = std::cout.rdbuf(captured.rdbuf());
  RunUnderKey(EncryptEnvelopes(kAuthored, kListExchangeKey), kListExchangeKey,
              f);
  std::cout.rdbuf(old_buf);
  EXPECT_EQ(captured.str(),
            "module t.u\n" + Listing("module t.c", kAuthored, 6, 8));
}

constexpr const char* kListForm =
    "$list is written as a task statement with no argument or with one "
    "hierarchical name, and this call is not";

TEST(OptionalListForm, TwoArgumentsAreReported) {
  ExpectOnlyTheMalformedCallReported("$list(t)", "$list(t, t)", kListForm,
                                     "D.6");
}

TEST(OptionalListForm, AnEmptyArgumentListIsReported) {
  ExpectOnlyTheMalformedCallReported("$list", "$list()", kListForm, "D.6");
}

TEST(OptionalListForm, AnArgumentThatIsNoNameIsReported) {
  for (const char* malformed :
       {"$list(1 + 2)", "$list(\"t\")", "$list((t))", "$list(t.v[1:0])",
        "$list($unit::v)", "$list($unit::v.x)", "$list($unit::v[0])"}) {
    ExpectOnlyTheMalformedCallReported("$list(t)", malformed, kListForm, "D.6");
  }
}

TEST(OptionalListForm, AFunctionNamedThroughItsPackageIsReported) {
  const std::string kSrc =
      "package pk;\n"
      "  function void f;\n"
      "  endfunction\n"
      "endpackage\n"
      "module t;\n"
      "  initial begin : blk\n"
      "    $list(t.blk);\n"
      "    $list(pk::f);\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  RunCapture(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kListForm, 8, "D.6"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kListForm, 7, "D.6"));
}

TEST(OptionalListForm, UseAsAFunctionIsReported) {
  ExpectOnlyTheMalformedCallReported("$list", "v = $list", kListForm, "D.6");
  ExpectOnlyTheMalformedCallReported("$list(t)", "v = $list(t)", kListForm,
                                     "D.6");
}

TEST(OptionalListForm, AnOperandOutsideAProcedureIsReported) {
  const std::string kSrc =
      "module t;\n"
      "  wire w;\n"
      "  int v = $list;\n"
      "  assign w = $list;\n"
      "  initial $list;\n"
      "endmodule\n";
  SimFixture f;
  RunCapture(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kListForm, 3, "D.6"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kListForm, 4, "D.6"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kListForm, 5, "D.6"));
}

TEST(OptionalListForm, AMalformedCallIsReportedWhereverItIsWritten) {
  const char* const kDesigns[] = {
      "module t;\n"
      "  task tk;\n"
      "    $list;\n"
      "    $list();\n"
      "  endtask\n"
      "  initial tk();\n"
      "endmodule\n",
      "module t;\n"
      "  function void fn;\n"
      "    $list;\n"
      "    $list();\n"
      "  endfunction\n"
      "  initial fn();\n"
      "endmodule\n",
      "module t;\n"
      "  class C;\n"
      "    function void m;\n"
      "      $list;\n"
      "      $list();\n"
      "    endfunction\n"
      "  endclass\n"
      "endmodule\n",
      "module t;\n"
      "  if (1) begin : g\n"
      "    initial begin\n"
      "      $list;\n"
      "      $list();\n"
      "    end\n"
      "  end\n"
      "endmodule\n",
      "module t;\n"
      "  if (1) begin : g\n"
      "    task gt;\n"
      "      $list;\n"
      "      $list();\n"
      "    endtask\n"
      "  end\n"
      "endmodule\n",
      "module t;\n"
      "  if (1) begin : g\n"
      "    class C;\n"
      "      function void m;\n"
      "        $list;\n"
      "        $list();\n"
      "      endfunction\n"
      "    endclass\n"
      "  end\n"
      "endmodule\n",
      "interface ifc;\n"
      "  initial begin\n"
      "    $list;\n"
      "    $list();\n"
      "  end\n"
      "endinterface\n"
      "module t;\n"
      "  ifc u();\n"
      "endmodule\n",
      "module t;\n"
      "endmodule\n"
      "program p;\n"
      "  initial begin\n"
      "    $list;\n"
      "    $list();\n"
      "  end\n"
      "endprogram\n",
      "package pk;\n"
      "  function void show;\n"
      "    $list;\n"
      "    $list();\n"
      "  endfunction\n"
      "endpackage\n"
      "module t;\n"
      "endmodule\n",
      "package pk;\n"
      "  class C;\n"
      "    function void show;\n"
      "      $list;\n"
      "      $list();\n"
      "    endfunction\n"
      "  endclass\n"
      "endpackage\n"
      "module t;\n"
      "endmodule\n",
      "function void show;\n"
      "  $list;\n"
      "  $list();\n"
      "endfunction\n"
      "module t;\n"
      "endmodule\n",
      "class C;\n"
      "  function void show;\n"
      "    $list;\n"
      "    $list();\n"
      "  endfunction\n"
      "endclass\n"
      "module t;\n"
      "endmodule\n",
      "checker chk;\n"
      "  final begin\n"
      "    $list;\n"
      "    $list();\n"
      "  end\n"
      "endchecker\n"
      "module t;\n"
      "  chk c1();\n"
      "endmodule\n",
      "module m #(parameter int P = 0);\n"
      "  if (P) begin : g\n"
      "    initial begin\n"
      "      $list;\n"
      "      $list();\n"
      "    end\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  m #(0) a();\n"
      "  m #(1) b();\n"
      "endmodule\n",
  };
  for (const char* src : kDesigns) {
    const std::string kSrc = src;
    SimFixture f;
    RunCaptureAllTops(kSrc, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kListForm,
                              LineHolding(kSrc, "$list();"), "D.6"))
        << kSrc;
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kListForm,
                               LineHolding(kSrc, "$list;"), "D.6"))
        << kSrc;
  }
}

TEST(OptionalListForm, AMalformedCallBesideAnInstanceOfNoDefinitionIsReported) {
  const std::string kSrc =
      "module t;\n"
      "  nosuch u();\n"
      "  initial begin\n"
      "    $list;\n"
      "    $list();\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  ElaborateSrc(kSrc, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kListForm, 5, "D.6"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), kListForm, 4, "D.6"));
}

}  // namespace
