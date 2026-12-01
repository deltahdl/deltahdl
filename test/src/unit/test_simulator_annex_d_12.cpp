#include <gtest/gtest.h>

#include <string>

#include "fixture_simulator.h"
#include "helpers_annex_d_call_forms.h"

using namespace delta;

namespace {

constexpr const char* kListedDesign =
    "module child;\n"
    "  task tk; endtask\n"
    "endmodule\n"
    "module t;\n"
    "  child c1();\n"
    "  task tt; endtask\n"
    "  initial begin : blk\n"
    "    begin : inner end\n"
    "    %s\n"
    "  end\n"
    "endmodule\n";

std::string ListedDesignWith(const std::string& calls) {
  std::string src = kListedDesign;
  src.replace(src.find("%s"), 2, calls);
  return src;
}

TEST(OptionalShowScopesSim, ListsTheScopesAtTheCurrentLevel) {
  SimFixture f;
  std::string out = RunCapture(ListedDesignWith("$showscopes;"), f);
  EXPECT_EQ(out, "t.blk\nt.c1\nt.tt\n");
}

TEST(OptionalShowScopesSim, ANonzeroArgumentListsEveryScopeBelow) {
  SimFixture f;
  std::string out = RunCapture(ListedDesignWith("$showscopes(1);"), f);
  EXPECT_EQ(out, "t.blk\nt.blk.inner\nt.c1\nt.c1.tk\nt.tt\n");
}

TEST(OptionalShowScopesSim, AZeroArgumentListsTheCurrentLevelAlone) {
  SimFixture f;
  std::string out = RunCapture(ListedDesignWith("$showscopes(0);"), f);
  EXPECT_EQ(out, "t.blk\nt.c1\nt.tt\n");
}

TEST(OptionalShowScopesSim, ListsTheLevelOfTheScopeSetByScope) {
  SimFixture f;
  std::string out =
      RunCapture(ListedDesignWith("$scope(t.c1); $showscopes;"), f);
  EXPECT_EQ(out, "t.c1.tk\n");
}

TEST(OptionalShowScopesSim, ListsTheLevelOfANamedBlockSetByScope) {
  SimFixture f;
  std::string out =
      RunCapture(ListedDesignWith("$scope(t.blk); $showscopes;"), f);
  EXPECT_EQ(out, "t.blk.inner\n");
}

TEST(OptionalShowScopesSim, AScopeDefiningNothingListsNothing) {
  SimFixture f;
  std::string out =
      RunCapture(ListedDesignWith("$scope(t.blk.inner); $showscopes(1);"), f);
  EXPECT_EQ(out, "");
}

std::string FunctionDesignWith(const std::string& call) {
  std::string src =
      "module child;\n"
      "  function int fc; return 0; endfunction\n"
      "endmodule\n"
      "module t;\n"
      "  child c1();\n"
      "  function int ft; return 0; endfunction\n"
      "  initial begin : blk\n"
      "    ";
  src += call;
  src += "\n  end\nendmodule\n";
  return src;
}

TEST(OptionalShowScopesSim, FunctionsAreListedAtTheLevelAndBelow) {
  SimFixture level;
  EXPECT_EQ(RunCapture(FunctionDesignWith("$showscopes;"), level),
            "t.blk\nt.c1\nt.ft\n");
  SimFixture below;
  EXPECT_EQ(RunCapture(FunctionDesignWith("$showscopes(1);"), below),
            "t.blk\nt.c1\nt.c1.fc\nt.ft\n");
}

TEST(OptionalShowScopesSim, EveryNonzeroValueListsEveryScopeBelow) {
  for (const char* call :
       {"$showscopes(2);", "$showscopes(-1);", "$showscopes(3 - 2);"}) {
    SimFixture f;
    EXPECT_EQ(RunCapture(ListedDesignWith(call), f),
              "t.blk\nt.blk.inner\nt.c1\nt.c1.tk\nt.tt\n")
        << call;
  }
}

TEST(OptionalShowScopesSim, ANamedForkIsListedAndACallInsideItListsItsLevel) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  task tt; endtask\n"
                       "  initial fork : fk\n"
                       "    begin : inner end\n"
                       "    $showscopes;\n"
                       "  join\n"
                       "endmodule\n",
                       f),
            "t.fk\nt.tt\n");
}

TEST(OptionalShowScopesSim, ACallInATaskListsTheInteractiveLevel) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  task tt;\n"
                       "    begin : tb end\n"
                       "    $showscopes;\n"
                       "  endtask\n"
                       "  initial tt();\n"
                       "endmodule\n",
                       f),
            "t.tt\n");
}

TEST(OptionalShowScopesSim, ACallInAFunctionListsTheInteractiveLevel) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  int r;\n"
                       "  function int ft;\n"
                       "    begin : fb end\n"
                       "    $showscopes;\n"
                       "    return 0;\n"
                       "  endfunction\n"
                       "  initial r = ft();\n"
                       "endmodule\n",
                       f),
            "t.ft\n");
}

TEST(OptionalShowScopesSim, ACallInAProgramListsTheFirstTopModulesLevel) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops("module t;\n"
                              "  task tt; endtask\n"
                              "endmodule\n"
                              "program p;\n"
                              "  task tp; endtask\n"
                              "  initial $showscopes;\n"
                              "endprogram\n",
                              f),
            "t.tt\n");
}

TEST(OptionalShowScopesSim, ACallInAPackageFunctionListsTheInteractiveLevel) {
  SimFixture f;
  EXPECT_EQ(RunCapture("package pk;\n"
                       "  function void show;\n"
                       "    $showscopes;\n"
                       "  endfunction\n"
                       "endpackage\n"
                       "module t;\n"
                       "  task tt; endtask\n"
                       "  initial pk::show();\n"
                       "endmodule\n",
                       f),
            "t.tt\n");
}

TEST(OptionalShowScopesSim, ACallInAClassMethodListsTheInteractiveLevel) {
  SimFixture f;
  EXPECT_EQ(RunCapture("class C;\n"
                       "  function void show;\n"
                       "    $showscopes;\n"
                       "  endfunction\n"
                       "endclass\n"
                       "module t;\n"
                       "  C c = new;\n"
                       "  task tt; endtask\n"
                       "  initial c.show();\n"
                       "endmodule\n",
                       f),
            "t.tt\n");
}

std::string ListedDesignWithVariable(const std::string& value) {
  std::string src = ListedDesignWith("$showscopes(m);");
  std::string decl = "  int m = ";
  decl += value;
  decl += ";\n";
  src.insert(src.find("  task tt;"), decl);
  return src;
}

TEST(OptionalShowScopesSim, AVariableArgumentDecidesByItsValue) {
  SimFixture nonzero;
  EXPECT_EQ(RunCapture(ListedDesignWithVariable("1"), nonzero),
            "t.blk\nt.blk.inner\nt.c1\nt.c1.tk\nt.tt\n");
  SimFixture zero;
  EXPECT_EQ(RunCapture(ListedDesignWithVariable("0"), zero),
            "t.blk\nt.c1\nt.tt\n");
}

std::string KindsDesignWith(const std::string& call) {
  std::string src =
      "interface ifc;\n"
      "  task it; endtask\n"
      "  initial begin : ib\n"
      "  end\n"
      "endinterface\n"
      "checker chk;\n"
      "endchecker\n"
      "module leaf;\n"
      "endmodule\n"
      "module t;\n"
      "  leaf m1();\n"
      "  ifc u();\n"
      "  chk c1();\n"
      "  if (1) begin : g\n"
      "    task gt; endtask\n"
      "    function int gf; return 0; endfunction\n"
      "    initial begin : gb\n"
      "    end\n"
      "  end\n"
      "  task tt;\n"
      "    begin : tb\n"
      "    end\n"
      "  endtask\n"
      "  initial ";
  src += call;
  src += "\nendmodule\n";
  return src;
}

TEST(OptionalShowScopesSim, InstancesOfNoModuleAndGenerateBlocksAreNotListed) {
  SimFixture f;
  EXPECT_EQ(RunCapture(KindsDesignWith("$showscopes;"), f), "t.m1\nt.tt\n");
}

TEST(OptionalShowScopesSim, ScopesInsideOthersAreListedByTheirFullPath) {
  SimFixture f;
  EXPECT_EQ(RunCapture(KindsDesignWith("$showscopes(1);"), f),
            "t.g.gb\nt.g.gf\nt.g.gt\nt.m1\nt.tt\nt.tt.tb\nt.u.ib\nt.u.it\n");
}

TEST(OptionalShowScopesSim, AMethodDefinedOutsideItsClassIsNotListed) {
  SimFixture f;
  EXPECT_EQ(RunCapture("module t;\n"
                       "  class C;\n"
                       "    extern function void m();\n"
                       "  endclass\n"
                       "  function void C::m(); endfunction\n"
                       "  task tt; endtask\n"
                       "  initial $showscopes;\n"
                       "endmodule\n",
                       f),
            "t.tt\n");
}

constexpr const char* kShowScopesForm =
    "$showscopes is written as a task statement with no argument list or with "
    "one integer argument, and this call is not";

TEST(OptionalShowScopesForm, DISABLED_TwoArgumentsAreReported) {
  ExpectOnlyTheMalformedCallReported("$showscopes(1)", "$showscopes(1, 2)",
                                     kShowScopesForm, "D.12");
}

TEST(OptionalShowScopesForm, DISABLED_AnEmptyArgumentListIsReported) {
  ExpectOnlyTheMalformedCallReported("$showscopes", "$showscopes()",
                                     kShowScopesForm, "D.12");
}

}  // namespace
