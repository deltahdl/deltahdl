#include <gtest/gtest.h>

#include <cstddef>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr std::string_view kNamesake = "{NS}";
constexpr std::string_view kStatement = "{STMT}";

constexpr const char* kStatementPlaces[] = {
    "module m;\n  {NS}\n  int x;\n  initial begin\n    {STMT}\n  end\n"
    "endmodule\n",
    "interface i;\n  {NS}\n  int x;\n  initial begin\n    {STMT}\n  end\n"
    "endinterface\nmodule m;\n  i u();\nendmodule\n",
    "program p;\n  {NS}\n  int x;\n  initial begin\n    {STMT}\n  end\n"
    "endprogram\nmodule m;\n  p u();\nendmodule\n",
    "module m;\n  int x;\n  if (1) begin : g\n    {NS}\n    initial begin\n"
    "      {STMT}\n    end\n  end\nendmodule\n",
    "module m;\n  {NS}\n  int x;\n  task automatic tk;\n    {STMT}\n"
    "  endtask\nendmodule\n",
    "class C;\n  {NS}\n  int x;\n  task tk;\n    {STMT}\n  endtask\n"
    "endclass\nmodule m;\nendmodule\n"};

constexpr const char* kOperandPlaces[] = {
    kStatementPlaces[0], kStatementPlaces[1], kStatementPlaces[2],
    kStatementPlaces[3], kStatementPlaces[4]};

constexpr const char* kFinalPlaces[] = {
    "module m;\n  {NS}\n  {STMT}\nendmodule\n",
    "interface i;\n  {NS}\n  {STMT}\nendinterface\nmodule m;\n  i u();\n"
    "endmodule\n"};

constexpr const char* kAlwaysPlaces[] = {
    kFinalPlaces[0], kFinalPlaces[1],
    "module m;\n  if (1) begin : g\n    {NS}\n    {STMT}\n  end\n"
    "endmodule\n"};

struct NamesakeCase {
  const char* judged_unit;
  const char* judged_namesake;
  const char* passed_unit;
  const char* passed_namesake;
  const char* statement;
  std::string_view message;
  std::string_view subclause;
};

std::string Filled(std::string text, std::string_view marker,
                   std::string_view with) {
  text.replace(text.find(marker), marker.size(), with);
  return text;
}

std::string Placed(std::string_view place, std::string_view unit,
                   std::string_view namesake, std::string_view statement) {
  return std::string(unit) +
         Filled(Filled(std::string(place), kNamesake, namesake), kStatement,
                statement);
}

template <std::size_t N>
void ExpectErrorDecidedByTheUnit(const char* const (&places)[N],
                                 const NamesakeCase& c) {
  for (const char* place : places) {
    const std::string kJudged =
        Placed(place, c.judged_unit, c.judged_namesake, c.statement);
    ElabFixture f;
    ElaborateSrc(kJudged, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), c.message,
                              LineHolding(kJudged, c.statement), c.subclause))
        << kJudged;
    const std::string kPassed =
        Placed(place, c.passed_unit, c.passed_namesake, c.statement);
    EXPECT_TRUE(ElabOk(kPassed)) << kPassed;
  }
}

template <std::size_t N>
void ExpectWarningDecidedByTheUnit(const char* const (&places)[N],
                                   const NamesakeCase& c) {
  for (const char* place : places) {
    const std::string kJudged =
        Placed(place, c.judged_unit, c.judged_namesake, c.statement);
    ElabFixture warned;
    EXPECT_TRUE(ElabOk(kJudged, warned)) << kJudged;
    EXPECT_TRUE(ReportedWarning(warned.diag.Diagnostics(), c.message,
                                LineHolding(kJudged, c.statement), c.subclause))
        << kJudged;
    const std::string kPassed =
        Placed(place, c.passed_unit, c.passed_namesake, c.statement);
    ElabFixture silent;
    EXPECT_TRUE(ElabOk(kPassed, silent)) << kPassed;
    EXPECT_FALSE(ReportedWarning(silent.diag.Diagnostics(), c.message,
                                 LineHolding(kPassed, c.statement),
                                 c.subclause))
        << kPassed;
  }
}

TEST(UnitScopedSubroutineCalls, ArgumentsAreBoundToTheUnitsFunction) {
  ExpectErrorDecidedByTheUnit(
      kStatementPlaces,
      {"function int uf(int a); return a; endfunction\n",
       "function int uf(int a, int b); return a + b; endfunction",
       "function int uf(int a, int b); return a + b; endfunction\n",
       "function int uf(int a); return a; endfunction", "x = $unit::uf(1, 2);",
       "too many arguments to 'uf'", "13.5"});
}

TEST(UnitScopedSubroutineCalls, OmittedParenthesesAreJudgedByTheUnitsFunction) {
  ExpectErrorDecidedByTheUnit(
      kStatementPlaces,
      {"function int uf(); return 1; endfunction\n",
       "function void uf(); endfunction", "function void uf(); endfunction\n",
       "function int uf(); return 1; endfunction", "$unit::uf;",
       "cannot omit parentheses in call to nonvoid function", "13.5.5"});
}

TEST(UnitScopedSubroutineCalls, ADiscardedValueIsJudgedByTheUnitsFunction) {
  ExpectWarningDecidedByTheUnit(
      kStatementPlaces,
      {"function int uf(); return 1; endfunction\n",
       "function void uf(); endfunction", "function void uf(); endfunction\n",
       "function int uf(); return 1; endfunction", "$unit::uf();",
       "return value of nonvoid function 'uf' is discarded", "13.4.1"});
}

TEST(UnitScopedSubroutineCalls, AnEventExpressionIsJudgedByTheUnitsSubroutine) {
  ExpectErrorDecidedByTheUnit(
      kStatementPlaces,
      {"task ut; endtask\n", "function bit ut(); return 1; endfunction",
       "function bit ut(); return 1; endfunction\n", "task ut; endtask",
       "@($unit::ut());", "task 'ut' cannot be called in an event expression",
       "9.4.2"});
}

TEST(UnitScopedSubroutineCalls, AnOperandIsJudgedByTheUnitsSubroutine) {
  ExpectErrorDecidedByTheUnit(
      kOperandPlaces,
      {"task ut; endtask\n", "function int ut(); return 1; endfunction",
       "function int ut(); return 1; endfunction\n", "task ut; endtask",
       "x = $unit::ut() + 1;",
       "is enabled from a statement and cannot be an operand", "13.3"});
}

TEST(UnitScopedSubroutineCalls, AFinalProcedureIsJudgedByTheUnitsSubroutine) {
  ExpectErrorDecidedByTheUnit(
      kFinalPlaces,
      {"task ut; endtask\n", "function void ut(); endfunction",
       "function void ut(); endfunction\n", "task ut; endtask",
       "final $unit::ut();", "final procedure enables task", "9.2.3"});
}

TEST(UnitScopedSubroutineCalls, AnAlwaysProcedureIsJudgedByTheUnitsSubroutine) {
  ExpectWarningDecidedByTheUnit(
      kAlwaysPlaces,
      {"function void ut(); endfunction\n", "task ut; #1; endtask",
       "task ut; #1; endtask\n", "function void ut(); endfunction",
       "always $unit::ut();", "always block has no timing control", "9.2.2.1"});
}

TEST(UnitScopedMethodCalls, AnIntegralVariableOfTheUnitHasNoMethod) {
  ExpectErrorDecidedByTheUnit(
      kStatementPlaces,
      {.judged_unit = "class K;\n  task t;\n  endtask\nendclass\nint h;\n",
       .judged_namesake = "K h;",
       .passed_unit = "class K;\n  task t;\n  endtask\nendclass\nK h;\n",
       .passed_namesake = "int h;",
       .statement = "$unit::h.t();",
       .message =
           "'t' is not a built-in method of the integral or real value 'h'",
       .subclause = "23.7"});
}

TEST(UnitScopedMethodCalls, AQueueMethodIsJudgedByTheUnitsVariable) {
  ExpectErrorDecidedByTheUnit(
      kStatementPlaces,
      {.judged_unit = "int q;\n",
       .judged_namesake = "int q [$];",
       .passed_unit = "int q [$];\n",
       .passed_namesake = "int q;",
       .statement = "x = $unit::q.size();",
       .message =
           "'size' is not a built-in method of the integral or real value 'q'",
       .subclause = "23.7"});
}

TEST(UnitScopedMethodCalls, AReductionIsJudgedByTheUnitsVariable) {
  ExpectErrorDecidedByTheUnit(
      kStatementPlaces,
      {.judged_unit = "int h;\n",
       .judged_namesake = "int h [4];",
       .passed_unit = "int h [4];\n",
       .passed_namesake = "int h;",
       .statement = "x = $unit::h.sum();",
       .message =
           "'sum' is not a built-in method of the integral or real value 'h'",
       .subclause = "23.7"});
}

TEST(UnitScopedMethodCalls, ATraversalIsJudgedByTheUnitsArray) {
  ExpectErrorDecidedByTheUnit(
      kStatementPlaces,
      {.judged_unit = "int a [string];\n",
       .judged_namesake = "int a [int];",
       .passed_unit = "int a [int];\n",
       .passed_namesake = "int a [string];",
       .statement = "void'($unit::a.first(x));",
       .message = "traversal method 'first' argument is not assignment "
                  "compatible with the index type",
       .subclause = "7.9.8"});
}

TEST(UnitScopedMethodCalls, AUnitsQueueIsNotJudgedByItsNamesakesKind) {
  for (const char* place : kStatementPlaces) {
    EXPECT_TRUE(ElabOk(
        Placed(place, "int q [$];\n", "int q [2];", "$unit::q.push_back(1);")))
        << place;
  }
}

constexpr const char* kShadowingScopes[] = {
    "module m;\n  int {V};\n  int x;\n  initial begin\n    {S}\n  end\n"
    "endmodule\n",
    "module m;\n  int x;\n  initial begin\n    automatic int {V};\n    {S}\n"
    "  end\nendmodule\n",
    "module m;\n  int x;\n  if (1) begin : g\n    int {V};\n    initial begin\n"
    "      {S}\n    end\n  end\nendmodule\n"};

std::string ShadowedCall(std::string_view scope, std::string_view name,
                         std::string_view statement) {
  std::string text =
      "task ut; endtask\nfunction int uf(); return 1; endfunction\n" +
      std::string(scope);
  text.replace(text.find("{V}"), 3, name);
  return text.replace(text.find("{S}"), 3, statement);
}

TEST(UnitScopedSubroutineCalls, AVariableOfTheScopeDoesNotHideTheUnits) {
  for (std::string_view scope : kShadowingScopes) {
    EXPECT_TRUE(ElabOk(ShadowedCall(scope, "ut", "$unit::ut();"))) << scope;
    EXPECT_TRUE(ElabOk(ShadowedCall(scope, "ut", "$unit::ut;"))) << scope;
    EXPECT_TRUE(ElabOk(ShadowedCall(scope, "uf", "x = $unit::uf();"))) << scope;
    EXPECT_TRUE(ElabOk(ShadowedCall(scope, "uf", "void'($unit::uf());")))
        << scope;
  }
}

TEST(UnitScopedSubroutineCalls, TheBareNameStillNamesTheScopesVariable) {
  for (std::string_view scope : kShadowingScopes) {
    const std::string kSource = ShadowedCall(scope, "ut", "ut();");
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "'ut' names a variable or a net, and a call "
                              "names a task or a function",
                              LineHolding(kSource, "ut();"), "A.8.2"))
        << scope;
  }
}

TEST(UnitScopedSubroutineCalls, AVariableOfTheUnitIsNotCalled) {
  ElabFixture f;
  ElaborateSrc(
      "int v;\nmodule m;\n  task v; endtask\n  initial $unit::v();\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "'v' names a variable or a net, and a call names a "
                            "task or a function",
                            4, "A.8.2"));
}

}  // namespace
