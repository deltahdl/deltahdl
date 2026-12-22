#include <gtest/gtest.h>

#include <string>
#include <utility>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string MethodWithDefaults(const std::string& type,
                               const std::string& prototype,
                               const std::string& body) {
  return "parameter int K = 5;\n"
         "typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;\n"
         "function automatic int g(int x, int y); return x - y; endfunction\n"
         "class C;\n"
         "  extern function int foo(" +
         type + " a = " + prototype +
         ");\n"
         "endclass\n"
         "function int C::foo(" +
         type + " a = " + body +
         ");\n"
         "  return 1;\n"
         "endfunction\n"
         "module m;\n"
         "endmodule\n";
}

void ExpectOnlyTheSameDefaultAccepted(const std::string& type,
                                      const std::string& prototype,
                                      const std::string& body) {
  EXPECT_TRUE(ElabOk(MethodWithDefaults(type, prototype, prototype)))
      << prototype;
  ElabFixture f;
  ElaborateSrc(MethodWithDefaults(type, prototype, body), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "syntactically identical to the prototype", 7,
                            "8.24"))
      << prototype << " against " << body;
}

TEST(OutOfBlockDefaultElaboration, EveryPartOfTheDefaultIsCompared) {
  const std::pair<const char*, const char*> kDefaults[] = {
      {"{4'd1, 4'd2}", "{4'd2, 4'd1}"},
      {"{4'd1, 4'd2}", "{4'd1, 4'd2, 4'd0}"},
      {"{2{4'd1}}", "{3{4'd1}}"},
      {"K[3:2]", "K[3:1]"},
      {"K[3:2]", "K[3]"},
      {"K[3]", "K[3:2]"},
      {"K[3-:2]", "K[3+:2]"},
      {"g(1, 2)", "g(1, 3)"},
      {"g(.x(1), .y(2))", "g(.y(1), .x(2))"},
      {"1 + 2", "1 - 2"},
      {"5", "(5)"},
  };
  for (const auto& [kPrototype, kBody] : kDefaults) {
    ExpectOnlyTheSameDefaultAccepted("int", kPrototype, kBody);
  }
}

TEST(OutOfBlockDefaultElaboration, ATypeInTheDefaultIsCompared) {
  const std::pair<const char*, const char*> kDefaults[] = {
      {"$bits(type(int))", "$bits(type(byte))"},
      {"$bits(type(int))", "$bits(type(int'(1)))"},
      {"$bits(type(int'(1)))", "$bits(type(int))"},
      {"$bits(type(int))", "$bits(type(int signed))"},
      {"$bits(type(logic [3:0]))", "$bits(type(logic [7:0]))"},
      {"$bits(type(struct packed { logic [1:0] v; }))",
       "$bits(type(struct packed { logic [2:0] v; }))"},
      {"$bits(type(struct packed { int v; }))",
       "$bits(type(struct packed { int signed v; }))"},
  };
  for (const auto& [kPrototype, kBody] : kDefaults) {
    ExpectOnlyTheSameDefaultAccepted("int", kPrototype, kBody);
  }
}

TEST(OutOfBlockDefaultElaboration, AnAssignmentPatternsKeysAreCompared) {
  ExpectOnlyTheSameDefaultAccepted("pair_t", "'{hi: 4'd1, lo: 4'd2}",
                                   "'{lo: 4'd1, hi: 4'd2}");
}

TEST(OutOfBlockDefaultElaboration, SpacesAndCommentsAreNoPartOfTheDefault) {
  EXPECT_TRUE(
      ElabOk(MethodWithDefaults("int", "K + 1", "K /* one more */  +1")));
}

TEST(OutOfBlockDefaultElaboration, DefaultsOfFormalsInTheBodyAreCompared) {
  const std::string kPrototype =
      "class C;\n"
      "  extern function int foo(int a = {4'd1, 4'd2}, int b = 3);\n"
      "endclass\n"
      "function int C::foo;\n"
      "  input int a = {4'd1, 4'd2};\n";
  const std::string kTail =
      "  return 1;\n"
      "endfunction\n"
      "module m;\n"
      "endmodule\n";
  EXPECT_TRUE(ElabOk(kPrototype + "  input int b = 3;\n" + kTail));
  ElabFixture f;
  ElaborateSrc(kPrototype + "  input int b = 4;\n" + kTail, f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "argument 'b' has a default value that is not "
                            "syntactically identical to the prototype",
                            4, "8.24"));
}

TEST(OutOfBlockDefaultElaboration, AReturnTypeOfAnotherClassKeepsItsScope) {
  EXPECT_TRUE(
      ElabOk("class D;\n"
             "  typedef int T;\n"
             "endclass\n"
             "class C;\n"
             "  extern function D::T f();\n"
             "endclass\n"
             "function D::T C::f();\n"
             "  return 1;\n"
             "endfunction\n"
             "module m;\n"
             "endmodule\n"));
}

}  // namespace
