#include <gtest/gtest.h>

#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

struct UsedType {
  std::string_view outer;
  std::string_view use;
};

struct MisusedType {
  UsedType type;
  std::string_view message;
  std::string_view clause;
};

std::vector<std::string> NamedInEachWay(const UsedType& type) {
  constexpr std::string_view kBefore[] = {
      "\nmodule top; typedef T T;\n",
      "\nmodule top; if (1) begin : g typedef T T;\n",
      "\nmodule top; typedef $unit::T T;\n",
      "\nmodule top; typedef $unit::T U; typedef U T;\n",
  };
  std::vector<std::string> sources;
  for (const std::string_view kOpening : kBefore) {
    std::string source(type.outer);
    source += kOpening;
    source += type.use;
    source += kOpening.find("begin") == std::string_view::npos
                  ? "\nendmodule\n"
                  : "\nend endmodule\n";
    sources.push_back(source);
  }
  return sources;
}

void ExpectReported(const std::string& source, const MisusedType& misused) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f);
  EXPECT_TRUE(
      ReportedError(f.diag.Diagnostics(), misused.message, 3, misused.clause));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

void ExpectAccepted(const std::string& source) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f);
  EXPECT_FALSE(f.has_errors);
}

TEST(TypedefNamedLikeItsType, AMemberItsTypeLacksIsReported) {
  constexpr MisusedType kMisused[] = {
      {{"typedef int e; typedef e T;",
        "T v; initial $display(\"%0d\", v.len());"},
       "'len' is not a built-in method of the integral or real value 'v'",
       "23.7"},
      {{"typedef struct {int a;} e; typedef e T;",
        "T v; initial $display(\"%0d\", v.zz);"},
       "structure 'T' has no member named 'zz'",
       "23.7"},
      {{"typedef string e; typedef e T;",
        "T s; initial $display(\"%s\", s.nosuch());"},
       "'nosuch' is not a built-in method of the string 's'",
       "6.16"},
      {{"typedef enum {A, B} e; typedef e T;",
        "T v; initial $display(\"%0d\", v.len());"},
       "'len' is not a built-in method of the enumeration 'v'",
       "6.19.5"},
      {{"typedef event e; typedef e T;",
        "T v; initial $display(\"%0d\", v.nosuch());"},
       "'nosuch' is not a built-in method of the event 'v'",
       "15.5.3"},
      {{"class C; int x; endclass typedef C e; typedef e T;",
        "T c = new; initial $display(\"%0d\", c.nosuch);"},
       "class 'C' has no member named 'nosuch'",
       "8.5"},
      {{"class C; int x; endclass typedef C e; typedef e T;",
        "T q [$]; initial $display(\"%0d\", q[0].nosuch);"},
       "class 'C' has no member named 'nosuch'",
       "8.5"},
      {{"typedef string e; typedef e T;",
        "T q [$]; initial $display(\"%s\", q.sum());"},
       "array reduction method 'sum' reduces values of a type its operation is "
       "not defined for",
       "7.12.3"},
  };
  for (const MisusedType& misused : kMisused) {
    for (const std::string& source : NamedInEachWay(misused.type))
      ExpectReported(source, misused);
  }
}

TEST(TypedefNamedLikeItsType, AMemberItsTypeHasIsAccepted) {
  constexpr UsedType kUsed[] = {
      {"typedef struct {int a;} e; typedef e T;",
       "T v; initial $display(\"%0d\", v.a);"},
      {"typedef string e; typedef e T;",
       "T s; initial $display(\"%0d\", s.len());"},
      {"typedef enum {A, B} e; typedef e T;",
       "T v; initial $display(\"%s\", v.name());"},
      {"typedef event e; typedef e T;", "T v; initial wait (v.triggered);"},
      {"class C; int x; endclass typedef C e; typedef e T;",
       "T c = new; initial $display(\"%0d\", c.x);"},
      {"class C; int x; endclass typedef C e; typedef e T;",
       "T q [$]; initial $display(\"%0d\", q[0].x);"},
      {"typedef int e; typedef e T;",
       "T q [$]; initial $display(\"%0d\", q.sum());"},
  };
  for (const UsedType& used : kUsed) {
    for (const std::string& source : NamedInEachWay(used))
      ExpectAccepted(source);
  }
}

constexpr std::string_view kSecondDeclarations[] = {
    "int T;",
    "int a, T;",
    "wire [1:0] T;",
    "typedef int T;",
    "function void T(); endfunction",
    "class T; endclass",
    "leaf T();",
};

TEST(TypedefNamedLikeItsType, ASecondDeclarationOfItsNameIsReported) {
  constexpr std::string_view kOuter[] = {
      "typedef logic [4:0] T; module leaf; endmodule\nmodule top;",
      "module leaf; endmodule\nmodule top #(parameter type T = int);",
  };
  for (const std::string_view kBefore : kOuter) {
    for (const std::string_view kSecond : kSecondDeclarations) {
      std::string source(kBefore);
      source += " if (1) begin : g typedef T T;\n";
      source += kSecond;
      source += "\nend endmodule\n";
      ExpectReported(source, {{}, "redeclaration of 'T'", "23.9"});
    }
  }
}

TEST(TypedefNamedLikeItsType, AnotherDeclarationBesideItIsAccepted) {
  constexpr std::string_view kSources[] = {
      "typedef logic [4:0] T;\nmodule top; if (1) begin : g typedef T T;"
      " int a; T v; end if (1) begin : h int T; end endmodule\n",
      "module leaf; endmodule\nmodule top #(parameter type T = int);"
      " if (1) begin : g typedef T T; class C; endclass leaf l(); T v; end"
      " endmodule\n",
      "typedef logic [4:0] T;\nmodule top; if (1) begin : g typedef T U;"
      " int T; U v; end endmodule\n",
  };
  for (const std::string_view kSource : kSources)
    ExpectAccepted(std::string(kSource));
}

TEST(TypedefNamedLikeItsType, ASecondDeclarationInItsPackageIsReported) {
  const std::string kSource =
      "typedef logic [4:0] T;\n"
      "package p; typedef T T;\n"
      "int T; endpackage\n"
      "module top; endmodule\n";
  ExpectReported(kSource, {{}, "redeclaration of 'T' in package 'p'", "3.13"});
}

}  // namespace
