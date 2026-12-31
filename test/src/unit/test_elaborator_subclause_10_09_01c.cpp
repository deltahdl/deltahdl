#include <gtest/gtest.h>

#include <algorithm>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kSizedByAConstant[] = {
    "module m #(parameter int N = VALUE);\n  int a [N] = '{1, 2, 3};\n"
    "endmodule\n",
    "module m #(parameter int N = VALUE);\n  int a [0:N-1] = '{1, 2, 3};\n"
    "endmodule\n",
    "module m #(parameter int N = VALUE);\n  int a [N:1] = '{1, 2, 3};\n"
    "endmodule\n",
    "module m;\n  parameter N = VALUE;\n  int a [N] = '{1, 2, 3};\n"
    "endmodule\n",
    "module m;\n  localparam int N = VALUE;\n  int a [N] = '{1, 2, 3};\n"
    "endmodule\n",
    "module m #(parameter int K = VALUE - 1);\n  localparam N = K + 1;\n"
    "  int a [N] = '{1, 2, 3};\nendmodule\n",
    "package pk;\n  parameter int N = VALUE;\nendpackage\n"
    "module m;\n  int a [pk::N] = '{1, 2, 3};\nendmodule\n",
    "package pk;\n  parameter int N = VALUE;\nendpackage\n"
    "module m;\n  import pk::*;\n  int a [N] = '{1, 2, 3};\nendmodule\n",
    "package pk;\n  parameter int N = VALUE;\n  int a [N] = '{1, 2, 3};\n"
    "endpackage\nmodule m;\nendmodule\n",
    "parameter int N = VALUE;\nmodule m;\n  int a [N] = '{1, 2, 3};\n"
    "endmodule\n",
    "parameter int N = VALUE;\nint a [N] = '{1, 2, 3};\nmodule m;\n"
    "endmodule\n",
    "module m #(parameter int N = VALUE);\n"
    "  int a [2][N] = '{'{1, 2, 3}, '{1, 2, 3}};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n"
    "  logic [N-1:0] a = '{1'b1, 1'b0, 1'b1};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n"
    "  logic [N-1:0] a [1] = '{'{1'b1, 1'b0, 1'b1}};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n  typedef int A [N];\n"
    "  A a = '{1, 2, 3};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n"
    "  struct { int x; int y [N]; } a = '{1, '{1, 2, 3}};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n"
    "  struct { int x; int y [N]; } a = '{x: 1, y: '{1, 2, 3}};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n  int a [N];\n"
    "  initial a = '{1, 2, 3};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n  int a [N];\n"
    "  initial a <= '{1, 2, 3};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n  int a [N];\n"
    "  assign a = '{1, 2, 3};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n"
    "  wire [7:0] a [N] = '{1, 2, 3};\nendmodule\n",
    "module m #(parameter int N = VALUE);\n  initial begin\n"
    "    automatic int a [N] = '{1, 2, 3};\n  end\nendmodule\n",
    "module m #(parameter int N = VALUE);\n  function automatic void f();\n"
    "    int a [N] = '{1, 2, 3};\n  endfunction\nendmodule\n",
    "module m #(parameter int N = VALUE);\n  typedef int A [N];\n"
    "  initial $display(\"%p\", A'{1, 2, 3});\nendmodule\n",
    "module m #(parameter int N = VALUE);\n"
    "  parameter int A [N] = '{1, 2, 3};\nendmodule\n",
    "module m #(parameter int N = VALUE,\n"
    "           parameter int A [N] = '{1, 2, 3});\nendmodule\n",
    "module c #(parameter int N = VALUE,\n"
    "           parameter int A [N] = '{default: 0});\nendmodule\n"
    "module m;\n  c #(.A('{1, 2, 3})) u();\nendmodule\n",
    "module c #(parameter int N = 9)(input logic [N-1:0] p [1]);\nendmodule\n"
    "module m;\n  c #(VALUE) u('{'{1'b1, 1'b0, 1'b1}});\nendmodule\n",
    "module c #(parameter int N = 9);\n  int a [N] = '{1, 2, 3};\nendmodule\n"
    "module m;\n  c #(.N(VALUE)) u();\nendmodule\n",
    "module c #(parameter int N = 9);\n  int a [N] = '{1, 2, 3};\nendmodule\n"
    "module m;\n  c u();\n  defparam u.N = VALUE;\nendmodule\n",
    "interface i #(parameter int N = VALUE);\n  int a [N] = '{1, 2, 3};\n"
    "endinterface\nmodule m;\n  i u();\nendmodule\n",
    "class c;\n  localparam int N = VALUE;\n  int a [N] = '{1, 2, 3};\n"
    "endclass\nmodule m;\nendmodule\n",
    "module m #(parameter int N = VALUE);\n  class c;\n"
    "    int a [N] = '{1, 2, 3};\n  endclass\nendmodule\n"};

constexpr const char* kSizedByAnInnerConstant[] = {
    "module m #(parameter int N = 9);\n  initial begin\n"
    "    localparam int N = VALUE;\n    automatic int a [N] = '{1, 2, 3};\n"
    "  end\nendmodule\n",
    "module m #(parameter int N = 9);\n  function automatic void f();\n"
    "    localparam int N = VALUE;\n    int a [N] = '{1, 2, 3};\n"
    "  endfunction\nendmodule\n",
    "module m #(parameter int N = 9);\n  class c;\n"
    "    localparam int N = VALUE;\n    int a [N] = '{1, 2, 3};\n"
    "  endclass\nendmodule\n",
    "parameter int N = 9;\nmodule m #(parameter int N = VALUE);\n"
    "  int a [N] = '{1, 2, 3};\nendmodule\n",
    "parameter int N = VALUE;\ntypedef int A [N];\n"
    "module m #(parameter int N = 9);\n  A a = '{1, 2, 3};\nendmodule\n",
    "package pk;\n  parameter int N = VALUE;\n  typedef int A [N];\n"
    "endpackage\nmodule m #(parameter int N = 9);\n"
    "  pk::A a = '{1, 2, 3};\nendmodule\n",
    "parameter int N = VALUE;\ntypedef logic [N-1:0] A;\n"
    "module m #(parameter int N = 9);\n  A a = '{1'b1, 1'b0, 1'b1};\n"
    "endmodule\n"};

constexpr const char* kCountedByAConstant[] = {
    "module m #(parameter int K = VALUE);\n  int a [4] = '{K{0}};\n"
    "endmodule\n",
    "module m;\n  localparam K = VALUE;\n  int a [4] = '{K{0}};\nendmodule\n",
    "package pk;\n  parameter int K = VALUE;\nendpackage\n"
    "module m;\n  int a [4] = '{pk::K{0}};\nendmodule\n",
    "module m #(parameter int K = VALUE);\n"
    "  int a [2][4] = '{'{K{0}}, '{K{0}}};\nendmodule\n",
    "module m #(parameter int K = VALUE);\n"
    "  int a [2][4] = '{2{'{K{0}}}};\nendmodule\n",
    "module m #(parameter int K = VALUE);\n  int a [4];\n"
    "  initial a = '{K{0}};\nendmodule\n",
    "module m #(parameter int K = VALUE);\n  int a [4];\n"
    "  assign a = '{K{0}};\nendmodule\n",
    "module m #(parameter int K = 9);\n  initial begin\n"
    "    localparam int K = VALUE;\n    automatic int a [4] = '{K{0}};\n"
    "  end\nendmodule\n",
    "module c #(parameter int K = 9, parameter int A [4] = '{default: 0});\n"
    "endmodule\nmodule m #(parameter int K = VALUE);\n"
    "  c #(.A('{K{0}})) u();\nendmodule\n",
    "module c #(parameter int K = 9)(input var int p [4]);\nendmodule\n"
    "module m #(parameter int K = VALUE);\n  c u('{K{0}});\nendmodule\n",
    "class c #(parameter int K = 9, parameter int A [4] = '{default: 0});\n"
    "endclass\npackage pk;\n  parameter int K = VALUE;\nendpackage\n"
    "module m;\n  c #(.A('{pk::K{0}})) h;\nendmodule\n"};

constexpr const char* kStructuresCountedByAConstant[] = {
    "module m #(parameter int K = VALUE);\n"
    "  struct { int a; int b; int c; int d; } s = '{K{0}};\nendmodule\n",
    "module m #(parameter int K = VALUE);\n"
    "  struct { int a; int b; int c; int d; } s;\n"
    "  initial s = '{K{0}};\nendmodule\n",
    "module m #(parameter int K = VALUE);\n"
    "  struct { int a; int b; int c; int d; } s;\n"
    "  assign s = '{K{0}};\nendmodule\n",
    "module m #(parameter int K = VALUE);\n"
    "  typedef struct { int a; int b; int c; int d; } S;\n"
    "  S s [1] = '{'{K{0}}};\nendmodule\n",
    "module m #(parameter int K = 9);\n"
    "  typedef struct { int a; int b; int c; int d; } S;\n  initial begin\n"
    "    localparam int K = VALUE;\n    automatic S s = '{K{0}};\n"
    "  end\nendmodule\n",
    "package pk;\n  parameter int K = VALUE;\n"
    "  struct { int a; int b; int c; int d; } s = '{K{0}};\n"
    "endpackage\nmodule m;\nendmodule\n"};

std::string WithValue(std::string source, int value) {
  const std::string kMarker = "VALUE";
  return source.replace(source.find(kMarker), kMarker.size(),
                        std::to_string(value));
}

struct Reported {
  std::string_view message;
  std::string_view subclause;
};

constexpr Reported kArrayReport{
    .message =
        "assignment pattern has 3 elements, but array dimension requires 4",
    .subclause = "10.9.1"};
constexpr Reported kStructureReport{
    .message = "replication supplies 3 values, but struct has 4 members",
    .subclause = "5.10"};

template <typename Sources>
void ExpectJudgedByTheConstant(const Sources& sources, int matching,
                               int differing, const Reported& report) {
  for (const char* source : sources) {
    ElabFixture accepted;
    Elaborate(WithValue(source, matching), accepted);
    EXPECT_FALSE(accepted.has_errors) << source;
    const std::string kSrc = WithValue(source, differing);
    ElabFixture f;
    Elaborate(kSrc, f);
    const std::string kPattern =
        kSrc.contains("'{K") || kSrc.contains("'{pk") ? "{0}}" : "'{1";
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), report.message,
                              LineHolding(kSrc, kPattern), report.subclause))
        << kSrc;
  }
}

TEST(ArrayPatternCounts, AnArraySizedByAConstantTakesOneItemForEachElement) {
  ExpectJudgedByTheConstant(kSizedByAConstant, 3, 4, kArrayReport);
}

TEST(ArrayPatternCounts, TheNearestDeclarationOfTheNameGivesTheSize) {
  ExpectJudgedByTheConstant(kSizedByAnInnerConstant, 3, 4, kArrayReport);
}

TEST(ArrayPatternCounts, AConstantCountsTheItemsOfAReplication) {
  ExpectJudgedByTheConstant(kCountedByAConstant, 4, 3, kArrayReport);
}

TEST(ArrayPatternCounts, AConstantCountsTheMembersAReplicationFills) {
  ExpectJudgedByTheConstant(kStructuresCountedByAConstant, 4, 3,
                            kStructureReport);
}

TEST(ArrayPatternCounts, OnlyTheInstanceWhoseSizeDiffersIsReported) {
  const std::string kSrc =
      "module c #(parameter int N = 3);\n"
      "  int a [N] = '{1, 2, 3};\n"
      "endmodule\n"
      "module m;\n"
      "  c u();\n"
      "  c #(.N(5)) v();\n"
      "endmodule\n";
  ElabFixture f;
  Elaborate(kSrc, f);
  const std::string kReport =
      "assignment pattern has 3 elements, but array dimension requires 5";
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kReport, 2, "10.9.1"));
  EXPECT_EQ(std::ranges::count_if(f.diag.Diagnostics(),
                                  [](const Diagnostic& each) {
                                    return each.severity ==
                                           DiagSeverity::kError;
                                  }),
            1);
}

constexpr const char* kTargetsOfTwoElements[] = {
    "module t;\n  int m [4][2];\n  initial m[1] = '{ITEMS};\nendmodule\n",
    "module t;\n  int c [4];\n  initial c[0:1] = '{ITEMS};\nendmodule\n",
    "module t;\n  int c [4];\n  initial c[1 +: 2] = '{ITEMS};\nendmodule\n",
    "module t;\n  int c [4];\n  initial c[3 -: 2] <= '{ITEMS};\nendmodule\n",
    "module t;\n  int g [3][4];\n  initial g[1][2:3] = '{ITEMS};\nendmodule\n",
    "module t;\n  initial begin\n    int l [2];\n    l = '{ITEMS};\n  end\n"
    "endmodule\n",
    "module t;\n  function automatic void f();\n    int l [4];\n"
    "    l[2:3] = '{ITEMS};\n  endfunction\nendmodule\n",
    "module t;\n  task automatic tk(output int o [2]);\n    o = '{ITEMS};\n"
    "  endtask\nendmodule\n",
    "module t (output int o [2]);\n  initial o = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule t;\n  s_t s;\n"
    "  initial s.a = '{ITEMS};\nendmodule\n",
    "typedef struct { int a [2]; } s_t;\nmodule t;\n  initial begin\n"
    "    s_t s;\n    s.a = '{ITEMS};\n  end\nendmodule\n",
    "class C;\n  int p [2];\nendclass\nmodule t;\n  C c = new;\n"
    "  initial c.p = '{ITEMS};\nendmodule\n",
    "class C;\n  static int p [2];\nendclass\nmodule t;\n"
    "  initial C::p = '{ITEMS};\nendmodule\n",
    "package pk;\n  parameter int N = 2;\n  int pa [N];\nendpackage\n"
    "module t;\n  initial pk::pa = '{ITEMS};\nendmodule\n",
    "module u;\n  int ua [2];\nendmodule\nmodule t;\n  u u1 ();\n"
    "  initial u1.ua = '{ITEMS};\nendmodule\n",
    "interface ifc;\n  int ia [2];\nendinterface\nmodule c (ifc ip);\n"
    "  initial ip.ia = '{ITEMS};\nendmodule\nmodule t;\n  ifc i ();\n"
    "  c u (.ip(i));\nendmodule\n",
    "module t;\n  wire [7:0] w [4];\n  assign w[0:1] = '{ITEMS};\nendmodule\n",
};

std::string WithItems(std::string source, std::string_view items) {
  const std::string kMarker = "ITEMS";
  return source.replace(source.find(kMarker), kMarker.size(), items);
}

TEST(ArrayPatternCounts, TheTargetGivesTheCountWhateverNamesIt) {
  for (const char* source : kTargetsOfTwoElements) {
    ElabFixture accepted;
    Elaborate(WithItems(source, "1, 2"), accepted);
    EXPECT_FALSE(accepted.has_errors) << source;
    const std::string kSrc = WithItems(source, "1, 2, 3");
    ElabFixture f;
    Elaborate(kSrc, f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "assignment pattern has 3 elements, but array dimension requires 2",
        LineHolding(kSrc, "'{1"), "10.9.1"))
        << kSrc;
  }
}

constexpr const char* kPlacesOfTwoElementTargets[] = {
    "package pk;\n  typedef int a2_t [2];\nendpackage\n"
    "module t(output pk::a2_t p);\n  initial p = '{ITEMS};\nendmodule\n",
    "typedef int u2_t [2];\nmodule t;\n  initial begin\n"
    "    static u2_t l;\n    l = '{ITEMS};\n  end\nendmodule\n",
    "package pk;\n  function automatic void f();\n    int l [2];\n"
    "    l = '{ITEMS};\n  endfunction\nendpackage\n",
    "package pk;\n  int pa [2];\n  function automatic void f();\n"
    "    pa = '{ITEMS};\n  endfunction\nendpackage\n",
    "function automatic void f();\n  int l [2];\n  l = '{ITEMS};\n"
    "endfunction\n",
    "class C;\n  int p [2];\n  function void f();\n    p = '{ITEMS};\n"
    "  endfunction\nendclass\n",
    "class C;\n  int p [2];\n  function void f();\n    this.p = '{ITEMS};\n"
    "  endfunction\nendclass\n",
    "class B;\n  int p [2];\nendclass\nclass C extends B;\n"
    "  function void f();\n    p = '{ITEMS};\n  endfunction\nendclass\n",
    "class C;\n  int p [2];\n  extern function void f();\nendclass\n"
    "function void C::f();\n  p = '{ITEMS};\nendfunction\n",
    "class O;\n  class I;\n    int p [2];\n    function void f();\n"
    "      p = '{ITEMS};\n    endfunction\n  endclass\nendclass\n",
    "module t;\n  class D;\n    int q [2];\n    function void f();\n"
    "      q = '{ITEMS};\n    endfunction\n  endclass\nendmodule\n",
    "module t;\n  int a [2];\n  class D;\n    function void f();\n"
    "      a = '{ITEMS};\n    endfunction\n  endclass\nendmodule\n",
    "module t;\n  int a [2];\n  if (1) begin : g\n"
    "    initial a = '{ITEMS};\n  end\nendmodule\n",
    "module t;\n  if (1) begin : g\n    int ga [2];\n"
    "    initial ga = '{ITEMS};\n  end\nendmodule\n",
    "module t;\n  for (genvar i = 0; i < 2; i++) begin : g\n    int ga [2];\n"
    "    initial ga = '{ITEMS};\n  end\nendmodule\n",
    "module t;\n  int a [2];\n  case (1)\n    1: begin : g\n"
    "      initial a = '{ITEMS};\n    end\n  endcase\nendmodule\n",
    "module t;\n  int a [2];\n  if (1) begin : g\n"
    "    function automatic void f();\n      a = '{ITEMS};\n"
    "    endfunction\n  end\nendmodule\n",
    "module t;\n  wire [7:0] w [2];\n  if (1) begin : g\n"
    "    assign w = '{ITEMS};\n  end\nendmodule\n",
};

TEST(ArrayPatternCounts, EveryPlaceChecksAnAssignedPatternsCount) {
  for (const char* source : kPlacesOfTwoElementTargets) {
    ElabFixture accepted;
    Elaborate(WithItems(source, "1, 2"), accepted);
    EXPECT_FALSE(accepted.has_errors) << source;
    const std::string kSrc = WithItems(source, "1, 2, 3");
    ElabFixture f;
    Elaborate(kSrc, f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "assignment pattern has 3 elements, but array dimension requires 2",
        LineHolding(kSrc, "'{1"), "10.9.1"))
        << kSrc;
  }
}

constexpr const char* kTypedefsSeenInTheirScope[] = {
    "package pk;\n  typedef int a2_t [2];\n  function automatic void f();\n"
    "    a2_t l;\n    l = '{ITEMS};\n  endfunction\nendpackage\n",
    "package pk;\n  typedef int a2_t [2];\n  class C;\n    a2_t p;\n"
    "    function void f();\n      p = '{ITEMS};\n    endfunction\n"
    "  endclass\nendpackage\n",
    "package q;\n  typedef int a2_t [2];\nendpackage\n"
    "package pk;\n  import q::*;\n  a2_t pa;\n"
    "  function automatic void f();\n    pa = '{ITEMS};\n  endfunction\n"
    "endpackage\n",
    "package q;\n  typedef int a2_t [2];\nendpackage\n"
    "package pk;\n  import q::a2_t;\n  function automatic void f();\n"
    "    a2_t l;\n    l = '{ITEMS};\n  endfunction\nendpackage\n",
    "package q;\n  typedef int a2_t [2];\nendpackage\n"
    "package pk;\n  import q::*;\n  a2_t pa = '{ITEMS};\nendpackage\n",
    "package q;\n  typedef int a2_t [2];\nendpackage\nimport q::*;\n"
    "function automatic void f();\n  a2_t l;\n  l = '{ITEMS};\nendfunction\n",
    "package q;\n  typedef int a2_t [2];\nendpackage\n"
    "module t;\n  import q::*;\n  a2_t ma;\n  initial ma = '{ITEMS};\n"
    "endmodule\n",
    "package q;\n  typedef int a2_t [2];\nendpackage\n"
    "module t;\n  import q::*;\n  function automatic void f();\n"
    "    a2_t l;\n    l = '{ITEMS};\n  endfunction\nendmodule\n",
    "package q;\n  typedef int a2_t [2];\nendpackage\n"
    "module t;\n  import q::a2_t;\n  a2_t ma = '{ITEMS};\nendmodule\n",
    "package q;\n  typedef int a2_t [3];\nendpackage\n"
    "module t;\n  typedef int a2_t [2];\n  import q::*;\n  a2_t ma;\n"
    "  initial ma = '{ITEMS};\nendmodule\n",
    "package q;\n  typedef int a2_t [3];\nendpackage\n"
    "package pk;\n  import q::*;\n  typedef int a2_t [2];\n"
    "  function automatic void f();\n    a2_t l;\n    l = '{ITEMS};\n"
    "  endfunction\nendpackage\n",
};

TEST(ArrayPatternCounts, ATypedefTheScopeDeclaresOrImportsGivesTheCount) {
  for (const char* source : kTypedefsSeenInTheirScope) {
    ElabFixture accepted;
    Elaborate(WithItems(source, "1, 2"), accepted);
    EXPECT_FALSE(accepted.has_errors) << source;
    const std::string kSrc = WithItems(source, "1, 2, 3");
    ElabFixture f;
    Elaborate(kSrc, f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "assignment pattern has 3 elements, but array dimension requires 2",
        LineHolding(kSrc, "'{1"), "10.9.1"))
        << kSrc;
  }
}

constexpr const char* kTypeKeysThroughVisibleTypedefs[] = {
    "package pk;\n  typedef int word_t;\n  word_t w [int][2];\n"
    "  function automatic void f();\n    w = '{1: '{1: 2, ITEMS: 7}};\n"
    "  endfunction\nendpackage\n",
    "package pk;\n  typedef int word_t;\n  class C;\n"
    "    word_t w [int][2];\n    function void f();\n"
    "      w = '{1: '{1: 2, ITEMS: 7}};\n    endfunction\n  endclass\n"
    "endpackage\n",
    "package q;\n  typedef int word_t;\nendpackage\n"
    "package pk;\n  import q::word_t;\n  word_t w [int][2];\n"
    "  function automatic void f();\n    w = '{1: '{1: 2, ITEMS: 7}};\n"
    "  endfunction\nendpackage\n",
    "package q;\n  typedef int word_t;\nendpackage\n"
    "package pk;\n  import q::*;\n"
    "  word_t w [int][2] = '{1: '{1: 2, ITEMS: 7}};\nendpackage\n",
    "package q;\n  typedef int word_t;\nendpackage\nimport q::*;\n"
    "function automatic void f();\n  word_t w [int][2];\n"
    "  w = '{1: '{1: 2, ITEMS: 7}};\nendfunction\n",
    "package q;\n  typedef int word_t;\nendpackage\n"
    "module t;\n  import q::*;\n  function automatic void f();\n"
    "    word_t w [int][2];\n    w = '{1: '{1: 2, ITEMS: 7}};\n"
    "  endfunction\nendmodule\n",
};

TEST(ArrayPatternCounts, ATypeKeyMatchesATypedefTheScopeDeclaresOrImports) {
  for (const char* source : kTypeKeysThroughVisibleTypedefs) {
    ElabFixture accepted;
    Elaborate(WithItems(source, "int"), accepted);
    EXPECT_FALSE(accepted.has_errors) << WithItems(source, "int");
    const std::string kSrc = WithItems(source, "byte");
    ElabFixture f;
    Elaborate(kSrc, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "keyed array pattern does not cover all elements",
                              LineHolding(kSrc, "'{1:"), "10.9.1"))
        << kSrc;
  }
}

TEST(ArrayPatternCounts, ABranchNotGeneratedIsNotChecked) {
  ElabFixture f;
  Elaborate(
      "module t #(parameter int N = 2);\n"
      "  int a [N];\n"
      "  if (N == 3) begin : g\n"
      "    initial a = '{1, 2, 3};\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

constexpr const char* kChildSizedByN =
    "module c #(parameter int N = 3);\n  int ua [N];\nendmodule\n";

constexpr const char* kHierarchicalTargetsOfTwoElements[] = {
    "module t;\n  c #(.N(2)) u1 ();\n  initial u1.ua = '{ITEMS};\nendmodule\n",
    "module t;\n  c #(.N(2)) u [2] ();\n  initial u[1].ua = '{ITEMS};\n"
    "endmodule\n",
    "module t;\n  c u1 ();\n  defparam u1.N = 2;\n"
    "  initial u1.ua = '{ITEMS};\nendmodule\n",
    "module t #(parameter int M = 2);\n  int a [M];\n"
    "  initial t.a = '{ITEMS};\nendmodule\n",
    "module t;\n  if (1) begin : g\n    int ga [2];\n  end\n"
    "  initial g.ga = '{ITEMS};\nendmodule\n",
    "module t;\n  if (1) begin : g\n    localparam int K = 2;\n"
    "    int ga [K];\n  end\n  initial g.ga = '{ITEMS};\nendmodule\n",
    "module t;\n  for (genvar i = 0; i < 2; i++) begin : f\n"
    "    int fa [i + 1];\n  end\n  initial f[1].fa = '{ITEMS};\nendmodule\n",
    "module t;\n  if (1) begin : g\n    c #(.N(2)) u5 ();\n  end\n"
    "  initial g.u5.ua = '{ITEMS};\nendmodule\n",
    "module t;\n  if (1) begin : g\n    initial u5.ua = '{ITEMS};\n"
    "    c #(.N(2)) u5 ();\n  end\nendmodule\n",
    "module t;\n  c #(.N(2)) u1 ();\n  function automatic void f();\n"
    "    u1.ua = '{ITEMS};\n  endfunction\nendmodule\n",
    "module t;\n  c #(.N(2)) u1 ();\n  if (1) begin : g\n"
    "    function automatic void f();\n      u1.ua = '{ITEMS};\n"
    "    endfunction\n  end\nendmodule\n",
    "module t;\n  c #(.N(2)) u1 ();\n  class D;\n    function void f();\n"
    "      u1.ua = '{ITEMS};\n    endfunction\n  endclass\nendmodule\n",
};

TEST(ArrayPatternCounts, AHierarchicalTargetIsSizedInItsOwnInstance) {
  for (const char* target : kHierarchicalTargetsOfTwoElements) {
    const std::string kSource = std::string(kChildSizedByN) + target;
    ElabFixture accepted;
    Elaborate(WithItems(kSource, "1, 2"), accepted);
    EXPECT_FALSE(accepted.has_errors) << kSource;
    const std::string kSrc = WithItems(kSource, "1, 2, 3");
    ElabFixture f;
    Elaborate(kSrc, f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "assignment pattern has 3 elements, but array dimension requires 2",
        LineHolding(kSrc, "'{1"), "10.9.1"))
        << kSrc;
  }
}

TEST(ArrayPatternCounts, AChildsTypedefIsNotReadThroughItsParentsName) {
  const std::string kSource =
      "module c #(parameter int N = 3);\n"
      "  typedef int pr_t [N];\n"
      "  pr_t ua;\n"
      "endmodule\n"
      "module t;\n"
      "  typedef int pr_t [3];\n"
      "  c #(.N(2)) u1 ();\n"
      "  initial u1.ua = '{ITEMS};\n"
      "endmodule\n";
  ElabFixture accepted;
  Elaborate(WithItems(kSource, "1, 2"), accepted);
  EXPECT_FALSE(accepted.has_errors);
  const std::string kSrc = WithItems(kSource, "1, 2, 3");
  ElabFixture f;
  Elaborate(kSrc, f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "assignment pattern has 3 elements, but array dimension requires 2",
      LineHolding(kSrc, "'{1"), "10.9.1"));
}

constexpr const char* kTargetsSizedWhereTheyAreDeclared[] = {
    "class C;\n  localparam int N = 2;\n  int p [N];\nendclass\nmodule t;\n"
    "  C h;\n  initial h.p = '{ITEMS};\nendmodule\n",
    "class C;\n  localparam int N = 2;\n  int p [N];\n  function void f();\n"
    "    p = '{ITEMS};\n  endfunction\nendclass\n",
    "class C #(int N = 3);\n  int p [N];\nendclass\nmodule t;\n  C #(2) h;\n"
    "  initial h.p = '{ITEMS};\nendmodule\n",
    "class C #(int N = 3);\n  int p [N];\nendclass\nmodule t;\n"
    "  C #(.N(2)) h;\n  initial h.p = '{ITEMS};\nendmodule\n",
    "class C #(int N = 2);\n  int p [N];\nendclass\nmodule t;\n  C h;\n"
    "  initial h.p = '{ITEMS};\nendmodule\n",
    "class B #(int N = 3);\n  int p [N];\nendclass\n"
    "class D extends B #(2);\nendclass\nmodule t;\n  D h;\n"
    "  initial h.p = '{ITEMS};\nendmodule\n",
    "class B #(int N = 3);\n  int p [N];\nendclass\n"
    "class D #(int M = 3) extends B #(M);\nendclass\nmodule t;\n"
    "  D #(2) h;\n  initial h.p = '{ITEMS};\nendmodule\n",
    "package pk;\n  localparam int K = 2;\n  class C;\n    int p [K];\n"
    "  endclass\nendpackage\nmodule t;\n  pk::C h;\n"
    "  initial h.p = '{ITEMS};\nendmodule\n",
    "module t #(parameter int M = 2);\n  class D;\n    int p [M];\n"
    "  endclass\n  D h;\n  initial h.p = '{ITEMS};\nendmodule\n",
    "class C;\n  localparam int N = 2;\n  static int sp [N];\nendclass\n"
    "module t;\n  initial C::sp = '{ITEMS};\nendmodule\n",
    "interface ifc #(parameter int N = 3);\n  int ia [N];\nendinterface\n"
    "module t;\n  ifc #(.N(2)) i ();\n  virtual ifc #(.N(2)) v;\n"
    "  initial begin\n    v = i;\n    v.ia = '{ITEMS};\n  end\nendmodule\n",
    "interface ifc #(parameter int N = 3);\n  int ia [N];\nendinterface\n"
    "module c (ifc ip);\n  initial ip.ia = '{ITEMS};\nendmodule\n"
    "module t;\n  ifc #(.N(2)) i ();\n  c u (.ip(i));\nendmodule\n",
    "module c;\n  initial t.a = '{ITEMS};\nendmodule\n"
    "module t #(parameter int M = 2);\n  int a [M];\n  c u ();\nendmodule\n",
    "module c;\n  initial s.ua = '{ITEMS};\nendmodule\n"
    "module d #(parameter int N = 3);\n  int ua [N];\nendmodule\n"
    "module t;\n  c u ();\n  d #(.N(2)) s ();\nendmodule\n",
    "module t #(parameter int M = 2);\n  int a [M];\n"
    "  initial $root.t.a = '{ITEMS};\nendmodule\n",
    "module c #(parameter int N = 3);\n  initial begin : blk\n    int x [N];\n"
    "  end\nendmodule\nmodule t;\n  c #(.N(2)) u ();\n"
    "  initial u.blk.x = '{ITEMS};\nendmodule\n",
    "module t;\n  initial begin : blk\n    localparam int K = 2;\n"
    "    int x [K];\n  end\n  initial blk.x = '{ITEMS};\nendmodule\n",
    "module c;\n  task tk;\n    int x [2];\n  endtask\nendmodule\n"
    "module t;\n  c u ();\n  initial u.tk.x = '{ITEMS};\nendmodule\n",
    "module t;\n  task tk(input int a [2]);\n  endtask\n"
    "  initial tk.a = '{ITEMS};\nendmodule\n",
    "module t;\n  function void f();\n    begin : blk\n      int x [2];\n"
    "    end\n  endfunction\n  initial f.blk.x = '{ITEMS};\nendmodule\n",
    "module t;\n  if (1) begin : g\n    initial begin : blk\n"
    "      begin : inner\n        int x [2];\n      end\n    end\n  end\n"
    "  initial g.blk.inner.x = '{ITEMS};\nendmodule\n",
    "module t;\n  initial begin : b1\n    a1: assert (1) else begin : b2\n"
    "      bit d [2];\n    end\n  end\n  initial b1.a1.b2.d = '{ITEMS};\n"
    "endmodule\n",
    "module c;\n  initial blk.x = '{ITEMS};\nendmodule\nmodule t;\n"
    "  initial begin : blk\n    int x [2];\n  end\n  c u ();\nendmodule\n",
};

TEST(ArrayPatternCounts, ATargetIsSizedInTheScopeThatDeclaresIt) {
  for (const char* source : kTargetsSizedWhereTheyAreDeclared) {
    ElabFixture accepted;
    Elaborate(WithItems(source, "1, 2"), accepted);
    EXPECT_FALSE(accepted.has_errors) << source;
    const std::string kSrc = WithItems(source, "1, 2, 3");
    ElabFixture f;
    Elaborate(kSrc, f);
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        "assignment pattern has 3 elements, but array dimension requires 2",
        LineHolding(kSrc, "'{1"), "10.9.1"))
        << kSrc;
  }
}

TEST(ArrayPatternCounts, TargetsReachedThroughAnInterfaceOrAnExport) {
  for (const char* source : {"interface ifc;\n"
                             "  if (1) begin : g\n"
                             "    int ga [2];\n"
                             "  end\n"
                             "endinterface\n"
                             "module t;\n"
                             "  ifc i ();\n"
                             "  virtual ifc v;\n"
                             "  initial begin\n"
                             "    v = i;\n"
                             "    v.g.ga = '{1, 2};\n"
                             "  end\n"
                             "endmodule\n",
                             "module t;\n"
                             "  interface nif;\n"
                             "    int ia [2];\n"
                             "  endinterface\n"
                             "  nif n ();\n"
                             "  virtual nif w;\n"
                             "  initial begin\n"
                             "    w = n;\n"
                             "    w.ia = '{1, 2};\n"
                             "  end\n"
                             "endmodule\n",
                             "package q;\n"
                             "  int qa [2];\n"
                             "endpackage\n"
                             "package pk;\n"
                             "  import q::qa;\n"
                             "  export q::qa;\n"
                             "endpackage\n"
                             "module t;\n"
                             "  initial pk::qa = '{1, 2};\n"
                             "endmodule\n"}) {
    EXPECT_TRUE(ElabOk(source)) << source;
  }
}

TEST(ArrayPatternCounts, AnUnknownMemberIsReportedAndItsPatternLeft) {
  ElabFixture f;
  ElaborateSrc(
      "module top;\n"
      "  typedef struct { int a [2]; } s_t;\n"
      "  s_t s;\n"
      "  initial s.a = '{1, 2};\n"
      "  initial s.nope = '{1, 2};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "structure 's_t' has no member named 'nope'", 5,
                            "23.7"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ArrayPatternCounts, ARangeOfInstancesIsReportedAndItsPatternLeft) {
  ElabFixture f;
  ElaborateSrc(
      "module leaf;\n"
      "  int ua [2];\n"
      "endmodule\n"
      "module top;\n"
      "  leaf u [0:3] ();\n"
      "  initial u[1].ua = '{1, 2};\n"
      "  initial u[0:1].ua = '{1, 2};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "instance select of 'u' is a range; an instance "
                            "select names one instance",
                            7, "23.6"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

TEST(ArrayPatternCounts, ASliceMayBeBoundByQueriesOfAVector) {
  EXPECT_TRUE(
      ElabOk("module t;\n"
             "  logic [1:0] v;\n"
             "  int a [1:0];\n"
             "  initial begin\n"
             "    a[$left(v):0] = '{1, 2};\n"
             "    a[1:$right(v)] = '{1, 2};\n"
             "  end\n"
             "endmodule\n"));
}

TEST(ArrayPatternCounts, ASelectBehindASliceIsReportedAlone) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(
      "module m;\n"
      "  int a [4][2];\n"
      "  initial a[0:1][0] = '{1, 2, 3};\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(
      f.diag.Diagnostics(),
      "a part-select ends a select; no bracket follows it", 3, "A.8.4"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
