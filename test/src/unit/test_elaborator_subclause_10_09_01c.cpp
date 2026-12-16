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

}  // namespace
