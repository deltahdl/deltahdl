#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

constexpr const char* kLeaf =
    "module leaf #(parameter int Q = 5) ();\n"
    "  initial $display(\"%m Q %0d\", Q);\n"
    "endmodule\n";

std::string WithLeaf(const std::string& rest) { return kLeaf + rest; }

constexpr const char* kConditionalMid =
    "module mid #(parameter int EN = 0) ();\n"
    "  if (EN == 1) begin : g\n"
    "    leaf l();\n"
    "  end\n"
    "endmodule\n";

TEST(DeferredDefparam, TargetInAConditionalBlockADefparamEnables) {
  const char* const kTops[] = {
      "module top;\n  mid m();\n  defparam m.EN = 1;\n"
      "  defparam m.g.l.Q = 7;\nendmodule\n",
      "module top;\n  mid m();\n  defparam m.g.l.Q = 7;\n"
      "  defparam m.EN = 1;\nendmodule\n",
  };
  for (const char* top : kTops) {
    SCOPED_TRACE(top);
    SimFixture f;
    EXPECT_EQ(RunCapture(WithLeaf(std::string(kConditionalMid) + top), f),
              "top.m.g.l Q 7\n");
    EXPECT_EQ(f.diag.ErrorCount(), 0u);
  }
}

TEST(DeferredDefparam, TargetInALoopIterationADefparamBoundCreates) {
  SimFixture f;
  std::string out =
      RunCapture(WithLeaf("module mid #(parameter int N = 0) ();\n"
                          "  for (genvar i = 0; i < N; i = i + 1) begin : g\n"
                          "    leaf l();\n"
                          "  end\n"
                          "endmodule\n"
                          "module top;\n"
                          "  mid m();\n"
                          "  defparam m.N = 3;\n"
                          "  defparam m.g[2].l.Q = 7;\n"
                          "endmodule\n"),
                 f);
  EXPECT_NE(out.find("top.m.g[0].l Q 5\n"), std::string::npos);
  EXPECT_NE(out.find("top.m.g[1].l Q 5\n"), std::string::npos);
  EXPECT_NE(out.find("top.m.g[2].l Q 7\n"), std::string::npos);
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(DeferredDefparam, TargetInACaseAlternativeADefparamSelects) {
  SimFixture f;
  EXPECT_EQ(RunCapture(WithLeaf("module mid #(parameter int SEL = 0) ();\n"
                                "  case (SEL)\n"
                                "    1: begin : g\n"
                                "      leaf l();\n"
                                "    end\n"
                                "    default: begin : h\n"
                                "    end\n"
                                "  endcase\n"
                                "endmodule\n"
                                "module top;\n"
                                "  mid m();\n"
                                "  defparam m.SEL = 1;\n"
                                "  defparam m.g.l.Q = 7;\n"
                                "endmodule\n"),
                       f),
            "top.m.g.l Q 7\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(DeferredDefparam, TargetTwoGeneratedLevelsDown) {
  SimFixture f;
  EXPECT_EQ(RunCapture(WithLeaf("module mid2 #(parameter int EN2 = 0) ();\n"
                                "  if (EN2 == 1) begin : h\n"
                                "    leaf l();\n"
                                "  end\n"
                                "endmodule\n"
                                "module mid #(parameter int EN = 0) ();\n"
                                "  if (EN == 1) begin : g\n"
                                "    mid2 m2();\n"
                                "  end\n"
                                "endmodule\n"
                                "module top;\n"
                                "  mid m();\n"
                                "  defparam m.g.m2.h.l.Q = 7;\n"
                                "  defparam m.g.m2.EN2 = 1;\n"
                                "  defparam m.EN = 1;\n"
                                "endmodule\n"),
                       f),
            "top.m.g.m2.h.l Q 7\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

TEST(DeferredDefparam, TargetNamedFromASeparateTopModule) {
  SimFixture f;
  EXPECT_EQ(RunCaptureAllTops(WithLeaf(std::string(kConditionalMid) +
                                       "module top;\n"
                                       "  mid m();\n"
                                       "  defparam m.EN = 1;\n"
                                       "endmodule\n"
                                       "module setter;\n"
                                       "  defparam top.m.g.l.Q = 7;\n"
                                       "endmodule\n"),
                              f),
            "top.m.g.l Q 7\n");
  EXPECT_EQ(f.diag.ErrorCount(), 0u);
}

struct JudgedValue {
  std::string_view body;
  int legal;
  int illegal;
  std::string_view message;
  std::string_view subclause;
};

constexpr JudgedValue kJudgedValues[] = {
    {"logic v [N];", 4, 0,
     "unpacked dimension size shall be a positive integer", "7.4.2"},
    {"logic v [N];", 4, -2,
     "unpacked dimension size shall be a positive integer", "7.4.2"},
    {"logic [7:0] v = {N{2'b10}};", 4, -1,
     "replication multiplier shall not be negative", "11.4.12.1"},
    {"logic [7:0] v = {N{2'b10}};", 4, 0,
     "a zero replication needs a positive-size operand beside it in the same "
     "concatenation",
     "11.4.12.1"},
    {"int q [$:N];", 4, -1, "queue bound must be a positive integer", "7.10"},
    {"logic [7:0] v = {<<N{8'hA5}};", 4, 0,
     "streaming slice_size shall be a positive constant", "11.4.14.2"},
    {"int a [4]; int b [N]; initial a = b;", 4, 3,
     "array size mismatch: 'a' has 4 elements but 'b' has 3", "7.6"}};

constexpr const char* kDefparamPlaces[] = {
    "module t;\n  d u();\n  defparam u.N = VALUE;\nendmodule\n",
    "module t;\n  defparam u.N = VALUE;\n  d u();\nendmodule\n",
    "module t;\n  parameter P = VALUE;\n  d u();\n  defparam u.N = P;\n"
    "endmodule\n",
    "module t;\n  d u();\nendmodule\n"
    "module annotate;\n  defparam t.u.N = VALUE;\nendmodule\n",
    "module t;\n  if (1) begin : g\n    d u();\n    defparam u.N = VALUE;\n"
    "  end\nendmodule\n",
    "module t;\n  d u [2] ();\n  defparam u[0].N = VALUE, u[1].N = VALUE;\n"
    "endmodule\n",
    "module m;\n  d u();\nendmodule\n"
    "module t;\n  m x();\n  defparam x.u.N = VALUE;\nendmodule\n"};

std::string JudgedDesign(std::string_view kind, std::string_view body,
                         int default_value, std::string_view place, int value) {
  std::string top(place);
  for (auto at = top.find("VALUE"); at != std::string::npos;
       at = top.find("VALUE"))
    top.replace(at, 5, std::to_string(value));
  const std::string kKind(kind);
  return kKind + " d #(parameter int N = " + std::to_string(default_value) +
         ") ();\n  " + std::string(body) + "\nend" + kKind + "\n" + top;
}

TEST(FinalParameterValue, ALegalValueADefparamGivesIsNotReported) {
  for (std::string_view kind : {"module", "interface", "program"}) {
    for (const JudgedValue& each : kJudgedValues) {
      for (std::string_view place : kDefparamPlaces) {
        const std::string kSrc =
            JudgedDesign(kind, each.body, each.illegal, place, each.legal);
        SimFixture f;
        ElaborateSrcAllTops(kSrc, f);
        EXPECT_FALSE(f.has_errors) << kSrc;
      }
    }
  }
}

TEST(FinalParameterValue, AnIllegalValueADefparamGivesIsReported) {
  for (std::string_view kind : {"module", "interface", "program"}) {
    for (const JudgedValue& each : kJudgedValues) {
      for (std::string_view place : kDefparamPlaces) {
        const std::string kSrc =
            JudgedDesign(kind, each.body, each.legal, place, each.illegal);
        SimFixture f;
        ElaborateSrcAllTops(kSrc, f);
        EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), each.message, 2,
                                  each.subclause))
            << kSrc;
      }
    }
  }
}

struct SizedByDefparams {
  std::string_view declared;
  std::string_view body;
  std::string_view shown;
};

constexpr SizedByDefparams kElementSizes[] = {
    {.declared = "int N = 4", .body = "defparam u[0].N = 5;", .shown = "5 4\n"},
    {.declared = "int N = 4", .body = "defparam u[1].N = 5;", .shown = "4 5\n"},
    {.declared = "int N = 4",
     .body = "defparam u[0].N = 5, u[1].N = 6;",
     .shown = "5 6\n"},
    {.declared = "int N = 0",
     .body = "parameter P = 4; defparam u[0].N = P, u[1].N = 4;",
     .shown = "4 4\n"},
    {.declared = "int A [2] = '{2, 2}, localparam int N = A[1]",
     .body = "defparam u[0].A = '{4, 4};",
     .shown = "4 2\n"},
    {.declared = "int A [2] = '{2, 2}, localparam int N = A[1]",
     .body = "defparam u[0].A = '{4, 4}, u[1].A = '{5, 5};",
     .shown = "4 5\n"}};

std::string SizedModule(std::string_view declared) {
  return std::format(
      "module d #(parameter {}) ();\n"
      "  logic v [N];\n"
      "  int s = $size(v);\n"
      "endmodule\n",
      declared);
}

TEST(FinalParameterValue, AnElementOfAnInstanceArrayHoldsItsOwn) {
  for (const SizedByDefparams& each : kElementSizes) {
    const std::string kSrc = std::format(
        "{}module t;\n  d u [2] ();\n  {}\n"
        "  initial #1 $display(\"%0d %0d\", u[0].s, u[1].s);\nendmodule\n",
        SizedModule(each.declared), each.body);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), each.shown) << kSrc;
    EXPECT_FALSE(f.has_errors) << kSrc;
  }
}

struct BodyShowing {
  std::string_view body;
  std::string_view shown;
};

constexpr BodyShowing kWholeValues[] = {
    {.body = "d u (); defparam u.A = '{4, 4}; "
             "initial #1 $display(\"%0d\", u.s);",
     .shown = "4\n"},
    {.body = "parameter int K = 4; d u (); defparam u.A = '{K, K}; "
             "initial #1 $display(\"%0d\", u.s);",
     .shown = "4\n"},
    {.body = "parameter int B [2] = '{4, 4}; d u (); defparam u.A = B; "
             "initial #1 $display(\"%0d\", u.s);",
     .shown = "4\n"},
    {.body = "for (genvar i = 3; i < 5; ++i) begin : g d u (); "
             "defparam u.A = '{i, i}; end "
             "initial #1 $display(\"%0d %0d\", g[3].u.s, g[4].u.s);",
     .shown = "3 4\n"},
    {.body = "m x [2] (); "
             "initial #1 $display(\"%0d %0d\", x[0].u.s, x[1].u.s);",
     .shown = "4 4\n"}};

constexpr std::string_view kWriterOfAWholeValue =
    "module m #(parameter int K = 4) ();\n"
    "  d u ();\n"
    "  defparam u.A = '{K, K};\n"
    "endmodule\n";

TEST(FinalParameterValue, AWholeValueReadsTheNamesOfItsWriter) {
  for (const BodyShowing& each : kWholeValues) {
    const std::string kSrc =
        std::format("{}{}module t;\n  {}\nendmodule\n",
                    SizedModule("int A [2] = '{0, 0}, localparam int N = A[1]"),
                    kWriterOfAWholeValue, each.body);
    SimFixture f;
    EXPECT_EQ(RunCapture(kSrc, f), each.shown) << kSrc;
    EXPECT_FALSE(f.has_errors) << kSrc;
  }
}

TEST(FinalParameterValue, AWholeValueOfEachWriterIsItsOwn) {
  SimFixture f;
  EXPECT_EQ(RunCapture(
                std::format(
                    "{}{}module t;\n  m x [2] ();\n  defparam x[0].K = 5;\n"
                    "  initial #1 $display(\"%0d %0d\", x[0].u.s, "
                    "x[1].u.s);\nendmodule\n",
                    SizedModule("int A [2] = '{2, 2}, localparam int N = A[1]"),
                    kWriterOfAWholeValue),
                f),
            "5 4\n");
  EXPECT_FALSE(f.has_errors);
}

struct DrivenWidth {
  std::string_view body;
  std::string_view shown;
};

constexpr DrivenWidth kDrivenWidths[] = {
    {"wire [N-1:0] a; assign a = '1; initial #1 $display(\"%b\", a);",
     "11111111\n"},
    {"logic [N-1:0] a; assign a = '1; initial #1 $display(\"%b\", a);",
     "11111111\n"},
    {"wire [N-1:0] a; logic [3:0] x = 15; assign a = x + x; "
     "initial #1 $display(\"%b\", a);",
     "00011110\n"},
    {"wire [N-1:0] a = '1; initial #1 $display(\"%b\", a);", "11111111\n"},
    {"wire [N-1:0] a, h; assign {h, a} = 16'hA5C3; "
     "initial #1 $display(\"%b %b\", h, a);",
     "10100101 11000011\n"},
    {"wire [N-1:0] a; buf g [N-1:0] (a, 1'b1); "
     "initial #1 $display(\"%b\", a);",
     "11111111\n"},
    {"wire [N-1:0] a; assign a = 8'hC3; initial #1 $display(\"%b\", a);",
     "11000011\n"},
    {"logic [N-1:0] a; initial begin a = '1; $display(\"%b\", a); end",
     "11111111\n"}};

TEST(FinalParameterValue, ADriverTakesTheWidthADefparamGives) {
  for (std::string_view kind : {"module", "interface"}) {
    for (const DrivenWidth& each : kDrivenWidths) {
      if (kind == "interface" && each.body.contains("buf ")) continue;
      for (std::string_view place : kDefparamPlaces) {
        const std::string kSrc = JudgedDesign(kind, each.body, 4, place, 8);
        SimFixture f;
        std::string once(each.shown);
        const bool kTwice = place.contains("u [2]");
        EXPECT_EQ(RunCaptureAllTops(kSrc, f), kTwice ? once + once : once)
            << kSrc;
      }
    }
  }
}

}  // namespace
