#include <gtest/gtest.h>

#include <algorithm>
#include <format>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_marked_reports.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     UnpackedArrayPortMatchingDimensionsAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input [7:0] data [4]);\n"
             "endmodule\n"
             "module top;\n"
             "  logic [7:0] arr [4];\n"
             "  child u(.data(arr));\n"
             "endmodule\n"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     UnpackedArrayPortDimensionCountMismatchErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input [7:0] data [4]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] arr [2][2];\n"
      "  child u(.data(arr));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'data' has 1 unpacked "
                            "dimension(s) but connection has 2",
                            5, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     UnpackedArrayPortDimensionSizeMismatchErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input [7:0] data [4]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] arr [3];\n"
      "  child u(.data(arr));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'data' dimension 0 has size 4 "
                            "but connection has size 3",
                            5, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     UnpackedArrayPortScalarConnectedToArrayPortErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input [7:0] data [4]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] scalar;\n"
      "  child u(.data(scalar));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'data' requires a matching "
                            "unpacked array connection",
                            5, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     MultiDimensionalUnpackedArrayPortMatchingDimensionsAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input [7:0] data [2][3]);\n"
             "endmodule\n"
             "module top;\n"
             "  logic [7:0] arr [2][3];\n"
             "  child u(.data(arr));\n"
             "endmodule\n"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     MultiDimensionalUnpackedArrayPortInnerDimensionSizeMismatchErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input [7:0] data [2][3]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] arr [2][4];\n"
      "  child u(.data(arr));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'data' dimension 1 has size 3 "
                            "but connection has size 4",
                            5, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     ScalarConnectionReplicatedToArrayOfInstances) {
  EXPECT_TRUE(
      ElabOk("module child(input [7:0] i, output o);\n"
             "  assign o = i[0];\n"
             "endmodule\n"
             "module top;\n"
             "  logic [7:0] x;\n"
             "  logic [3:0] y;\n"
             "  child c[3:0](.i(x), .o(y));\n"
             "endmodule\n"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     ScalarConnectionToSingleInstanceAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input [7:0] i, output o);\n"
             "  assign o = i[0];\n"
             "endmodule\n"
             "module top;\n"
             "  logic [7:0] x;\n"
             "  logic y;\n"
             "  child c(.i(x), .o(y));\n"
             "endmodule\n"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     UnpackedArrayConnectionMatchingInstanceArrayAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input [7:0] i, output o);\n"
             "  assign o = i[0];\n"
             "endmodule\n"
             "module top;\n"
             "  logic [7:0] arr [4];\n"
             "  logic [3:0] out;\n"
             "  child c[3:0](.i(arr), .o(out));\n"
             "endmodule\n"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     UnpackedArrayConnectionDimensionMismatchErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input [7:0] i, output o);\n"
      "  assign o = i[0];\n"
      "endmodule\n"
      "module top;\n"
      "  logic [7:0] arr [3];\n"
      "  logic [3:0] out;\n"
      "  child c[3:0](.i(arr), .o(out));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array connection to port 'i' dimension 0 "
                            "has size 3 but instance array has size 4",
                            7, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     MultiDimensionalInstanceArrayWithMatchingUnpackedArrayAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(output o, input i[5]);\n"
             "endmodule\n"
             "module top;\n"
             "  logic o [8][4];\n"
             "  logic i [8][4][5];\n"
             "  child c[8][4](.o(o), .i(i));\n"
             "endmodule\n"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     MultiDimensionalInstanceArrayPortDimensionSizeMismatchErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(output o, input i[5]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic o [8][4];\n"
      "  logic i [8][4][3];\n"
      "  child c[8][4](.o(o), .i(i));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array connection to port 'i' port "
                            "dimension 0 has size 3 but port expects 5",
                            6, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     PackedArrayConnectionMatchingBitCountAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input [7:0] i, output o);\n"
             "  assign o = i[0];\n"
             "endmodule\n"
             "module top;\n"
             "  logic [31:0] bus;\n"
             "  logic [3:0] out;\n"
             "  child c[3:0](.i(bus), .o(out));\n"
             "endmodule\n"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     PackedArrayConnectionTooManyBitsErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input [7:0] i, output o);\n"
      "  assign o = i[0];\n"
      "endmodule\n"
      "module top;\n"
      "  logic [39:0] bus;\n"
      "  logic [3:0] out;\n"
      "  child c[3:0](.i(bus), .o(out));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "packed array connection to port 'i' has width 40 "
                            "but expected 32 (4 instances * port width 8)",
                            7, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     PackedArrayConnectionTooFewBitsErrors) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input [7:0] i, output o);\n"
      "  assign o = i[0];\n"
      "endmodule\n"
      "module top;\n"
      "  logic [23:0] bus;\n"
      "  logic [3:0] out;\n"
      "  child c[3:0](.i(bus), .o(out));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "packed array connection to port 'i' has width 24 "
                            "but expected 32 (4 instances * port width 8)",
                            7, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     SingleElementInstanceArrayAccepted) {
  EXPECT_TRUE(
      ElabOk("module child(input [7:0] i, output o);\n"
             "  assign o = i[0];\n"
             "endmodule\n"
             "module top;\n"
             "  logic [7:0] x;\n"
             "  logic y;\n"
             "  child c[0:0](.i(x), .o(y));\n"
             "endmodule\n"));
}

TEST(InstanceArrayElaboration, AnElementRecordsItsArrayAndIndex) {
  ElabFixture f;
  auto* design = Elaborate(
      "module sub; endmodule\n"
      "module top; sub arr[2:4] (); sub one (); endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  const auto& children = design->top_modules[0]->children;
  ASSERT_EQ(children.size(), 4U);
  for (const auto& child : children) {
    if (child.inst_name == "one") {
      EXPECT_TRUE(child.array.name.empty());
      continue;
    }
    EXPECT_EQ(child.array.name, "arr") << child.inst_name;
    EXPECT_EQ(child.array.left, 2);
    EXPECT_EQ(child.array.right, 4);
    EXPECT_EQ(child.inst_name,
              "arr[" + std::to_string(child.array.index) + "]");
  }
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     UntypedPatternConnectedToUnpackedArrayInputIsAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module sub(input var int p [0:1]);\n"
      "endmodule\n"
      "module t;\n"
      "  sub s(.p('{5, 6}));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     ElementAndSliceConnectedToMatchingPortAreAccepted) {
  ElabFixture f;
  ElaborateSrc(
      "module sa(input logic [3:0] p [2]);\n"
      "endmodule\n"
      "module top;\n"
      "  localparam int L = 1;\n"
      "  logic [3:0] m [3][2];\n"
      "  logic [3:0] r [4];\n"
      "  sa u1(.p(m[1]));\n"
      "  sa u2(.p(r[1:2]));\n"
      "  sa u3(.p(r[L+:2]));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     ElementAndSliceOfTheWrongShapeAreReported) {
  ElabFixture f;
  ElaborateSrc(
      "module sa(input logic [3:0] p [2]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [3:0] r [4];\n"
      "  sa u1(.p(r[0:2]));\n"
      "  sa u2(.p(r[1]));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' dimension 0 has size 2 "
                            "but connection has size 3",
                            5, "23.3.3.5"));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' has 1 unpacked "
                            "dimension(s) but connection has 0",
                            6, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     DescendingAndUnfoldedSlicesConnectToAMatchingPort) {
  ElabFixture f;
  ElaborateSrc(
      "module sa(input logic [3:0] p [2]);\n"
      "endmodule\n"
      "module top;\n"
      "  int i, j, w;\n"
      "  logic [3:0] r [4];\n"
      "  sa u1(.p(r[2-:2]));\n"
      "  sa u2(.p(r[i:j]));\n"
      "  sa u3(.p(r[1+:w]));\n"
      "  sa u4(.p(r[1:j]));\n"
      "  sa u5(.p(r[1+:0]));\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "dimension 0 has size", 6,
                             "23.3.3.5"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "dimension 0 has size", 7,
                             "23.3.3.5"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "dimension 0 has size", 8,
                             "23.3.3.5"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "dimension 0 has size", 9,
                             "23.3.3.5"));
  EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), "dimension 0 has size", 10,
                             "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     AnExpressionThatIsNoArrayIsReportedOnAnArrayPort) {
  ElabFixture f;
  ElaborateSrc(
      "module sa(input logic [3:0] p [2]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [3:0] v;\n"
      "  sa u(.p(v + 4'd1));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' requires a matching "
                            "unpacked array connection",
                            5, "23.3.3.5"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     AnArrayOfInstancesTakesNoArrayOfAnotherNumberOfDimensions) {
  for (const auto& [kShape, kReport] :
       {std::pair<std::string_view, std::string_view>{"[4][5]", ""},
        {"[6]",
         "unpacked array connection to port 'i' has 1 dimension(s) but "
         "expected 2"},
        {"[4][5][2]",
         "unpacked array connection to port 'i' has 3 dimension(s) but "
         "expected 2"}}) {
    SCOPED_TRACE(kShape);
    ElabFixture f;
    ElaborateSrc(std::format("module child(input logic i [5]);\n"
                             "endmodule\n"
                             "module top;\n"
                             "  logic a {};\n"
                             "  child c [4](.i(a));\n"
                             "endmodule\n",
                             kShape),
                 f);
    EXPECT_EQ(f.diag.ErrorCount(), kReport.empty() ? 0U : 1U);
    if (!kReport.empty()) {
      EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kReport, 5, "23.3.3.5"));
    }
  }
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     AnArrayWhoseSizeIsRefusedIsNotReportedAgainOnAnArrayOfInstances) {
  ElabFixture f;
  ElaborateSrc(
      "module child(input logic i);\n"
      "endmodule\n"
      "module top;\n"
      "  int n;\n"
      "  logic a [n];\n"
      "  child c [4](.i(a));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked dimension reads 'n', which is no "
                            "constant",
                            5, "7.4.2"));
  EXPECT_EQ(f.diag.ErrorCount(), 1U);
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     SelectPastTheUnpackedDimensionsIsReported) {
  ElabFixture f;
  ElaborateSrc(
      "module sa(input logic [3:0] p [2]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic [3:0] r [4];\n"
      "  sa u1(.p(r[1][0]));\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' requires a matching "
                            "unpacked array connection",
                            5, "23.3.3.5"));
}

TEST(UnpackedArrayPortElaboration, InterfaceArrayOfAnotherSizeIsAnError) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic a; endinterface\n"
      "module user(ifc p[2]); endmodule\n"
      "module top;\n"
      "  ifc ia[1:3]();\n"
      "  user u(ia);\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "dimension 0 has size 2 but connection has size 3",
                            5, "23.3.3.5"));
}

TEST(UnpackedArrayPortElaboration, ScalarInterfaceOnAnInterfaceArrayPortFails) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic a; endinterface\n"
      "module user(ifc p[2]); endmodule\n"
      "module top;\n"
      "  ifc i();\n"
      "  user u(i);\n"
      "endmodule\n",
      f, "top");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "requires a matching unpacked array connection", 5,
                            "23.3.3.5"));
}

TEST(UnpackedArrayPortElaboration,
     InterfaceArrayPortAfterAnotherPortPassesOnWhole) {
  EXPECT_TRUE(
      ElabOk("interface ifc; logic a; endinterface\n"
             "module c(ifc ip[2]); endmodule\n"
             "module mid(input logic k, ifc mp[2]);\n"
             "  c u(.ip(mp));\n"
             "endmodule\n"
             "module top;\n"
             "  logic k;\n"
             "  ifc ia[2]();\n"
             "  mid m(.k(k), .mp(ia));\n"
             "endmodule\n"));
}

TEST(UnpackedArrayPortElaboration,
     ScalarInterfacePortOrVectorPortOnAnInterfaceArrayPortFails) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic a; endinterface\n"
      "module c(ifc ip[2]); endmodule\n"
      "module mid(ifc s, input logic [1:0] d);\n"
      "  c u1(.ip(s));\n"
      "  c u2(.ip(d));\n"
      "endmodule\n"
      "module top;\n"
      "  ifc i();\n"
      "  logic [1:0] d;\n"
      "  mid m(.s(i), .d(d));\n"
      "endmodule\n",
      f, "top");
  for (const int kLine : {4, 5}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "unpacked array port 'ip' requires a matching "
                              "unpacked array connection",
                              kLine, "23.3.3.5"))
        << kLine;
  }
}

TEST(UnpackedArrayPortElaboration, InterfaceArrayAfterDeclarationsMatches) {
  EXPECT_TRUE(
      ElabOk("interface ifc; logic a; endinterface\n"
             "module user(ifc p[2]); endmodule\n"
             "module top;\n"
             "  logic v;\n"
             "  ifc ia[2]();\n"
             "  user u(ia);\n"
             "endmodule\n"));
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     ATwoDimensionalInstanceArrayIsAnInstancePerElement) {
  ElabFixture f;
  auto* design = ElaborateSrc(
      "module child(output o, input i[5]);\n"
      "endmodule\n"
      "module top;\n"
      "  logic o [8][4];\n"
      "  logic i [8][4][5];\n"
      "  child c[8][4](.o(o), .i(i));\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  ASSERT_FALSE(f.has_errors);
  std::vector<std::string> names;
  for (const RtlirModuleInst& inst : design->top_modules.front()->children) {
    names.emplace_back(inst.inst_name);
  }
  ASSERT_EQ(names.size(), 32u);
  EXPECT_EQ(names.front(), "c[7][3]");
  EXPECT_EQ(names.back(), "c[0][0]");
  EXPECT_TRUE(std::ranges::find(names, "c[5][2]") != names.end());
}

constexpr std::string_view kUnconnectedWays[] = {
    "d u();", "d u(.p());", "d u(.q(1'b0));", "d u(, 1'b0);"};

TEST(UnconnectedArrayPort, IsAcceptedInEachWayOfLeavingItOut) {
  for (std::string_view kind : {"module", "interface", "program"}) {
    for (std::string_view port :
         {"input logic", "input wire", "input", "input var logic",
          "output logic", "output wire", "inout wire"}) {
      for (std::string_view way : kUnconnectedWays) {
        const std::string kSrc = std::string(kind) + " d(" + std::string(port) +
                                 " [3:0] p [2], input q);\nend" +
                                 std::string(kind) + "\nmodule t;\n  " +
                                 std::string(way) + "\nendmodule\n";
        SCOPED_TRACE(kSrc);
        ElabFixture f;
        ElaborateSrc(kSrc, f, "t");
        EXPECT_FALSE(f.diag.HasErrors());
      }
    }
  }
}

TEST(UnconnectedArrayPort, IsReportedOnceWhereThePortMustBeConnected) {
  struct Place {
    std::string_view port;
    std::string_view report;
    std::string_view subclause;
  };
  for (const Place& place :
       {Place{"ref int p [2]",
              "ref port 'p' of module 'd' cannot be left unconnected",
              "23.3.3.2"},
        Place{"i p [2]",
              "interface port 'p' of module 'd' cannot be left unconnected",
              "23.3.3.4"}}) {
    SCOPED_TRACE(place.port);
    ElabFixture f;
    ElaborateSrc("interface i;\nendinterface\nmodule d(" +
                     std::string(place.port) +
                     ");\nendmodule\nmodule t;\n  d u(.p());\nendmodule\n",
                 f, "t");
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), place.report, 6, place.subclause));
    EXPECT_EQ(f.diag.ErrorCount(), 1U);
  }
}

TEST(VariableSizeArrayPort, APortHandedOnIsHeldAgainstTheInnerPort) {
  const std::string kLeaf = "module leaf(input var int p [$][$]);\nendmodule\n";
  EXPECT_TRUE(ElabOk(kLeaf + "module mid(input var int a [$][$]);\n"
                             "  leaf l(.p(a));\nendmodule\n"));
  ElabFixture f;
  ElaborateSrc(kLeaf +
                   "module mid(input var int a [$]);\n"
                   "  leaf l(.p(a));\nendmodule\n",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' has 2 unpacked "
                            "dimension(s) but connection has 1",
                            4, "23.3.3.5"));
}

TEST(GenerateBlockArrayPort, AnArrayOfAnotherShapeIsReportedInABlockToo) {
  struct Mismatch {
    std::string_view array;
    std::string_view report;
  };
  constexpr Mismatch kMismatches[] = {
      {.array = "int x [2];",
       .report = "unpacked array port 'v' dimension 0 has size 3 but "
                 "connection has size 2"},
      {.array = "int x [3][3];",
       .report = "unpacked array port 'v' has 1 unpacked dimension(s) but "
                 "connection has 2"},
      {.array = "int x;",
       .report = "unpacked array port 'v' requires a matching unpacked array "
                 "connection"}};
  for (std::string_view opens :
       {"if (1) begin : g", "for (genvar i = 0; i < 1; i++) begin : g"}) {
    for (const Mismatch& mismatch : kMismatches) {
      for (bool own : {false, true}) {
        const std::string kSource =
            "module child(input var int v [3]);\nendmodule\nmodule t;\n" +
            std::string(own ? "int x [3];" : mismatch.array) + "\n" +
            std::string(opens) + "\n" + std::string(own ? mismatch.array : "") +
            "\nchild u(x);\nend\nendmodule\n";
        SCOPED_TRACE(kSource);
        ElabFixture f;
        ElaborateSrc(kSource, f, "t");
        EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), mismatch.report, 7,
                                  "23.3.3.5"));
      }
    }
  }
}

TEST(UnpackedArrayPortsAndArraysOfInstancesElaboration,
     APackedConnectionIsMeasuredByTheElementBehindThePort) {
  ExpectMarkedReports(
      {.where = "an array element as the port expression",
       .src = "module child(input .E(arr[1]));\n"
              "  logic [7:0] arr [2];\n"
              "endmodule\n"
              "module top;\n"
              "  logic [15:0] x;\n"
              "  logic [11:0] y;\n"
              "  child whole [2](.E(x));\n"
              "  child lacking [2](.E(y));\n"
              "endmodule\n",
       .reported = {"lacking ["},
       .accepted = {"whole ["}},
      "packed array connection to port 'E' has width 12 but expected 16 (2 "
      "instances * port width 8)",
      "23.3.3.5");
}

struct InterfaceArrayPlace {
  std::string_view around;
  std::string_view between;
  std::string_view closes;
};

constexpr InterfaceArrayPlace kInterfaceArrayPlaces[] = {
    {.around = "module inner;",
     .between = "",
     .closes = "endmodule inner i();"},
    {.around = "module inner; module inmost;",
     .between = "",
     .closes = "endmodule inmost j(); endmodule inner i();"},
    {.around = "module inner; if (1) begin : g",
     .between = "",
     .closes = "end endmodule inner i();"},
    {.around = "if (1) begin : g", .between = "", .closes = "end"},
    {.around = "if (1) begin", .between = "", .closes = "end"},
    {.around = "case (2) 2: begin : g", .between = "", .closes = "end endcase"},
    {.around = "for (genvar k = 0; k < 1; k++) begin : g",
     .between = "",
     .closes = "end"},
    {.around = "if (1) begin : g",
     .between = "if (1) begin : h",
     .closes = "end end"},
    {.around = "for (genvar k = 0; k < 1; k++) begin : g",
     .between = "for (genvar m = 0; m < 1; m++) begin : h",
     .closes = "end end"}};

struct InterfaceArrayShape {
  std::string_view own;
  std::string_view outer;
  std::string_view report;
};

constexpr InterfaceArrayShape kInterfaceArrayShapes[] = {
    {.own = "[2]", .outer = "[3]", .report = ""},
    {.own = "[3]",
     .outer = "[2]",
     .report = "unpacked array port 'p' dimension 0 has size 2 but connection "
               "has size 3"},
    {.own = "[2][2]",
     .outer = "[2]",
     .report = "unpacked array port 'p' has 1 unpacked dimension(s) but "
               "connection has 2"},
    {.own = "",
     .outer = "[2]",
     .report = "unpacked array port 'p' requires a matching unpacked array "
               "connection"}};

TEST(InterfaceArrayPort, IsHeldAgainstTheArrayOfTheScopeAroundTheInstance) {
  for (const InterfaceArrayPlace& place : kInterfaceArrayPlaces) {
    for (const InterfaceArrayShape& shape : kInterfaceArrayShapes) {
      const std::string kSource = std::format(
          "interface ifc; logic a; endinterface\n"
          "module user(ifc p[2]); endmodule\n"
          "module t;\nifc ia{}();\n{}\nifc ia{}();\n{}\nuser u(ia);\n{}\n"
          "endmodule\n",
          shape.outer, place.around, shape.own, place.between, place.closes);
      SCOPED_TRACE(kSource);
      ElabFixture f;
      ElaborateSrc(kSource, f, "t");
      EXPECT_EQ(f.diag.ErrorCount(), shape.report.empty() ? 0U : 1U);
      if (!shape.report.empty()) {
        EXPECT_TRUE(
            ReportedError(f.diag.Diagnostics(), shape.report, 8, "23.3.3.5"));
      }
    }
  }
}

TEST(InterfaceArrayPort, ANestedModulesArrayIsNoneOfALikeNamedModule) {
  for (const auto& [kElsewhere, kNested] : {std::pair{3, 2}, {2, 3}}) {
    const std::string kSource = std::format(
        "interface ifc; logic a; endinterface\n"
        "module user(ifc p[2]); endmodule\n"
        "module inner; ifc ia[{}](); endmodule\n"
        "module t;\n"
        "  module inner;\n"
        "    ifc ia[{}]();\n"
        "    user u(ia);\n"
        "  endmodule\n"
        "  inner i();\n"
        "endmodule\n",
        kElsewhere, kNested);
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f, "t");
    EXPECT_EQ(ReportedError(f.diag.Diagnostics(),
                            "unpacked array port 'p' dimension 0 has size 2 "
                            "but connection has size 3",
                            7, "23.3.3.5"),
              kNested == 3);
    EXPECT_EQ(f.diag.HasErrors(), kNested == 3);
  }
}

struct RefusedBound {
  std::string_view range;
  std::string_view report;
  std::string_view subclause;
};

constexpr RefusedBound kRefusedBounds[] = {
    {.range = "[n]",
     .report = "instance array range bound must be a constant expression",
     .subclause = "28.3.5"},
    {.range = "[1:n]",
     .report = "instance array range bound must be a constant expression",
     .subclause = "28.3.5"},
    {.range = "[0]",
     .report = "instance array size must be a positive integer",
     .subclause = "7.4.2"}};

TEST(InterfaceArrayPort, AnArrayWhoseBoundIsRefusedIsNotReportedAgain) {
  for (const RefusedBound& bound : kRefusedBounds) {
    SCOPED_TRACE(bound.range);
    ElabFixture f;
    ElaborateSrc(std::format("interface ifc; logic a; endinterface\n"
                             "module user(ifc p[2]); endmodule\n"
                             "module t;\n"
                             "  int n;\n"
                             "  ifc ia{}();\n"
                             "  user u(ia);\n"
                             "endmodule\n",
                             bound.range),
                 f, "t");
    EXPECT_TRUE(
        ReportedError(f.diag.Diagnostics(), bound.report, 5, bound.subclause));
    EXPECT_EQ(f.diag.ErrorCount(), 1U);
  }
}

TEST(InterfaceArrayPort, AModuleInstantiatedByItsDeclarationAloneIsNoArray) {
  ElabFixture f;
  ElaborateSrc(
      "interface ifc; logic a; endinterface\n"
      "module user(ifc p[2]); endmodule\n"
      "module t;\n"
      "  module inner; endmodule\n"
      "  user u(inner);\n"
      "endmodule\n",
      f, "t");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "interface port 'p' must be connected to an "
                            "interface instance or interface port",
                            5, "23.3.3.4"));
}

TEST(NetArrayAcrossInstances, DISABLED_OneOfAnotherSizeIsReported) {
  ElabFixture f;
  ElaborateSrc(R"(module child(input wire [7:0] i);
endmodule
module t;
  wire [7:0] b [3];
  assign b[0] = 1, b[1] = 2, b[2] = 3;
  child d[4](.i(b));
endmodule
)",
               f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "unpacked array connection to port 'i' dimension 0 "
                            "has size 3 but instance array has size 4",
                            6, "23.3.3.5"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace
