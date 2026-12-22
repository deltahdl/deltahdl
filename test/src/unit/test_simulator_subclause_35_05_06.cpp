#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_design_call.h"
#include "helpers_dpi_in_process.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/evaluation.h"

using namespace delta;

namespace {

TEST(DpiRuntime, ArgValueLongint) {
  auto v = DpiArgValue::FromLongint(0x1'0000'0000LL);
  EXPECT_EQ(v.type, DataTypeKind::kLongint);
  EXPECT_EQ(v.AsLongint(), 0x1'0000'0000LL);
}

TEST(DpiRuntime, ArgValueChandle) {
  int dummy = 0;
  auto v = DpiArgValue::FromChandle(&dummy);
  EXPECT_EQ(v.type, DataTypeKind::kChandle);
  EXPECT_EQ(v.AsChandle(), &dummy);
}

TEST(DpiRuntime, ArgValueLogic) {
  auto v = DpiArgValue::FromLogic(0);
  EXPECT_EQ(v.type, DataTypeKind::kLogic);
  EXPECT_EQ(v.AsLogic(), 0);
}

TEST(DpiRuntime, ImportWithRealArgs) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_mul_real";
  func.sv_name = "sv_mul_real";
  func.return_type = DataTypeKind::kReal;
  func.impl = [](const std::vector<DpiArgValue>& args) -> DpiArgValue {
    return DpiArgValue::FromReal(args[0].AsReal() * args[1].AsReal());
  };
  rt.RegisterImport(func);

  auto result = rt.CallImport(
      "sv_mul_real", {DpiArgValue::FromReal(2.5), DpiArgValue::FromReal(4.0)});
  EXPECT_DOUBLE_EQ(result.AsReal(), 10.0);
}

TEST(DpiRuntime, ImportWithChandleArg) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_identity";
  func.sv_name = "sv_identity";
  func.return_type = DataTypeKind::kChandle;
  func.impl = [](const std::vector<DpiArgValue>& args) -> DpiArgValue {
    return DpiArgValue::FromChandle(args[0].AsChandle());
  };
  rt.RegisterImport(func);

  int dummy = 42;
  auto result =
      rt.CallImport("sv_identity", {DpiArgValue::FromChandle(&dummy)});
  EXPECT_EQ(result.AsChandle(), &dummy);
}

TEST(DpiScalarFormalInADesign, AChandleCrossesEveryWayAsTheSamePointer) {
  int first = 0;
  int second = 0;
  std::vector<SvChandle> seen;
  SimFixture f;
  RunWithForeignFunctions(
      "module t;\n"
      "  import \"DPI-C\" function chandle make();\n"
      "  import \"DPI-C\" function void fill(output chandle o);\n"
      "  import \"DPI-C\" function void take(input chandle i,\n"
      "                                      inout chandle io);\n"
      "  chandle a, b;\n"
      "  bit a_held, b_held, a_kept, b_cleared;\n"
      "  initial begin\n"
      "    take(a, b);\n"
      "    a = make();\n"
      "    fill(b);\n"
      "    a_held = a != null;\n"
      "    b_held = b != null;\n"
      "    take(a, b);\n"
      "    a_kept = a != null;\n"
      "    b_cleared = b == null;\n"
      "  end\n"
      "endmodule\n",
      f,
      {{"make",
        [&first](std::vector<DpiArgValue>&) {
          return DpiArgValue::FromChandle(&first);
        }},
       {"fill",
        [&second](std::vector<DpiArgValue>& args) {
          args[0] = DpiArgValue::FromChandle(&second);
          return DpiArgValue::FromInt(0);
        }},
       {"take", [&seen](std::vector<DpiArgValue>& args) {
          seen.push_back(args[0].AsChandle());
          seen.push_back(args[1].AsChandle());
          args[1] = DpiArgValue::FromChandle(nullptr);
          return DpiArgValue::FromInt(0);
        }}});
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(seen, (std::vector<SvChandle>{nullptr, nullptr, &first, &second}));
  for (const char* name : {"a_held", "b_held", "a_kept", "b_cleared"}) {
    EXPECT_EQ(f.ctx.FindVariable(name)->value.ToUint64(), 1U) << name;
  }
}

DpiArgValue Doubled(const DpiArgValue& value) {
  return DpiValueOfKind(DpiArgValue::FromReal(value.AsReal() * 2), value.type);
}

TEST(DpiAggregateFormalInADesign, RealMembersCrossByTheirValuesBothWays) {
  std::vector<double> seen;
  EXPECT_TRUE(
      AfterTheCall(
          {.formals = "inout mix_t io",
           .decls = "typedef struct { byte n; real r; shortreal s; "
                    "realtime t; } mix_t;\n"
                    "  mix_t a = '{5, 1.25, 0.375, 3.5};",
           .actuals = "a",
           .check = "a.n == 5 && a.r == 2.5 && a.s == 0.75 && a.t == 7.0",
           .watched = "events"},
          [&seen](std::vector<DpiArgValue>& args) {
            for (std::size_t m = 1; m < args[0].elements.size(); ++m) {
              seen.push_back(args[0].elements[m].AsReal());
              args[0].elements[m] = Doubled(args[0].elements[m]);
            }
            return DpiArgValue::FromInt(0);
          })
          .holds);
  EXPECT_EQ(seen, (std::vector<double>{1.25, 0.375, 3.5}));
}

TEST(DpiAggregateFormalInADesign, ATimeMemberCrossesWithBothOfItsHalves) {
  std::vector<uint32_t> seen;
  EXPECT_TRUE(
      AfterTheCall({.formals = "inout stamp_t io",
                    .decls = "typedef struct { byte n; time t; } stamp_t;\n"
                             "  stamp_t a = '{5, 64'h7_0000_0009};",
                    .actuals = "a",
                    .check = "a.n == 5 && a.t === 64'h3_0000_0004",
                    .watched = "events"},
                   [&seen](std::vector<DpiArgValue>& args) {
                     DpiArgValue& stamp = args[0].elements[1];
                     for (const SvLogicVecVal& word : stamp.AsLogicVecWords()) {
                       seen.push_back(word.aval);
                     }
                     stamp = DpiValueOfKind(
                         DpiArgValue::FromLongint(0x3'0000'0004LL),
                         DataTypeKind::kTime);
                     return DpiArgValue::FromInt(0);
                   })
          .holds);
  EXPECT_EQ(seen, (std::vector<uint32_t>{9U, 7U}));
}

TEST(DpiAggregateFormalInADesign, AMembersArrayOfRealsCrossesByItsValues) {
  std::vector<double> seen;
  EXPECT_TRUE(AfterTheCall({.formals = "inout list_t io",
                            .decls = "typedef struct { real r [2]; } list_t;\n"
                                     "  list_t a = '{r: '{1.5, -2.25}};",
                            .actuals = "a",
                            .check = "a.r[0] == 3.0 && a.r[1] == -4.5",
                            .watched = "events"},
                           [&seen](std::vector<DpiArgValue>& args) {
                             for (DpiArgValue& r :
                                  args[0].elements[0].elements) {
                               seen.push_back(r.AsReal());
                               r = Doubled(r);
                             }
                             return DpiArgValue::FromInt(0);
                           })
                  .holds);
  EXPECT_EQ(seen, (std::vector<double>{1.5, -2.25}));
}

TEST(DpiAggregateFormalInADesign, AnArrayOfRealsTakesAZeroOfTheOtherSign) {
  EXPECT_TRUE(AfterTheCall({.formals = "inout real io [2]",
                            .decls = "real a [2] = '{0.0, 1.5};",
                            .actuals = "a",
                            .check = "$realtobits(a[0]) == 64'h1 << 63 && "
                                     "a[1] == -1.5",
                            .watched = "events"},
                           [](std::vector<DpiArgValue>& args) {
                             for (DpiArgValue& r : args[0].elements) {
                               r = DpiArgValue::FromReal(-r.AsReal());
                             }
                             return DpiArgValue::FromInt(0);
                           })
                  .holds);
}

std::vector<int32_t> LeavesRaisedBy100(const DpiCallInADesign& call) {
  std::vector<int32_t> seen;
  EXPECT_TRUE(AfterTheCall(call,
                           [&seen](std::vector<DpiArgValue>& args) {
                             VisitDpiLeaves(args[0], [&](DpiArgValue& leaf) {
                               seen.push_back(leaf.AsInt());
                               leaf = DpiValueOfKind(
                                   DpiArgValue::FromInt(leaf.AsInt() + 100),
                                   leaf.type);
                             });
                             return DpiArgValue::FromInt(0);
                           })
                  .holds)
      << call.decls;
  return seen;
}

constexpr const char* kPairs =
    "typedef struct { byte k; shortint v; } pair_t;\n"
    "  typedef struct { pair_t p [1:0]; int n; } pairs_t;\n"
    "  pairs_t a;\n";

TEST(DpiAggregateFormalInADesign,
     EachStructureOfAMembersArrayCrossesLowestIndexFirst) {
  EXPECT_EQ(
      LeavesRaisedBy100(
          {.formals = "inout pairs_t io",
           .decls = std::string(kPairs) +
                    "  pair_t one = '{1, 10}, two = '{2, 20};\n"
                    "  initial begin\n"
                    "    a.p[1] = one; a.p[0] = two; a.n = 7;\n"
                    "  end",
           .actuals = "a",
           .check = "a.p[0].k == 102 && a.p[0].v == 120 && a.p[1].k == 101 && "
                    "a.p[1].v == 110 && a.n == 107",
           .watched = "events"}),
      (std::vector<int32_t>{2, 20, 1, 10, 7}));
}

TEST(DpiAggregateFormalInADesign, AnOutputFillsAMembersArrayOfStructures) {
  auto pair = [](int32_t k, int32_t v) {
    return DpiStructOf(
        {DpiValueOfKind(DpiArgValue::FromInt(k), DataTypeKind::kByte),
         DpiValueOfKind(DpiArgValue::FromInt(v), DataTypeKind::kShortint)});
  };
  EXPECT_TRUE(
      AfterTheCall(
          {.formals = "output pairs_t o",
           .decls = kPairs,
           .actuals = "a",
           .check = "a.p[0].k == 3 && a.p[0].v == 30 && a.p[1].k == 4 && "
                    "a.p[1].v == 40 && a.n == 9",
           .watched = "events"},
          ForeignWriting({DpiStructOf({DpiStructOf({pair(3, 30), pair(4, 40)}),
                                       DpiArgValue::FromInt(9)})}))
          .holds);
}

TEST(DpiAggregateFormalInADesign,
     EachElementOfAMembersTwoDimensionsCrossesLastDimensionFastest) {
  EXPECT_EQ(
      LeavesRaisedBy100(
          {.formals = "inout grid_t io",
           .decls =
               "typedef struct { int m [2][3:1]; byte t; } grid_t;\n"
               "  grid_t a;\n"
               "  initial begin\n"
               "    for (int i = 0; i < 2; i++)\n"
               "      for (int j = 1; j < 4; j++) a.m[i][j] = 10 * i + j;\n"
               "    a.t = 5;\n"
               "  end",
           .actuals = "a",
           .check = "a.m[0][1] == 101 && a.m[0][2] == 102 && a.m[0][3] == 103 "
                    "&& a.m[1][1] == 111 && a.m[1][2] == 112 && "
                    "a.m[1][3] == 113 && a.t == 105",
           .watched = "events"}),
      (std::vector<int32_t>{1, 2, 3, 11, 12, 13, 5}));
}

TEST(DpiAggregateFormalInADesign, AMembersTwoDimensionsOfStructuresCross) {
  EXPECT_EQ(LeavesRaisedBy100(
                {.formals = "inout cells_t io",
                 .decls = "typedef struct { byte k; shortint v; } cell_t;\n"
                          "  typedef struct { cell_t q [1:2][1:0]; } cells_t;\n"
                          "  cells_t a; cell_t c;\n"
                          "  initial\n"
                          "    for (int i = 1; i < 3; i++)\n"
                          "      for (int j = 0; j < 2; j++) begin\n"
                          "        c.k = 10 * i + j; c.v = 100 * i + j;\n"
                          "        a.q[i][j] = c;\n"
                          "      end",
                 .actuals = "a",
                 .check = "a.q[1][0].k == 110 && a.q[1][1].v == 201 && "
                          "a.q[2][0].v == 300 && a.q[2][1].k == 121",
                 .watched = "events"}),
            (std::vector<int32_t>{10, 100, 11, 101, 20, 200, 21, 201}));
}

TEST(DpiAggregateFormalInADesign,
     AMembersArrayNamedByATypedefCrossesAsOneWrittenOut) {
  EXPECT_EQ(LeavesRaisedBy100(
                {.formals = "inout rows_t io",
                 .decls = "typedef int row_t [2:0];\n"
                          "  typedef struct { row_t m; int t; } rows_t;\n"
                          "  rows_t a;\n"
                          "  initial begin\n"
                          "    a.m[0] = 1; a.m[1] = 2; a.m[2] = 3; a.t = 4;\n"
                          "  end",
                 .actuals = "a",
                 .check = "a.m[0] == 101 && a.m[1] == 102 && a.m[2] == 103 && "
                          "a.t == 104",
                 .watched = "events"}),
            (std::vector<int32_t>{1, 2, 3, 4}));
}

TEST(DpiAggregateFormalInADesign, AMembersArrayOfStringsCrossesByItsTexts) {
  std::vector<std::string> seen;
  EXPECT_TRUE(
      AfterTheCall(
          {.formals = "inout names_t io",
           .decls = "typedef struct { string s [2]; } names_t;\n"
                    "  names_t a;\n"
                    "  initial begin a.s[0] = \"ab\"; a.s[1] = \"cde\"; end",
           .actuals = "a",
           .check = "a.s[0] == \"ab!\" && a.s[1] == \"cde!\"",
           .watched = "events"},
          [&seen](std::vector<DpiArgValue>& args) {
            VisitDpiLeaves(args[0], [&seen](DpiArgValue& leaf) {
              seen.push_back(leaf.AsString());
              leaf = DpiArgValue::FromString(seen.back() + "!");
            });
            return DpiArgValue::FromInt(0);
          })
          .holds);
  EXPECT_EQ(seen, (std::vector<std::string>{"ab", "cde"}));
}

}  // namespace
