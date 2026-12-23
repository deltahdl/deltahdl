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

using Words = std::vector<uint32_t>;

Words WordsOf(const DpiArgValue& value) {
  Words words;
  for (const SvLogicVecVal& word : value.AsLogicVecWords()) {
    words.insert(words.end(), {word.aval, word.bval});
  }
  return words;
}

TEST(DpiPackedFormalInADesign, PackedStructuresAndUnionsCrossAsOneArray) {
  std::vector<DataTypeKind> kinds;
  std::vector<Words> seen;
  EXPECT_TRUE(
      AfterTheCall(
          {.formals =
               "inout head_t a,\n"
               "    inout struct packed { bit [7:0] k; bit [31:0] v; } b,\n"
               "    inout union packed { logic [3:0] n; bit [1:0][1:0] m; } c",
           .decls = "typedef struct packed { logic [3:0] op; bit [31:0] arg; } "
                    "head_t;\n"
                    "  head_t h = '{4'b1x0z, 32'h1234_5678};\n"
                    "  bit [39:0] p = 40'hab_0000_0001;\n"
                    "  logic [3:0] u = 4'b01zx;",
           .actuals = "h, p, u",
           .check = "h.op === 4'b0z1x && h.arg == 32'h9 && "
                    "p == 40'h5_0000_0006 && u === 4'b1010",
           .watched = "events"},
          [&](std::vector<DpiArgValue>& args) {
            for (const DpiArgValue& arg : args) {
              kinds.push_back(arg.type);
              seen.push_back(WordsOf(arg));
            }
            args[0] = DpiArgValue::FromLogicVecWords({{9, 0}, {3, 5}}, 36,
                                                     DataTypeKind::kLogic);
            args[1] = DpiArgValue::FromLogicVecWords({{6, 0}, {5, 0}}, 40,
                                                     DataTypeKind::kBit);
            args[2] = DpiArgValue::FromLogicVecWords({{0xA, 0}}, 4,
                                                     DataTypeKind::kLogic);
            return DpiArgValue::FromInt(0);
          })
          .holds);
  EXPECT_EQ(kinds,
            (std::vector<DataTypeKind>{DataTypeKind::kLogic, DataTypeKind::kBit,
                                       DataTypeKind::kLogic}));
  EXPECT_EQ(seen, (std::vector<Words>{
                      {0x12345678, 0, 0xC, 5}, {1, 0, 0xAB, 0}, {5, 3}}));
}

TEST(DpiEnumFormalInADesign, AnEnumerationCrossesInItsBaseType) {
  std::vector<DataTypeKind> kinds;
  int32_t plain = 0;
  Words wide;
  EXPECT_TRUE(
      AfterTheCall(
          {.formals = "input plain_t a, inout wide_t b, output state_t c",
           .decls = "typedef enum { LOW = -70000, NEXT } plain_t;\n"
                    "  typedef enum bit [39:0] { W0 = 40'h1, "
                    "W1 = 40'hab_0000_0002 } wide_t;\n"
                    "  typedef enum logic [3:0] { S0 = 4'b0001, SX = 4'b1x0z } "
                    "state_t;\n"
                    "  wide_t w = W1;\n"
                    "  state_t s = S0;",
           .actuals = "NEXT, w, s",
           .check = "w == W0 && s === SX",
           .watched = "events"},
          [&](std::vector<DpiArgValue>& args) {
            for (const DpiArgValue& arg : args) kinds.push_back(arg.type);
            plain = args[0].AsInt();
            wide = WordsOf(args[1]);
            args[1] = DpiArgValue::FromLogicVecWords({{1, 0}, {0, 0}}, 40,
                                                     DataTypeKind::kBit);
            args[2] = DpiArgValue::FromLogicVecWords({{0xC, 5}}, 4,
                                                     DataTypeKind::kLogic);
            return DpiArgValue::FromInt(0);
          })
          .holds);
  EXPECT_EQ(kinds,
            (std::vector<DataTypeKind>{DataTypeKind::kInt, DataTypeKind::kBit,
                                       DataTypeKind::kLogic}));
  EXPECT_EQ(plain, -69999);
  EXPECT_EQ(wide, (Words{2, 0, 0xAB, 0}));
}

TEST(DpiPackedFormalInADesign, ATypedefCrossesAsTheTypeItNames) {
  std::vector<Words> seen;
  int flag = -1;
  EXPECT_TRUE(
      AfterTheCall(
          {.formals = "inout byte_t a, inout flag_t b, inout grid_t c,\n"
                      "    output count_t d",
           .decls = "typedef logic [7:0] byte_t;\n"
                    "  typedef bit flag_t;\n"
                    "  typedef logic [1:0][3:0] grid_t;\n"
                    "  typedef int unsigned count_t;\n"
                    "  byte_t x = 8'b1x0z_0101;\n"
                    "  flag_t y = 1;\n"
                    "  grid_t z = 8'h9c;\n"
                    "  longint n;",
           .actuals = "x, y, z, n",
           .check = "x === 8'h5a && y == 0 && z === 8'h3c && "
                    "n == 64'hffff_fff0",
           .watched = "events"},
          [&](std::vector<DpiArgValue>& args) {
            flag = args[1].AsBit();
            for (const DpiArgValue& arg : args) seen.push_back(WordsOf(arg));
            args[0] = DpiArgValue::FromLogicVecWords({{0x5A, 0}}, 8,
                                                     DataTypeKind::kLogic);
            args[1] = DpiArgValue::FromBit(0);
            args[2] = DpiArgValue::FromLogicVecWords({{0x3C, 0}}, 8,
                                                     DataTypeKind::kLogic);
            args[3] = DpiArgValue::FromInt(-16);
            return DpiArgValue::FromInt(0);
          })
          .holds);
  EXPECT_EQ(flag, 1);
  EXPECT_EQ(seen, (std::vector<Words>{{0xC5, 0x50}, {}, {0x9C, 0}, {}}));
}

TEST(DpiAggregateFormalInADesign, MembersOfTypesWrittenInPlaceCross) {
  std::vector<int32_t> small;
  Words packed;
  EXPECT_TRUE(
      AfterTheCall(
          {.formals = "inout rec_t io",
           .decls = "typedef struct {\n"
                    "    enum byte { LOW = -3, HIGH = 9 } e;\n"
                    "    struct packed { logic [3:0] hi; bit [3:0] lo; } p;\n"
                    "    struct { shortint x; } s;\n"
                    "  } rec_t;\n"
                    "  rec_t a;\n"
                    "  initial begin\n"
                    "    a.e = LOW; a.p = 8'b1x0z_0110; a.s.x = 7;\n"
                    "  end",
           .actuals = "a",
           .check = "a.e == HIGH && a.p === 8'b0110_1001 && a.s.x == 107",
           .watched = "events"},
          [&](std::vector<DpiArgValue>& args) {
            std::vector<DpiArgValue>& members = args[0].elements;
            DpiArgValue& inner = members[2].elements[0];
            small = {members[0].AsInt(), inner.AsInt()};
            packed = WordsOf(members[1]);
            members[0] =
                DpiValueOfKind(DpiArgValue::FromInt(9), DataTypeKind::kByte);
            members[1] = DpiArgValue::FromLogicVecWords({{0x69, 0}}, 8,
                                                        DataTypeKind::kLogic);
            inner = DpiValueOfKind(DpiArgValue::FromInt(107),
                                   DataTypeKind::kShortint);
            return DpiArgValue::FromInt(0);
          })
          .holds);
  EXPECT_EQ(small, (std::vector<int32_t>{-3, 7}));
  EXPECT_EQ(packed, (Words{0xC6, 0x50}));
}

std::vector<DpiArg> FormalsOfTheImportIn(const std::string& items) {
  SimFixture f;
  RunWithForeignFunctions("module t;\n" + items + "endmodule\n", f, {});
  EXPECT_TRUE(f.diag.Diagnostics().empty()) << items;
  return f.ctx.AcquireDpiRuntime().Imports().at(0).args;
}

TEST(DpiFormalTypeInADesign, AnUnsizedPackedDimensionMakesAPackedArray) {
  const std::vector<DpiArg> kFormals = FormalsOfTheImportIn(
      "  import \"DPI-C\" function void f(input bit [] v, input bit s);\n");
  ASSERT_EQ(kFormals.size(), 2U);
  EXPECT_TRUE(kFormals[0].is_packed_array);
  EXPECT_FALSE(kFormals[1].is_packed_array);
}

TEST(DpiFormalTypeInADesign, ABoundReadsTheParameterOfItsOwnScope) {
  const std::vector<DpiArg> kFormals = FormalsOfTheImportIn(
      "  localparam int N = 1;\n"
      "  if (1) begin : g localparam int N = 3; end\n"
      "  import \"DPI-C\" function void f(input int a [N:0]);\n");
  ASSERT_EQ(kFormals.size(), 1U);
  ASSERT_EQ(kFormals[0].unpacked_dims.size(), 1U);
  EXPECT_EQ(kFormals[0].unpacked_dims[0].low, 0);
  EXPECT_EQ(kFormals[0].unpacked_dims[0].high, 1);
}

int ValueSeenByTheForeignFunction(const std::string& src) {
  int seen = 0;
  SimFixture f;
  RunWithForeignFunctions(src, f, {{"f", [&](std::vector<DpiArgValue>& args) {
                                      seen = args[0].AsInt();
                                      return DpiArgValue::FromInt(0);
                                    }}});
  EXPECT_TRUE(f.diag.Diagnostics().empty()) << src;
  return seen;
}

TEST(DpiFormalTypeInADesign, ATypedefOfAPackageAndARenamedEnumerationCross) {
  EXPECT_EQ(ValueSeenByTheForeignFunction(
                "package p;\n"
                "  typedef int my_t;\n"
                "  import \"DPI-C\" function void f(input my_t a);\n"
                "endpackage\n"
                "module t; initial p::f(5); endmodule\n"),
            5);
  EXPECT_EQ(ValueSeenByTheForeignFunction(
                "package p; typedef enum { A, B } e_t; endpackage\n"
                "module t;\n"
                "  typedef p::e_t t_t;\n"
                "  import \"DPI-C\" function void f(input t_t x);\n"
                "  initial f(p::B);\n"
                "endmodule\n"),
            1);
}

TEST(DpiFormalTypeInADesign, APackedUnionIsAPackedArrayAndARenamedStructIsNot) {
  const std::vector<DpiArg> kUnion = FormalsOfTheImportIn(
      "  typedef union packed { logic [7:0] x; bit [1:0][3:0] y; } u_t;\n"
      "  import \"DPI-C\" function void f(input u_t u);\n");
  ASSERT_EQ(kUnion.size(), 1U);
  EXPECT_EQ(kUnion[0].type, DataTypeKind::kLogic);
  EXPECT_EQ(kUnion[0].width, 8U);
  EXPECT_TRUE(kUnion[0].is_packed_array);
  const std::vector<DpiArg> kStruct = FormalsOfTheImportIn(
      "  typedef struct { byte a; int b; } s_t;\n"
      "  typedef s_t r_t;\n"
      "  import \"DPI-C\" function void f(input r_t s);\n");
  ASSERT_EQ(kStruct.size(), 1U);
  EXPECT_EQ(kStruct[0].type, DataTypeKind::kStruct);
  ASSERT_EQ(kStruct[0].members.size(), 2U);
  EXPECT_EQ(kStruct[0].members[0].type, DataTypeKind::kByte);
  EXPECT_EQ(kStruct[0].members[1].type, DataTypeKind::kInt);
}

}  // namespace
