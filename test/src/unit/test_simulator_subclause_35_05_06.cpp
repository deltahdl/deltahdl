#include <gtest/gtest.h>

#include <cstddef>
#include <vector>

#include "helpers_dpi_design_call.h"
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

}  // namespace
