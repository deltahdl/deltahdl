#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_dpi_declared_import.h"
#include "helpers_dpi_design_call.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"

using namespace delta;

namespace {

struct ValuesOfAType {
  std::string type;
  std::string equals;
  std::string held;
  DpiArgValue same;
  std::string given;
  DpiArgValue other;
};

std::vector<ValuesOfAType> TwoValuesOfEachType() {
  return {
      {"byte", "==", "-3", DpiArgValue::FromInt(-3), "4",
       DpiArgValue::FromInt(4)},
      {"shortint", "==", "-300", DpiArgValue::FromInt(-300), "5",
       DpiArgValue::FromInt(5)},
      {"int", "==", "7", DpiArgValue::FromInt(7), "99",
       DpiArgValue::FromInt(99)},
      {"longint", "==", "64'sd9000000000",
       DpiArgValue::FromLongint(9'000'000'000LL), "64'sd9000001000",
       DpiArgValue::FromLongint(9'000'001'000LL)},
      {"real", "==", "1.5", DpiArgValue::FromReal(1.5), "2.25",
       DpiArgValue::FromReal(2.25)},
      {"shortreal", "==", "0.5", DpiArgValue::FromReal(0.5), "0.25",
       DpiArgValue::FromReal(0.25)},
      {"realtime", "==", "3.0", DpiArgValue::FromReal(3.0), "4.5",
       DpiArgValue::FromReal(4.5)},
      {"string", "==", "\"abc\"", DpiArgValue::FromString("abc"), "\"zabc\"",
       DpiArgValue::FromString("zabc")},
      {"integer", "===", "5", DpiArgValue::FromLogicVec({5U, 0U}),
       "32'hxxxx_0000", DpiArgValue::FromLogicVec({0xFFFF0000U, 0xFFFF0000U})},
      {"time", "===", "64'd5", DpiArgValue::FromLongint(5), "64'd6",
       DpiArgValue::FromLongint(6)},
      {"bit", "===", "1'b0", DpiArgValue::FromBit(0), "1'b1",
       DpiArgValue::FromBit(1)},
      {"logic", "===", "1'b0", DpiArgValue::FromLogic(0), "1'bz",
       DpiArgValue::FromLogic(2)},
      {"reg", "===", "1'b1",
       DpiValueOfKind(DpiArgValue::FromLogic(1), DataTypeKind::kReg), "1'bx",
       DpiValueOfKind(DpiArgValue::FromLogic(3), DataTypeKind::kReg)},
      {"bit [7:0]", "===", "8'h3c",
       DpiArgValue::FromLogicVecWords({{0x3CU, 0U}}, 8, DataTypeKind::kBit),
       "8'h5a",
       DpiArgValue::FromLogicVecWords({{0x5AU, 0U}}, 8, DataTypeKind::kBit)},
      {"logic [39:0]", "===", "40'h01_0000_0002",
       DpiArgValue::FromLogicVecWords({{2U, 0U}, {1U, 0U}}, 40,
                                      DataTypeKind::kLogic),
       "40'hx1_0000_0002",
       DpiArgValue::FromLogicVecWords({{2U, 0U}, {0xF1U, 0xF0U}}, 40,
                                      DataTypeKind::kLogic)},
  };
}

DpiCallInADesign CallWithOneActual(const std::string& direction,
                                   const ValuesOfAType& values,
                                   const std::string& expected) {
  return {.formals = direction + " " + values.type + " o",
          .decls = values.type + " a = " + values.held + ";",
          .actuals = "a",
          .check = "a " + values.equals + " " + expected,
          .watched = "a"};
}

TEST(DpiValueChangeInADesign, AnActualGivenAnotherValueWakesItsWaiterOnce) {
  for (const std::string kDirection : {"output", "inout"}) {
    for (const ValuesOfAType& values : TwoValuesOfEachType()) {
      const DpiCallOutcome kOutcome =
          AfterTheCall(CallWithOneActual(kDirection, values, values.given),
                       ForeignWriting({values.other}));
      EXPECT_EQ(kOutcome.events, 1U) << kDirection << " " << values.type;
      EXPECT_TRUE(kOutcome.holds) << kDirection << " " << values.type;
    }
  }
}

TEST(DpiValueChangeInADesign, AnActualGivenItsOwnValueWakesNoWaiter) {
  for (const std::string kDirection : {"output", "inout"}) {
    for (const ValuesOfAType& values : TwoValuesOfEachType()) {
      const DpiCallOutcome kOutcome =
          AfterTheCall(CallWithOneActual(kDirection, values, values.held),
                       ForeignWriting({values.same}));
      EXPECT_EQ(kOutcome.events, 0U) << kDirection << " " << values.type;
      EXPECT_TRUE(kOutcome.holds) << kDirection << " " << values.type;
    }
  }
}

TEST(DpiValueChangeInADesign, AnInputActualIsLeftAloneWhateverTheImportWrites) {
  const DpiCallOutcome kOutcome = AfterTheCall({.formals = "input int i",
                                                .decls = "int a = 5;",
                                                .actuals = "a",
                                                .check = "a == 5",
                                                .watched = "a"},
                                               ForeignWriting({
                                                   DpiArgValue::FromInt(-1),
                                               }));
  EXPECT_EQ(kOutcome.events, 0U);
  EXPECT_TRUE(kOutcome.holds);
}

DpiCallOutcome AfterAMixedCall(const std::string& watched) {
  return AfterTheCall(
      {.formals = "input int i, output int o, inout int kept, inout int moved",
       .decls = "int a = 3, b = 8, c = 70, d = 20;",
       .actuals = "a, b, c, d",
       .check = "a == 3 && b == 55 && c == 70 && d == 25",
       .watched = watched},
      ForeignWriting({DpiArgValue::FromInt(123), DpiArgValue::FromInt(55),
                      DpiArgValue::FromInt(70), DpiArgValue::FromInt(25)}));
}

TEST(DpiValueChangeInADesign, OnlyTheActualsGivenAnotherValueWakeTheirWaiters) {
  for (const auto& [kWatched, kEvents] :
       std::vector<std::pair<std::string, uint64_t>>{
           {"a", 0U}, {"b", 1U}, {"c", 0U}, {"d", 1U}}) {
    const DpiCallOutcome kOutcome = AfterAMixedCall(kWatched);
    EXPECT_EQ(kOutcome.events, kEvents) << kWatched;
    EXPECT_TRUE(kOutcome.holds) << kWatched;
  }
}

struct AnOutputActual {
  uint32_t width = 32;
  bool is_4state = true;
  std::string_view arg = "a";
};

struct AnOutputActualInADesign {
  SimFixture f;
  int events = 0;

  AnOutputActualInADesign(AnOutputActual decl, int32_t actual, int32_t wrote) {
    DpiRtFunction func;
    func.c_name = "c_set_out";
    func.sv_name = "set_out";
    func.return_type = DataTypeKind::kVoid;
    func.args = {DpiArg{"o", DataTypeKind::kInt, Direction::kOutput}};
    func.arg_impl = [wrote](std::vector<DpiArgValue>& a) {
      a[0] = DpiArgValue::FromInt(wrote);
      return DpiArgValue::FromInt(0);
    };
    DeclareImport(f.ctx, std::move(func));
    auto* var = f.ctx.CreateVariable("a", decl.width);
    var->is_4state = decl.is_4state;
    var->value =
        MakeLogic4VecVal(f.arena, decl.width, static_cast<uint64_t>(actual));
    int* events_slot = &events;
    var->AddWatcher([events_slot]() {
      ++*events_slot;
      return false;
    });
    EvalFunctionCall(ParseExprFrom("set_out(" + std::string(decl.arg) + ")", f),
                     f.ctx, f.arena);
  }

  uint64_t Actual() { return f.ctx.FindVariable("a")->value.ToUint64(); }
};

TEST(DpiValueChangeInADesign, AnOutputActualAlteredByAnImportRaisesOneEvent) {
  AnOutputActualInADesign run(AnOutputActual{}, 7, 99);
  EXPECT_EQ(run.events, 1);
}

TEST(DpiValueChangeInADesign, ThePropagatedValueIsWhatTheImportWrote) {
  AnOutputActualInADesign run(AnOutputActual{}, 7, 99);
  EXPECT_EQ(run.Actual(), 99U);
}

TEST(DpiValueChangeInADesign, ATruncatedWritebackOfTheSameValueWakesNoWaiter) {
  const DpiCallOutcome kOutcome = AfterTheCall({.formals = "output int o",
                                                .decls = "bit [3:0] a = 5;",
                                                .actuals = "a",
                                                .check = "a == 5",
                                                .watched = "a"},
                                               ForeignWriting({
                                                   DpiArgValue::FromInt(21),
                                               }));
  EXPECT_EQ(kOutcome.events, 0U);
  EXPECT_TRUE(kOutcome.holds);
}

TEST(DpiValueChangeInADesign, ATruncatedWritebackToANewValueStillRaisesOne) {
  AnOutputActualInADesign run(AnOutputActual{4, false, "a"}, 5, 22);

  EXPECT_EQ(run.events, 1);
  EXPECT_EQ(run.Actual(), 6U);
}

TEST(DpiValueChangeInADesign, AnOutputActualNamingABitSelectStillPropagates) {
  AnOutputActualInADesign run(AnOutputActual{4, false, "a[1]"}, 5, 99);

  EXPECT_EQ(run.events, 1);
  EXPECT_EQ(run.Actual(), 7U);
}

}  // namespace
