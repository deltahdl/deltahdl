#include <gtest/gtest.h>

#include <cmath>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_declared_import.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/evaluation.h"

using namespace delta;

namespace {

TEST(PureDpiImportRegistry, PureFlagSurvivesRegistration) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_p";
  func.sv_name = "sv_p";
  func.return_type = DataTypeKind::kInt;
  func.is_pure = true;
  rt.RegisterImport(std::move(func));

  const auto* found = rt.FindImport("sv_p");
  ASSERT_NE(found, nullptr);
  EXPECT_TRUE(found->is_pure);
}

TEST(PureDpiImportRegistry, NonPureImportDistinguishable) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_n";
  func.sv_name = "sv_n";
  func.return_type = DataTypeKind::kInt;
  rt.RegisterImport(std::move(func));

  const auto* found = rt.FindImport("sv_n");
  ASSERT_NE(found, nullptr);
  EXPECT_FALSE(found->is_pure);
}

struct CountingPureEntries {
  DpiRuntime rt;
  int entries = 0;

  explicit CountingPureEntries(bool is_pure) {
    DpiRtFunction func;
    func.c_name = "c_square";
    func.sv_name = "square";
    func.return_type = DataTypeKind::kInt;
    func.args = {DpiArg{"x", DataTypeKind::kInt, Direction::kInput}};
    func.is_pure = is_pure;
    func.impl = [this](const std::vector<DpiArgValue>& a) {
      ++entries;
      return DpiArgValue::FromInt(a[0].AsInt() * a[0].AsInt());
    };
    rt.RegisterImport(std::move(func));
  }

  int Squaring(int x) {
    return rt
        .CallImportReusingPureResult(*rt.FindImport("square"),
                                     {DpiArgValue::FromInt(x)})
        .AsInt();
  }
};

TEST(PureDpiCallRemoval, TheSecondPureCallOnOneValueIsNotComputed) {
  CountingPureEntries declared(true);
  declared.Squaring(7);
  declared.Squaring(7);
  EXPECT_EQ(declared.entries, 1);
}

TEST(PureDpiCallRemoval, TheReusedValueIsWhatTheFirstCallComputed) {
  CountingPureEntries declared(true);
  EXPECT_EQ(declared.Squaring(7), declared.Squaring(7));
}

TEST(PureDpiCallRemoval, ADifferentValueIsComputedAfresh) {
  CountingPureEntries declared(true);
  declared.Squaring(7);
  EXPECT_EQ(declared.Squaring(8), 64);
}

TEST(PureDpiCallRemoval, AValueSeenBeforeIsStillReusedAfterAnother) {
  CountingPureEntries declared(true);
  declared.Squaring(7);
  declared.Squaring(8);
  declared.Squaring(7);
  EXPECT_EQ(declared.entries, 2);
}

TEST(PureDpiCallRemoval, AnImportWithoutThePropertyIsEnteredEveryTime) {
  CountingPureEntries declared(false);
  declared.Squaring(7);
  declared.Squaring(7);
  EXPECT_EQ(declared.entries, 2);
}

TEST(PureDpiCallRemoval, AnOrdinaryCallIsMadeAfterAReusableOneWasAnswered) {
  CountingPureEntries declared(true);
  declared.Squaring(7);
  declared.rt.CallImport("square", {DpiArgValue::FromInt(7)});
  EXPECT_EQ(declared.entries, 2);
}

DpiArgValue OfType(DpiArgValue value, DataTypeKind kind) {
  value.type = kind;
  return value;
}

DpiArgValue ArrayOf(std::vector<DpiArgValue> elements,
                    std::vector<DpiArrayRange> ranges) {
  DpiArgValue array;
  array.elements = std::move(elements);
  array.ranges = std::move(ranges);
  return array;
}

int EntriesOfTwoPureCalls(const std::vector<DpiArgValue>& first,
                          const std::vector<DpiArgValue>& second) {
  DpiRuntime rt;
  int entries = 0;
  DpiRtFunction func;
  func.c_name = "c_f";
  func.sv_name = "f";
  func.return_type = DataTypeKind::kInt;
  func.is_pure = true;
  func.impl = [&entries](const std::vector<DpiArgValue>&) {
    return DpiArgValue::FromInt(++entries);
  };
  rt.RegisterImport(std::move(func));
  rt.CallImportReusingPureResult(*rt.FindImport("f"), first);
  rt.CallImportReusingPureResult(*rt.FindImport("f"), second);
  return entries;
}

struct TwoInputs {
  std::string what;
  DpiArgValue one;
  DpiArgValue other;
};

std::vector<TwoInputs> DifferingInputsOfEachType() {
  static int first_object = 0;
  static int second_object = 0;
  return {
      {"int", DpiArgValue::FromInt(1), DpiArgValue::FromInt(2)},
      {"longint", DpiArgValue::FromLongint(1),
       DpiArgValue::FromLongint(0x1'0000'0001LL)},
      {"time", OfType(DpiArgValue::FromLongint(1), DataTypeKind::kTime),
       OfType(DpiArgValue::FromLongint(0x1'0000'0001LL), DataTypeKind::kTime)},
      {"real", DpiArgValue::FromReal(1.0e-7), DpiArgValue::FromReal(2.0e-7)},
      {"real zeros", DpiArgValue::FromReal(0.0), DpiArgValue::FromReal(-0.0)},
      {"shortreal",
       OfType(DpiArgValue::FromReal(0x1p-30), DataTypeKind::kShortreal),
       OfType(DpiArgValue::FromReal(0x1p-31), DataTypeKind::kShortreal)},
      {"realtime", OfType(DpiArgValue::FromReal(1.0), DataTypeKind::kRealtime),
       OfType(DpiArgValue::FromReal(2.0), DataTypeKind::kRealtime)},
      {"string", DpiArgValue::FromString("a"), DpiArgValue::FromString("b")},
      {"chandle", DpiArgValue::FromChandle(&first_object),
       DpiArgValue::FromChandle(&second_object)},
      {"bit", DpiArgValue::FromBit(0), DpiArgValue::FromBit(1)},
      {"logic", DpiArgValue::FromLogic(0), DpiArgValue::FromLogic(2)},
      {"reg", OfType(DpiArgValue::FromLogic(1), DataTypeKind::kReg),
       OfType(DpiArgValue::FromLogic(3), DataTypeKind::kReg)},
      {"integer aval", DpiArgValue::FromLogicVec({1U, 0U}),
       DpiArgValue::FromLogicVec({2U, 0U})},
      {"integer bval", DpiArgValue::FromLogicVec({1U, 0U}),
       DpiArgValue::FromLogicVec({1U, 1U})},
      {"packed array",
       DpiArgValue::FromLogicVecWords({{1U, 0U}, {2U, 0U}}, 40,
                                      DataTypeKind::kLogic),
       DpiArgValue::FromLogicVecWords({{1U, 0U}, {2U, 2U}}, 40,
                                      DataTypeKind::kLogic)},
      {"unpacked array",
       ArrayOf({DpiArgValue::FromInt(1), DpiArgValue::FromInt(23)}, {}),
       ArrayOf({DpiArgValue::FromInt(12), DpiArgValue::FromInt(3)}, {})},
  };
}

TEST(PureDpiCallRemoval, AnotherValueOfEachTypeIsComputedAfresh) {
  for (const TwoInputs& inputs : DifferingInputsOfEachType()) {
    EXPECT_EQ(EntriesOfTwoPureCalls({inputs.one}, {inputs.other}), 2)
        << inputs.what;
  }
}

TEST(PureDpiCallRemoval, AnEqualValueOfEachTypeReusesTheResult) {
  for (const TwoInputs& inputs : DifferingInputsOfEachType()) {
    EXPECT_EQ(EntriesOfTwoPureCalls({inputs.one}, {inputs.one}), 1)
        << inputs.what;
    EXPECT_EQ(EntriesOfTwoPureCalls({inputs.other}, {inputs.other}), 1)
        << inputs.what;
  }
}

TEST(PureDpiCallRemoval, StringsThatHoldTheMarksBetweenThemStayApart) {
  const std::string kKind =
      std::to_string(static_cast<int>(DataTypeKind::kString));
  for (const std::string& mark : {"|" + kKind + ":", "|" + kKind + ":1\""}) {
    EXPECT_EQ(
        EntriesOfTwoPureCalls({DpiArgValue::FromString("a" + mark + "b"),
                               DpiArgValue::FromString("c")},
                              {DpiArgValue::FromString("a"),
                               DpiArgValue::FromString("b" + mark + "c")}),
        2)
        << mark;
  }
}

TEST(PureDpiCallRemoval, AnOpenArrayWithAnotherRangeIsComputedAfresh) {
  const std::vector<DpiArgValue> kElements = {DpiArgValue::FromInt(5),
                                              DpiArgValue::FromInt(6)};
  EXPECT_EQ(EntriesOfTwoPureCalls({ArrayOf(kElements, {{1, 2}})},
                                  {ArrayOf(kElements, {{2, 1}})}),
            2);
  EXPECT_EQ(EntriesOfTwoPureCalls({ArrayOf(kElements, {{1, 2}})},
                                  {ArrayOf(kElements, {{1, 2}})}),
            1);
}

struct CallingASquaringImportTwice {
  SimFixture f;
  int entries = 0;
  uint64_t first = 0;
  uint64_t second = 0;

  CallingASquaringImportTwice(bool is_pure, int actual) {
    DpiRtFunction func;
    func.c_name = "c_square";
    func.sv_name = "square";
    func.return_type = DataTypeKind::kInt;
    func.args = {DpiArg{"v", DataTypeKind::kInt, Direction::kInput}};
    func.is_pure = is_pure;
    int* entries_slot = &entries;
    func.impl = [entries_slot](const std::vector<DpiArgValue>& a) {
      ++*entries_slot;
      return DpiArgValue::FromInt(a[0].AsInt() * a[0].AsInt());
    };
    DeclareImport(f.ctx, std::move(func));
    const Expr* call =
        ParseExprFrom("square(" + std::to_string(actual) + ")", f);
    first = EvalFunctionCall(call, f.ctx, f.arena).ToUint64();
    second = EvalFunctionCall(call, f.ctx, f.arena).ToUint64();
  }
};

TEST(DpiPureCallInADesign, ASecondCallOnEqualInputsReusesTheFirstResult) {
  CallingASquaringImportTwice run(true, 6);
  EXPECT_EQ(run.entries, 1);
}

TEST(DpiPureCallInADesign, TheReusedResultIsTheValueTheCallWouldCompute) {
  CallingASquaringImportTwice run(true, 6);
  EXPECT_EQ(run.second, 36U);
  EXPECT_EQ(run.first, 36U);
}

uint64_t TenMillionTimesTheSecond(DataTypeKind formal, const std::string& first,
                                  const std::string& second) {
  SimFixture f;
  DpiRtFunction func;
  func.c_name = "c_scale";
  func.sv_name = "scale";
  func.return_type = DataTypeKind::kInt;
  func.args = {DpiArg{"x", formal, Direction::kInput}};
  func.is_pure = true;
  func.impl = [](const std::vector<DpiArgValue>& a) {
    return DpiArgValue::FromInt(
        static_cast<int32_t>(std::lround(a[0].AsReal() * 1.0e7)));
  };
  DeclareImport(f.ctx, std::move(func));
  EvalFunctionCall(ParseExprFrom("scale(" + first + ")", f), f.ctx, f.arena);
  return EvalFunctionCall(ParseExprFrom("scale(" + second + ")", f), f.ctx,
                          f.arena)
      .ToUint64();
}

TEST(DpiPureCallInADesign, ACloseRealInputGetsItsOwnResult) {
  EXPECT_EQ(TenMillionTimesTheSecond(DataTypeKind::kReal, "1.0e-7", "2.0e-7"),
            2U);
}

TEST(DpiPureCallInADesign, AnotherRealtimeInputGetsItsOwnResult) {
  EXPECT_EQ(TenMillionTimesTheSecond(DataTypeKind::kRealtime, "1.0", "2.0"),
            20000000U);
}

TEST(DpiPureCallInADesign, AnImportWithoutThePropertyIsEnteredOnEveryCall) {
  CallingASquaringImportTwice run(false, 6);
  EXPECT_EQ(run.entries, 2);
}

}  // namespace
