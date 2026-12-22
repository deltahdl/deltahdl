#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "common/types.h"
#include "fixture_simulator.h"
#include "helpers_dpi_declared_import.h"
#include "helpers_dpi_design_call.h"
#include "helpers_dpi_take_int.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

TEST(DpiArgumentPassing, InputActualCoercedToFormalTypeOnCopyIn) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_take_int";
  func.sv_name = "take_int";
  func.return_type = DataTypeKind::kInt;
  func.args = {DpiArg{"x", DataTypeKind::kInt, Direction::kInput}};
  func.arg_impl = [](std::vector<DpiArgValue>& a) {
    bool is_int = a[0].type == DataTypeKind::kInt;
    return DpiArgValue::FromInt(is_int ? a[0].AsInt() : -1);
  };
  rt.RegisterImport(std::move(func));

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromLongint(42)};
  DpiArgValue result = rt.CallImportWithArgs("take_int", actuals);

  EXPECT_EQ(result.AsInt(), 42);
}

TEST(DpiArgumentPassing, RealInputCoercedToIntegerFormalRoundsLikeAssignment) {
  DpiRuntime rt;
  DpiArgValue result =
      CallTakeIntReportingFormal(rt, DpiArgValue::FromReal(3.7));

  EXPECT_EQ(result.AsInt(), 4);
}

TEST(DpiArgumentPassing, OutputValueCoercedToActualTypeOnCopyOut) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_produce_int";
  func.sv_name = "produce_int";
  func.return_type = DataTypeKind::kVoid;
  func.args = {DpiArg{"y", DataTypeKind::kInt, Direction::kOutput}};
  func.arg_impl = [](std::vector<DpiArgValue>& a) {
    a[0] = DpiArgValue::FromInt(7);
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(std::move(func));

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromLongint(0)};
  rt.CallImportWithArgs("produce_int", actuals);

  EXPECT_EQ(actuals[0].type, DataTypeKind::kLongint);
  EXPECT_EQ(actuals[0].AsLongint(), 7);
}

TEST(DpiArgumentPassing, InoutCoercedBothDirections) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_bump";
  func.sv_name = "bump";
  func.return_type = DataTypeKind::kVoid;
  func.args = {DpiArg{"z", DataTypeKind::kInt, Direction::kInout}};
  func.arg_impl = [](std::vector<DpiArgValue>& a) {
    int32_t seen = a[0].type == DataTypeKind::kInt ? a[0].AsInt() : -1;
    a[0] = DpiArgValue::FromInt(seen + 1);
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(std::move(func));

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromLongint(10)};
  rt.CallImportWithArgs("bump", actuals);

  EXPECT_EQ(actuals[0].type, DataTypeKind::kLongint);
  EXPECT_EQ(actuals[0].AsLongint(), 11);
}

TEST(DpiArgumentPassing, InputCopyInLeavesActualUnaffected) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_clobber";
  func.sv_name = "clobber";
  func.return_type = DataTypeKind::kInt;
  func.args = {DpiArg{"x", DataTypeKind::kInt, Direction::kInput}};
  func.arg_impl = [](std::vector<DpiArgValue>& a) {
    int32_t seen = a[0].AsInt();
    a[0] = DpiArgValue::FromInt(-999);
    return DpiArgValue::FromInt(seen);
  };
  rt.RegisterImport(std::move(func));

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromInt(5)};
  DpiArgValue result = rt.CallImportWithArgs("clobber", actuals);

  EXPECT_EQ(result.AsInt(), 5);
  EXPECT_EQ(actuals[0].AsInt(), 5);
}

TEST(DpiArgumentPassing, MatchingTypeArgumentPassesWithoutCoercion) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_echo";
  func.sv_name = "echo";
  func.return_type = DataTypeKind::kLongint;
  func.args = {DpiArg{"x", DataTypeKind::kLongint, Direction::kInput}};
  func.arg_impl = [](std::vector<DpiArgValue>& a) {
    bool is_longint = a[0].type == DataTypeKind::kLongint;
    return DpiArgValue::FromLongint(is_longint ? a[0].AsLongint() : -1);
  };
  rt.RegisterImport(std::move(func));

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromLongint(123456789012)};
  DpiArgValue result = rt.CallImportWithArgs("echo", actuals);

  EXPECT_EQ(result.AsLongint(), 123456789012);
}

TEST(DpiArgumentPassing, NarrowingInputCoercionTruncatesLikeAssignment) {
  DpiRuntime rt;
  DpiArgValue result =
      CallTakeIntReportingFormal(rt, DpiArgValue::FromLongint(0x100000007LL));

  EXPECT_EQ(result.AsInt(), 7);
}

TEST(DpiArgumentPassing, OutputRealRoundedToIntegerActualOnCopyOut) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_produce_real";
  func.sv_name = "produce_real";
  func.return_type = DataTypeKind::kVoid;
  func.args = {DpiArg{"y", DataTypeKind::kReal, Direction::kOutput}};
  func.arg_impl = [](std::vector<DpiArgValue>& a) {
    a[0] = DpiArgValue::FromReal(2.9);
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(std::move(func));

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromInt(0)};
  rt.CallImportWithArgs("produce_real", actuals);

  EXPECT_EQ(actuals[0].type, DataTypeKind::kInt);
  EXPECT_EQ(actuals[0].AsInt(), 3);
}

struct FourStateActual {
  SimFixture f;
  SvLogicVecVal seen = {};

  FourStateActual(Direction direction, SvLogicVecVal actual,
                  SvLogicVecVal wrote) {
    DpiRtFunction func;
    func.c_name = "c_touch_4state";
    func.sv_name = "touch4";
    func.return_type = DataTypeKind::kInt;
    func.args = {DpiArg{"a", DataTypeKind::kInteger, direction}};
    SvLogicVecVal* seen_slot = &seen;
    func.arg_impl = [seen_slot,
                     wrote](std::vector<DpiArgValue>& args) -> DpiArgValue {
      *seen_slot = args[0].AsLogicVec();
      args[0] = DpiArgValue::FromLogicVec(wrote);
      return DpiArgValue::FromInt(0);
    };
    DeclareImport(f.ctx, std::move(func));
    auto* var = f.ctx.CreateVariable("a", 4);
    var->value = MakeLogic4Vec(f.arena, 4);
    var->value.words[0] = Logic4Word{actual.aval, actual.bval};
    EvalFunctionCall(ParseExprFrom("touch4(a)", f), f.ctx, f.arena);
  }

  Logic4Word Actual() { return f.ctx.FindVariable("a")->value.words[0]; }
};

struct PackedFormal {
  DataTypeKind kind = DataTypeKind::kBit;
  uint32_t width = 128;
  Direction direction = Direction::kInput;
};

struct WideActual {
  SimFixture f;
  std::vector<SvLogicVecVal> seen;

  WideActual(PackedFormal decl, Logic4Word lo, Logic4Word hi,
             const std::vector<SvLogicVecVal>& wrote) {
    DpiRtFunction func;
    func.c_name = "c_touch_wide";
    func.sv_name = "touch_wide";
    func.return_type = DataTypeKind::kInt;
    DpiArg formal;
    formal.name = "k";
    formal.type = decl.kind;
    formal.direction = decl.direction;
    formal.width = decl.width;
    func.args = {formal};
    auto* seen_slot = &seen;
    const auto* wrote_slot = &wrote;
    func.arg_impl = [seen_slot, wrote_slot,
                     decl](std::vector<DpiArgValue>& args) -> DpiArgValue {
      *seen_slot = args[0].AsLogicVecWords();
      if (!wrote_slot->empty()) {
        args[0] =
            DpiArgValue::FromLogicVecWords(*wrote_slot, decl.width, decl.kind);
      }
      return DpiArgValue::FromInt(0);
    };
    DeclareImport(f.ctx, std::move(func));
    auto* var = f.ctx.CreateVariable("k", decl.width);
    var->value = MakeLogic4Vec(f.arena, decl.width);
    var->value.words[0] = lo;
    if (var->value.nwords > 1) var->value.words[1] = hi;
    EvalFunctionCall(ParseExprFrom("touch_wide(k)", f), f.ctx, f.arena);
  }

  const Logic4Vec& Actual() { return f.ctx.FindVariable("k")->value; }
};

TEST(DpiArgumentPassingInADesign, AFormalWiderThanOneWordArrivesWhole) {
  WideActual run(PackedFormal{}, Logic4Word{0x1234567855667788ULL, 0},
                 Logic4Word{0x99AABBCCDDEEFF00ULL, 0}, {});

  ASSERT_EQ(run.seen.size(), 4u);
  EXPECT_EQ(run.seen[0].aval, 0x55667788U);
  EXPECT_EQ(run.seen[1].aval, 0x12345678U);
  EXPECT_EQ(run.seen[2].aval, 0xDDEEFF00U);
  EXPECT_EQ(run.seen[3].aval, 0x99AABBCCU);
}

TEST(DpiArgumentPassingInADesign, AnUnknownBitAboveTheFirstWordSurvives) {
  WideActual run(PackedFormal{DataTypeKind::kLogic, 128, Direction::kInput},
                 Logic4Word{1, 0},
                 Logic4Word{0x0000000100000000ULL, 0x0000000100000000ULL}, {});

  ASSERT_EQ(run.seen.size(), 4u);
  EXPECT_EQ(run.seen[0].aval, 1U);
  EXPECT_EQ(run.seen[0].bval, 0U);
  EXPECT_EQ(run.seen[3].aval, 1U);
  EXPECT_EQ(run.seen[3].bval, 1U);
}

TEST(DpiArgumentPassingInADesign,
     UnknownBitsOfAWideTwoStateFormalArriveAsZero) {
  WideActual run(PackedFormal{}, Logic4Word{0b1011, 0b0010},
                 Logic4Word{0x0000000300000000ULL, 0x0000000100000000ULL}, {});

  ASSERT_EQ(run.seen.size(), 4u);
  EXPECT_EQ(run.seen[0].aval, 0b1001U);
  EXPECT_EQ(run.seen[0].bval, 0U);
  EXPECT_EQ(run.seen[3].aval, 2U);
  EXPECT_EQ(run.seen[3].bval, 0U);
}

TEST(DpiArgumentPassingInADesign, AWideOutputFormalIsWrittenBackWhole) {
  WideActual run(
      PackedFormal{DataTypeKind::kBit, 128, Direction::kOutput}, Logic4Word{},
      Logic4Word{},
      {SvLogicVecVal{0x0A0B0C0DU, 0}, SvLogicVecVal{0x1A1B1C1DU, 0},
       SvLogicVecVal{0x2A2B2C2DU, 0}, SvLogicVecVal{0x3A3B3C3DU, 0}});

  const Logic4Vec& got = run.Actual();
  ASSERT_EQ(got.width, 128U);
  ASSERT_GE(got.nwords, 2U);
  EXPECT_EQ(got.words[0].aval, 0x1A1B1C1D0A0B0C0DULL);
  EXPECT_EQ(got.words[1].aval, 0x3A3B3C3D2A2B2C2DULL);
}

TEST(DpiArgumentPassingInADesign,
     APackedFormalNarrowerThanOneWordArrivesWhole) {
  WideActual run(PackedFormal{DataTypeKind::kBit, 8, Direction::kInput},
                 Logic4Word{0xA5, 0}, Logic4Word{}, {});

  ASSERT_EQ(run.seen.size(), 1u);
  EXPECT_EQ(run.seen[0].aval, 0xA5U);
}

TEST(DpiArgumentPassingInADesign, AnUnknownBitOfAPackedLogicFormalSurvives) {
  WideActual run(PackedFormal{DataTypeKind::kLogic, 8, Direction::kInput},
                 Logic4Word{0x13, 0x10}, Logic4Word{}, {});

  ASSERT_EQ(run.seen.size(), 1u);
  EXPECT_EQ(run.seen[0].aval, 0x13U);
  EXPECT_EQ(run.seen[0].bval, 0x10U);
}

TEST(DpiArgumentPassingInADesign,
     APackedOutputFormalNarrowerThanOneWordIsWrittenBackWhole) {
  WideActual run(PackedFormal{DataTypeKind::kBit, 8, Direction::kOutput},
                 Logic4Word{}, Logic4Word{}, {SvLogicVecVal{0x3C, 0}});

  const Logic4Vec& got = run.Actual();
  ASSERT_EQ(got.width, 8U);
  ASSERT_GE(got.nwords, 1U);
  EXPECT_EQ(got.words[0].aval, 0x3CU);
}

TEST(DpiArgumentPassingInADesign, AnInputActualsUnknownBitReachesTheImport) {
  FourStateActual run(Direction::kInput, SvLogicVecVal{0b1011, 0b0010},
                      SvLogicVecVal{});

  EXPECT_EQ(run.seen.aval, 0b1011U);
  EXPECT_EQ(run.seen.bval, 0b0010U);
}

TEST(DpiArgumentPassingInADesign, AnInputActualsHighImpedanceBitIsNotAnX) {
  FourStateActual run(Direction::kInput, SvLogicVecVal{0b1001, 0b0010},
                      SvLogicVecVal{});

  EXPECT_EQ(run.seen.bval, 0b0010U);
  EXPECT_EQ(run.seen.aval, 0b1001U);
}

TEST(DpiArgumentPassingInADesign, AnOutputFormalsUnknownBitReachesTheActual) {
  FourStateActual run(Direction::kOutput, SvLogicVecVal{},
                      SvLogicVecVal{0b0110, 0b0100});

  EXPECT_EQ(run.Actual().aval, 0b0110U);
  EXPECT_EQ(run.Actual().bval, 0b0100U);
}

struct TwoStateFormal {
  SimFixture f;
  DpiArgValue seen;

  TwoStateFormal(DataTypeKind formal, SvLogicVecVal actual) {
    DpiRtFunction func;
    func.c_name = "c_take_two_state";
    func.sv_name = "take2";
    func.return_type = DataTypeKind::kInt;
    func.args = {DpiArg{"a", formal, Direction::kInput}};
    auto* seen_slot = &seen;
    func.arg_impl = [seen_slot](std::vector<DpiArgValue>& args) -> DpiArgValue {
      *seen_slot = args[0];
      return DpiArgValue::FromInt(0);
    };
    DeclareImport(f.ctx, std::move(func));
    auto* var = f.ctx.CreateVariable("a", 4);
    var->value = MakeLogic4Vec(f.arena, 4);
    var->value.words[0] = Logic4Word{actual.aval, actual.bval};
    EvalFunctionCall(ParseExprFrom("take2(a)", f), f.ctx, f.arena);
  }
};

TEST(DpiArgumentPassingInADesign, AnUnknownBitOfATwoStateFormalArrivesAsZero) {
  TwoStateFormal run(DataTypeKind::kInt, SvLogicVecVal{0b1011, 0b0010});

  EXPECT_EQ(run.seen.AsInt(), 9);
}

TEST(DpiArgumentPassingInADesign, AnUnknownBitOfARealFormalArrivesAsZero) {
  TwoStateFormal run(DataTypeKind::kReal, SvLogicVecVal{0b1101, 0b0100});

  EXPECT_DOUBLE_EQ(run.seen.AsReal(), 9.0);
}

TEST(DpiArgumentPassingInADesign, AnUnknownBitOfABitFormalArrivesAsZero) {
  TwoStateFormal run(DataTypeKind::kBit, SvLogicVecVal{1, 1});

  EXPECT_EQ(run.seen.AsBit(), 0);
}

TEST(DpiArgumentPassingInADesign,
     TheKnownBitsOfAFourStateActualArriveUntouched) {
  TwoStateFormal run(DataTypeKind::kInt, SvLogicVecVal{0b1101, 0});

  EXPECT_EQ(run.seen.AsInt(), 13);
}

DpiArgValue Received(const std::string& type, const std::string& decls,
                     const std::string& actual,
                     const std::string& default_value = "") {
  DpiArgValue seen;
  AfterTheCall({.formals = "input " + type + " v" + default_value,
                .decls = decls,
                .actuals = actual,
                .check = "1",
                .watched = "events"},
               [&seen](std::vector<DpiArgValue>& args) {
                 seen = args[0];
                 return DpiArgValue::FromInt(0);
               });
  return seen;
}

TEST(DpiCoercionBeforeTheCall, ASignedActualIsSignExtended) {
  EXPECT_EQ(Received("int", "byte a = -3;", "a").AsInt(), -3);
  EXPECT_EQ(Received("int", "shortint a = -300;", "a").AsInt(), -300);
  EXPECT_EQ(Received("longint", "int a = -7;", "a").AsLongint(), -7);
  const DpiArgValue kPacked =
      Received("bit [39:0]", "bit signed [7:0] a = 8'hf0;", "a");
  ASSERT_EQ(kPacked.AsLogicVecWords().size(), 2U);
  EXPECT_EQ(kPacked.AsLogicVecWords()[0].aval, 0xFFFFFFF0U);
  EXPECT_EQ(kPacked.AsLogicVecWords()[1].aval, 0xFFU);
}

TEST(DpiCoercionBeforeTheCall, AnUnsignedActualIsZeroExtended) {
  EXPECT_EQ(Received("int", "byte unsigned a = 253;", "a").AsInt(), 253);
  EXPECT_EQ(
      Received("longint", "int unsigned a = 32'hffff_fff9;", "a").AsLongint(),
      0xFFFFFFF9LL);
}

TEST(DpiCoercionBeforeTheCall, AWiderActualIsTruncated) {
  EXPECT_EQ(Received("byte", "int a = 300;", "a").AsInt(), 44);
  EXPECT_EQ(Received("shortint", "int a = 70000;", "a").AsInt(), 4464);
}

TEST(DpiCoercionBeforeTheCall, ARealActualIsRoundedAwayFromZero) {
  EXPECT_EQ(Received("int", "real a = 2.5;", "a").AsInt(), 3);
  EXPECT_EQ(Received("int", "real a = -2.5;", "a").AsInt(), -3);
  EXPECT_EQ(Received("int", "shortreal a = 35.25;", "a").AsInt(), 35);
  EXPECT_EQ(Received("integer", "realtime a = 35.7;", "a").AsLogicVec().aval,
            36U);
}

TEST(DpiCoercionBeforeTheCall, AnIntegralActualReachesARealFormalByItsValue) {
  EXPECT_EQ(Received("real", "int a = -3;", "a").AsReal(), -3.0);
  EXPECT_EQ(Received("shortreal", "byte unsigned a = 253;", "a").AsReal(),
            253.0);
  EXPECT_EQ(Received("realtime", "logic [3:0] a = 4'b1x0z;", "a").AsReal(),
            8.0);
  EXPECT_EQ(Received("real", "shortreal a = 0.75;", "a").AsReal(), 0.75);
}

TEST(DpiCoercionBeforeTheCall, UnknownBitsReachATwoStateFormalAsZeros) {
  const DpiArgValue kTwoState =
      Received("bit [7:0]", "logic [7:0] a = 8'b1x0z_0101;", "a");
  ASSERT_EQ(kTwoState.AsLogicVecWords().size(), 1U);
  EXPECT_EQ(kTwoState.AsLogicVecWords()[0].aval, 0x85U);
  EXPECT_EQ(kTwoState.AsLogicVecWords()[0].bval, 0U);
}

TEST(DpiCoercionBeforeTheCall, UnknownBitsReachAFourStateFormalAsTheyAre) {
  const DpiArgValue kFourState =
      Received("logic [15:0]", "logic [7:0] a = 8'b1x0z_0101;", "a");
  ASSERT_EQ(kFourState.AsLogicVecWords().size(), 1U);
  EXPECT_EQ(kFourState.AsLogicVecWords()[0].aval, 0xC5U);
  EXPECT_EQ(kFourState.AsLogicVecWords()[0].bval, 0x50U);
}

int CodeReceived(const std::string& type, const std::string& value) {
  return static_cast<int>(
      Received(type, type + " a = " + value + ";", "a").AsLogic());
}

TEST(DpiCoercionBeforeTheCall, EachValueOfAFourStateScalarHasItsOwnCode) {
  for (const char* type : {"logic", "reg"}) {
    EXPECT_EQ(CodeReceived(type, "1'b0"), sv_0) << type;
    EXPECT_EQ(CodeReceived(type, "1'b1"), sv_1) << type;
    EXPECT_EQ(CodeReceived(type, "1'bz"), sv_z) << type;
    EXPECT_EQ(CodeReceived(type, "1'bx"), sv_x) << type;
  }
}

TEST(DpiCoercionBeforeTheCall, AStringArrivesByItsTextOrEmptyWithoutAValue) {
  EXPECT_EQ(Received("string", "string a = \"ab\";", "a").AsString(), "ab");
  const DpiArgValue kUnset = Received("string", "string a;", "a");
  EXPECT_EQ(kUnset.type, DataTypeKind::kString);
  EXPECT_EQ(kUnset.AsString(), "");
}

TEST(DpiCoercionBeforeTheCall, TheFormalGivesAnExpressionItsWidth) {
  EXPECT_EQ(Received("int", "bit [7:0] a = 200, b = 100;", "a + b").AsInt(),
            300);
  const DpiArgValue kFilled = Received("bit [39:0]", "", "'1");
  ASSERT_EQ(kFilled.AsLogicVecWords().size(), 2U);
  EXPECT_EQ(kFilled.AsLogicVecWords()[0].aval, 0xFFFFFFFFU);
  EXPECT_EQ(kFilled.AsLogicVecWords()[1].aval, 0xFFU);
}

TEST(DpiCoercionBeforeTheCall, ADefaultIsConvertedLikeAWrittenActual) {
  EXPECT_EQ(Received("int", "real a = 2.5;", "", " = a").AsInt(), 3);
  EXPECT_EQ(Received("real", "int a = -3;", "", " = a").AsReal(), -3.0);
}

struct ALostValue {
  std::string formal;
  std::string decls;
  std::string actual;
  DpiArgValue wrote;
  std::string check;
};

std::vector<ALostValue> ActualsThatLoseSomethingOnTheWayIn() {
  const DpiArgValue kTwoZeros =
      DpiArgValue::FromLogicVecWords({{0U, 0U}}, 2, DataTypeKind::kBit);
  return {
      {"int", "logic [31:0] a = 'x;", "a", DpiArgValue::FromInt(0),
       "a === 32'd0"},
      {"int", "integer a = 'z;", "a", DpiArgValue::FromInt(0), "a === 32'd0"},
      {"int", "longint a = 64'h1_0000_0005;", "a", DpiArgValue::FromInt(5),
       "a == 5"},
      {"int", "real a = 3.5;", "a", DpiArgValue::FromInt(4), "a == 4.0"},
      {"real", "longint a = 64'h20_0000_0000_0001;", "a",
       DpiArgValue::FromReal(0x1p53), "a == 64'h20_0000_0000_0000"},
      {"bit", "logic [3:0] a = 'x;", "a[1]", DpiArgValue::FromBit(0),
       "a === 4'bxx0x"},
      {"bit [1:0]", "logic [3:0] a = 'x;", "a[2:1]", kTwoZeros,
       "a === 4'bx00x"},
      {"bit [1:0]", "logic a = 'x, b = 'z;", "{a, b}", kTwoZeros,
       "a === 1'b0 && b === 1'b0"},
  };
}

TEST(DpiCopyOutAfterTheCall, AnOutputReachesAnActualThatConvertedToItsValue) {
  for (const ALostValue& lost : ActualsThatLoseSomethingOnTheWayIn()) {
    EXPECT_TRUE(AfterTheCall({.formals = "output " + lost.formal + " o",
                              .decls = lost.decls,
                              .actuals = lost.actual,
                              .check = lost.check,
                              .watched = "events"},
                             ForeignWriting({lost.wrote}))
                    .holds)
        << lost.formal << " " << lost.decls;
  }
}

TEST(DpiCopyOutAfterTheCall, AnInoutLeftAloneGivesBackWhatItConvertedTo) {
  for (const ALostValue& lost : ActualsThatLoseSomethingOnTheWayIn()) {
    EXPECT_TRUE(AfterTheCall({.formals = "inout " + lost.formal + " io",
                              .decls = lost.decls,
                              .actuals = lost.actual,
                              .check = lost.check,
                              .watched = "events"},
                             ForeignLeavingAll)
                    .holds)
        << lost.formal << " " << lost.decls;
  }
}

TEST(DpiCopyOutAfterTheCall, ALongerStringThatEndsInTheOldOneIsStored) {
  EXPECT_TRUE(AfterTheCall({.formals = "output string o",
                            .decls = "string a = \"abc\";",
                            .actuals = "a",
                            .check = "a == \"zabc\"",
                            .watched = "events"},
                           ForeignWriting({DpiArgValue::FromString("zabc")}))
                  .holds);
}

DpiArgValue Negate(std::vector<DpiArgValue>& args) {
  args[0] = DpiArgValue::FromReal(-args[0].AsReal());
  return DpiArgValue::FromInt(0);
}

TEST(DpiCopyOutAfterTheCall, AZeroOfTheOtherSignIsStored) {
  for (const std::string kType : {"real", "realtime"}) {
    EXPECT_TRUE(AfterTheCall({.formals = "inout " + kType + " io",
                              .decls = kType + " a = 0.0;",
                              .actuals = "a",
                              .check = "$realtobits(a) == 64'h1 << 63",
                              .watched = "events"},
                             Negate)
                    .holds)
        << kType;
    EXPECT_TRUE(AfterTheCall({.formals = "inout " + kType + " io",
                              .decls = kType + " a = $bitstoreal(64'h1 << 63);",
                              .actuals = "a",
                              .check = "$realtobits(a) == 64'h0",
                              .watched = "events"},
                             Negate)
                    .holds)
        << kType;
  }
  EXPECT_TRUE(AfterTheCall({.formals = "inout shortreal io",
                            .decls = "shortreal a = 0.0;",
                            .actuals = "a",
                            .check = "$shortrealtobits(a) == 32'h8000_0000",
                            .watched = "events"},
                           Negate)
                  .holds);
}

constexpr DataTypeKind kRealKinds[] = {
    DataTypeKind::kReal, DataTypeKind::kShortreal, DataTypeKind::kRealtime};

constexpr DataTypeKind kFourStateScalars[] = {DataTypeKind::kLogic,
                                              DataTypeKind::kReg};

DpiArgValue ScalarOf(DataTypeKind kind, SvLogic code) {
  return DpiValueOfKind(DpiArgValue::FromLogic(code), kind);
}

TEST(DpiValueCoercion, UnknownBitsBecomeZerosInATwoStateTypeOrAReal) {
  for (const DataTypeKind kFrom : kFourStateScalars) {
    for (const SvLogic kCode : {SvLogic{2}, SvLogic{3}}) {
      const DpiArgValue kValue = ScalarOf(kFrom, kCode);
      EXPECT_EQ(CoerceArgValue(kValue, DataTypeKind::kInt).AsInt(), 0);
      EXPECT_EQ(CoerceArgValue(kValue, DataTypeKind::kLongint).AsLongint(), 0);
      EXPECT_EQ(CoerceArgValue(kValue, DataTypeKind::kBit).AsBit(), 0U);
      EXPECT_EQ(CoerceArgValue(kValue, DataTypeKind::kReal).AsReal(), 0.0);
    }
  }
  const DpiArgValue kWord = DpiArgValue::FromLogicVec({0xF0F5U, 0x00F1U});
  EXPECT_EQ(CoerceArgValue(kWord, DataTypeKind::kInt).AsInt(), 0xF004);
  EXPECT_EQ(CoerceArgValue(kWord, DataTypeKind::kLongint).AsLongint(), 0xF004);
  EXPECT_EQ(CoerceArgValue(kWord, DataTypeKind::kShortint).AsInt(), -0xFFC);
  EXPECT_EQ(CoerceArgValue(kWord, DataTypeKind::kByte).AsInt(), 4);
  EXPECT_EQ(CoerceArgValue(kWord, DataTypeKind::kBit).AsBit(), 0U);
  EXPECT_EQ(CoerceArgValue(kWord, DataTypeKind::kReal).AsReal(), 61444.0);
}

TEST(DpiValueCoercion, AKnownFourStateValueKeepsItsNumber) {
  for (const DataTypeKind kFrom : kFourStateScalars) {
    const DpiArgValue kOne = ScalarOf(kFrom, 1);
    EXPECT_EQ(CoerceArgValue(kOne, DataTypeKind::kInt).AsInt(), 1);
    EXPECT_EQ(CoerceArgValue(kOne, DataTypeKind::kReal).AsReal(), 1.0);
  }
  const DpiArgValue kWord = DpiArgValue::FromLogicVec({0xFFFFFFFEU, 0U});
  EXPECT_EQ(CoerceArgValue(kWord, DataTypeKind::kInt).AsInt(), -2);
  EXPECT_EQ(CoerceArgValue(kWord, DataTypeKind::kLongint).AsLongint(), -2);
  EXPECT_EQ(CoerceArgValue(kWord, DataTypeKind::kReal).AsReal(), -2.0);
}

TEST(DpiValueCoercion, UnknownBitsSurviveBetweenFourStateTypes) {
  for (const DataTypeKind kTo : kFourStateScalars) {
    const DpiArgValue kFromWord =
        CoerceArgValue(DpiArgValue::FromLogicVec({2U, 1U}), kTo);
    EXPECT_EQ(kFromWord.type, kTo);
    EXPECT_EQ(kFromWord.AsLogic(), 2U);
  }
  EXPECT_EQ(
      CoerceArgValue(ScalarOf(DataTypeKind::kReg, 3), DataTypeKind::kLogic)
          .AsLogic(),
      3U);
  const SvLogicVecVal kWord =
      CoerceArgValue(ScalarOf(DataTypeKind::kLogic, 2), DataTypeKind::kInteger)
          .AsLogicVec();
  EXPECT_EQ(kWord.aval, 0U);
  EXPECT_EQ(kWord.bval, 1U);
  const DpiArgValue kTime =
      CoerceArgValue(DpiArgValue::FromLogicVec({5U, 4U}), DataTypeKind::kTime);
  ASSERT_EQ(kTime.AsLogicVecWords().size(), 2U);
  EXPECT_EQ(kTime.VecWidth(), 64U);
  EXPECT_EQ(kTime.AsLogicVecWords()[0].aval, 5U);
  EXPECT_EQ(kTime.AsLogicVecWords()[0].bval, 4U);
  EXPECT_EQ(kTime.AsLogicVecWords()[1].aval, 0U);
  EXPECT_EQ(kTime.AsLogicVecWords()[1].bval, 0U);
}

TEST(DpiValueCoercion, ALongintKeepsItsUpperHalfInATime) {
  const DpiArgValue kTime = CoerceArgValue(
      DpiArgValue::FromLongint(0x7'0000'0009LL), DataTypeKind::kTime);
  ASSERT_EQ(kTime.AsLogicVecWords().size(), 2U);
  EXPECT_EQ(kTime.AsLogicVecWords()[0].aval, 9U);
  EXPECT_EQ(kTime.AsLogicVecWords()[1].aval, 7U);
}

TEST(DpiValueCoercion, ARealIsRoundedAwayFromZeroInAnIntegralType) {
  for (const DataTypeKind kFrom : kRealKinds) {
    auto rounded = [kFrom](double value, DataTypeKind target) {
      return CoerceArgValue(DpiValueOfKind(DpiArgValue::FromReal(value), kFrom),
                            target);
    };
    EXPECT_EQ(rounded(35.5, DataTypeKind::kInt).AsInt(), 36);
    EXPECT_EQ(rounded(35.2, DataTypeKind::kLongint).AsLongint(), 35);
    EXPECT_EQ(rounded(-1.5, DataTypeKind::kShortint).AsInt(), -2);
    EXPECT_EQ(rounded(2.5, DataTypeKind::kByte).AsInt(), 3);
    EXPECT_EQ(rounded(6.5, DataTypeKind::kInteger).AsLogicVec().aval, 7U);
  }
}

TEST(DpiValueCoercion, ARealKeepsItsValueInAnotherRealType) {
  for (const DataTypeKind kTo : kRealKinds) {
    const DpiArgValue kReal = CoerceArgValue(
        DpiValueOfKind(DpiArgValue::FromReal(-2.25), DataTypeKind::kShortreal),
        kTo);
    EXPECT_EQ(kReal.type, kTo);
    EXPECT_EQ(kReal.AsReal(), -2.25);
  }
}

TEST(DpiValueCoercion, AnIntegralValueBecomesARealOfTheSameNumber) {
  const DpiArgValue kValues[] = {
      DpiArgValue::FromInt(-7), DpiArgValue::FromLongint(-7),
      DpiValueOfKind(DpiArgValue::FromInt(-7), DataTypeKind::kByte),
      DpiValueOfKind(DpiArgValue::FromInt(-7), DataTypeKind::kShortint)};
  for (const DataTypeKind kTo : kRealKinds) {
    for (const DpiArgValue& value : kValues) {
      const DpiArgValue kReal = CoerceArgValue(value, kTo);
      EXPECT_EQ(kReal.type, kTo);
      EXPECT_EQ(kReal.AsReal(), -7.0);
    }
    EXPECT_EQ(CoerceArgValue(DpiArgValue::FromBit(1), kTo).AsReal(), 1.0);
    EXPECT_EQ(CoerceArgValue(DpiValueOfKind(DpiArgValue::FromLongint(12),
                                            DataTypeKind::kTime),
                             kTo)
                  .AsReal(),
              12.0);
  }
}

TEST(DpiValueCoercion, ANarrowerTypeTakesTheLowBits) {
  const DpiArgValue kValue = DpiArgValue::FromInt(0x5'81FE);
  EXPECT_EQ(CoerceArgValue(kValue, DataTypeKind::kByte).AsInt(), -2);
  EXPECT_EQ(CoerceArgValue(kValue, DataTypeKind::kShortint).AsInt(), -0x7E02);
  EXPECT_EQ(CoerceArgValue(kValue, DataTypeKind::kBit).AsBit(), 0U);
  EXPECT_EQ(CoerceArgValue(kValue, DataTypeKind::kLogic).AsLogic(), 0U);
  EXPECT_EQ(CoerceArgValue(DpiArgValue::FromLongint(0x1'0000'0007LL),
                           DataTypeKind::kInt)
                .AsInt(),
            7);
}

}  // namespace
