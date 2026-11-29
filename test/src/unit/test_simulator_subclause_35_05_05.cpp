#include <gtest/gtest.h>

#include <utility>
#include <vector>

#include "common/types.h"
#include "fixture_simulator.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

struct ImportResultOfType {
  DpiRuntime dpi;
  SimFixture f;
  Logic4Vec result;

  ImportResultOfType(DataTypeKind kind, const DpiArgValue& value) {
    DpiRtFunction func;
    func.c_name = "c_result";
    func.sv_name = "sv_result";
    func.return_type = kind;
    func.impl = [value](const std::vector<DpiArgValue>&) -> DpiArgValue {
      return value;
    };
    dpi.RegisterImport(std::move(func));
    f.ctx.SetDpiRuntime(&dpi);
    result = EvalFunctionCall(ParseExprFrom("sv_result()", f), f.ctx, f.arena);
  }
};

TEST(DpiFunctionResultInADesign, AScalarLogicResultCarriesAnUnknownBit) {
  ImportResultOfType run(DataTypeKind::kLogic, DpiArgValue::FromLogic(sv_x));

  EXPECT_EQ(run.result.words[0].bval, 1U);
  EXPECT_EQ(run.result.words[0].aval, 1U);
}

TEST(DpiFunctionResultInADesign, ALongintResultCarriesItsUpperWord) {
  ImportResultOfType run(DataTypeKind::kLongint,
                         DpiArgValue::FromLongint(0x123456789ABCDEF0LL));

  EXPECT_EQ(run.result.width, 64U);
  EXPECT_EQ(run.result.words[0].aval, 0x123456789ABCDEF0ULL);
}

TEST(DpiFunctionResultInADesign, AnIntResultIsThirtyTwoBitsWide) {
  ImportResultOfType run(DataTypeKind::kInt,
                         DpiArgValue::FromLongint(0x100000007LL));

  EXPECT_EQ(run.result.width, 32U);
  EXPECT_EQ(run.result.words[0].aval, 7U);
}

TEST(DpiFunctionResultInADesign, ANarrowResultStillOccupiesOneWord) {
  ImportResultOfType run(DataTypeKind::kByte, DpiArgValue::FromInt(0x5A));

  EXPECT_EQ(run.result.width, 8U);
  EXPECT_EQ(run.result.nwords, 1U);
  EXPECT_EQ(run.result.words[0].aval, 0x5AU);
}

}  // namespace
