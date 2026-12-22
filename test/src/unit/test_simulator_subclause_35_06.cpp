#include <gtest/gtest.h>

#include <string>
#include <utility>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_declared_import.h"
#include "helpers_dpi_design_call.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"
#include "simulator/evaluation.h"

using namespace delta;

namespace {

static void DeclareProbe(SimFixture& f) {
  DpiRtFunction fn;
  fn.c_name = "c_probe";
  fn.sv_name = "sv_probe";
  fn.return_type = DataTypeKind::kInt;

  DpiArg a;
  a.name = "a";
  DpiArg b;
  b.name = "b";
  b.default_value = ParseExprFrom("99", f);
  fn.args = {a, b};

  fn.impl = [](const std::vector<DpiArgValue>& v) -> DpiArgValue {
    return DpiArgValue::FromInt(v[0].AsInt() * 1000 + v[1].AsInt());
  };
  DeclareImport(f.ctx, std::move(fn));
}

TEST(DpiCallArgumentBinding, PositionalCallBindsInOrder) {
  SimFixture f;
  DeclareProbe(f);

  auto* call = ParseExprFrom("sv_probe(2, 8)", f);
  auto result = EvalFunctionCall(call, f.ctx, f.arena).ToUint64();
  EXPECT_EQ(result, 2008u);
}

TEST(DpiCallArgumentBinding, NamedArgumentsBindToMatchingFormals) {
  SimFixture f;
  DeclareProbe(f);

  auto* call = ParseExprFrom("sv_probe(.b(7), .a(3))", f);
  auto result = EvalFunctionCall(call, f.ctx, f.arena).ToUint64();
  EXPECT_EQ(result, 3007u);
}

TEST(DpiCallArgumentBinding, OmittedArgumentUsesDefault) {
  SimFixture f;
  DeclareProbe(f);

  auto* call = ParseExprFrom("sv_probe(5)", f);
  auto result = EvalFunctionCall(call, f.ctx, f.arena).ToUint64();
  EXPECT_EQ(result, 5099u);
}

TEST(DpiCallArgumentBinding, MixedPositionalAndNamedBinding) {
  SimFixture f;
  DeclareProbe(f);

  auto* call = ParseExprFrom("sv_probe(4, .b(6))", f);
  auto result = EvalFunctionCall(call, f.ctx, f.arena).ToUint64();
  EXPECT_EQ(result, 4006u);
}

TEST(DpiCallArgumentBinding, NamedBindingOmittingDefaultedFormal) {
  SimFixture f;
  DeclareProbe(f);

  auto* call = ParseExprFrom("sv_probe(.a(3))", f);
  auto result = EvalFunctionCall(call, f.ctx, f.arena).ToUint64();
  EXPECT_EQ(result, 3099u);
}

TEST(DpiDefaultArgument, AnOmittedOutputIsCopiedToItsDefault) {
  for (const std::string kActuals : {"", ".o()"}) {
    const DpiCallOutcome kOutcome =
        AfterTheCall({.formals = "output int o = a",
                      .decls = "int a = 3;",
                      .actuals = kActuals,
                      .check = "a == 9",
                      .watched = "a"},
                     ForeignWriting({DpiArgValue::FromInt(9)}));
    EXPECT_TRUE(kOutcome.holds) << kActuals;
    EXPECT_EQ(kOutcome.events, 1U) << kActuals;
  }
}

TEST(DpiDefaultArgument, AnOmittedInoutStartsFromItsDefaultAndIsCopiedBack) {
  EXPECT_TRUE(AfterTheCall({.formals = "inout int io = a",
                            .decls = "int a = 3;",
                            .actuals = "",
                            .check = "a == 4",
                            .watched = "a"},
                           [](std::vector<DpiArgValue>& args) {
                             args[0] =
                                 DpiArgValue::FromInt(args[0].AsInt() + 1);
                             return DpiArgValue::FromInt(0);
                           })
                  .holds);
}

TEST(DpiDefaultArgument, AnEmptyPlaceInTheListTakesTheDefault) {
  EXPECT_TRUE(AfterTheCall({.formals = "output int o = a, input int i",
                            .decls = "int a = 3;",
                            .actuals = ", 5",
                            .check = "a == 10",
                            .watched = "a"},
                           [](std::vector<DpiArgValue>& args) {
                             args[0] =
                                 DpiArgValue::FromInt(args[1].AsInt() * 2);
                             return DpiArgValue::FromInt(0);
                           })
                  .holds);
}

TEST(DpiDefaultArgument, AWrittenActualLeavesTheDefaultAlone) {
  EXPECT_TRUE(AfterTheCall({.formals = "output int o = a",
                            .decls = "int a = 3, b = 4;",
                            .actuals = "b",
                            .check = "a == 3 && b == 9",
                            .watched = "a"},
                           ForeignWriting({DpiArgValue::FromInt(9)}))
                  .holds);
}

}  // namespace
