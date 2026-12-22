#pragma once

#include <gtest/gtest.h>

#include <cstdint>
#include <functional>
#include <string>
#include <utility>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_in_process.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"

struct DpiCallInADesign {
  std::string formals;
  std::string decls;
  std::string actuals;
  std::string check;
  std::string watched;
};

struct DpiCallOutcome {
  uint64_t events = 0;
  bool holds = false;
};

inline DpiCallOutcome AfterTheCall(const DpiCallInADesign& call,
                                   const delta::DpiRtArgCallback& foreign) {
  SimFixture f;
  RunWithForeignFunctions(
      "module t;\n  " + call.decls + "\n  import \"DPI-C\" function void f(" +
          call.formals + ");\n  int events;\n  bit holds;\n  always @(" +
          call.watched + ") events++;\n  initial begin\n    #1 f(" +
          call.actuals + ");\n    holds = " + call.check +
          ";\n  end\nendmodule\n",
      f, {{"f", foreign}});
  EXPECT_TRUE(f.diag.Diagnostics().empty()) << call.decls << call.formals;
  return {.events = f.ctx.FindVariable("events")->value.ToUint64(),
          .holds = f.ctx.FindVariable("holds")->value.ToUint64() == 1U};
}

inline delta::DpiRtArgCallback ForeignWriting(
    std::vector<delta::DpiArgValue> values) {
  return [values = std::move(values)](std::vector<delta::DpiArgValue>& args) {
    args = values;
    return delta::DpiArgValue::FromInt(0);
  };
}

inline delta::DpiArgValue ForeignLeavingAll(std::vector<delta::DpiArgValue>&) {
  return delta::DpiArgValue::FromInt(0);
}

inline delta::DpiArgValue DpiValueOfKind(delta::DpiArgValue value,
                                         delta::DataTypeKind kind) {
  value.type = kind;
  return value;
}

inline delta::DpiArgValue DpiStructOf(std::vector<delta::DpiArgValue> members) {
  delta::DpiArgValue whole;
  whole.type = delta::DataTypeKind::kStruct;
  whole.elements = std::move(members);
  return whole;
}

inline void VisitDpiLeaves(
    delta::DpiArgValue& value,
    const std::function<void(delta::DpiArgValue&)>& visit) {
  if (value.elements.empty()) visit(value);
  for (delta::DpiArgValue& element : value.elements) {
    VisitDpiLeaves(element, visit);
  }
}
