#pragma once

#include <cstdint>
#include <cstring>
#include <string_view>

#include "common/types.h"
#include "fixture_simulator.h"
#include "simulator/variable.h"

using namespace delta;

inline Variable* MakeVar4(SimFixture& f, std::string_view name, uint32_t width,
                          uint64_t aval, uint64_t bval) {
  auto* var = f.ctx.CreateVariable(name, width);
  var->value = MakeLogic4Vec(f.arena, width);
  var->value.words[0].aval = aval;
  var->value.words[0].bval = bval;
  return var;
}

inline Variable* MakeRealVar(SimFixture& f, std::string_view name, double val) {
  auto* var = f.ctx.CreateVariable(name, 64);
  uint64_t bits = 0;
  std::memcpy(&bits, &val, sizeof(double));
  var->value = MakeLogic4VecVal(f.arena, 64, bits);
  var->value.is_real = true;
  var->is_real = true;
  f.ctx.RegisterRealVariable(name);
  return var;
}

inline double ToDouble(const Logic4Vec& v) {
  double d = 0.0;
  uint64_t bits = v.ToUint64();
  std::memcpy(&d, &bits, sizeof(double));
  return d;
}

inline double ToDouble(const Variable* var) { return ToDouble(var->value); }
