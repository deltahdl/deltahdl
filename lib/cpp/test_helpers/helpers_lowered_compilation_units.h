#pragma once

#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_simulator.h"
#include "helpers_separate_units.h"
#include "simulator/lowerer.h"
#include "simulator/variable.h"
#include "simulator/vpi_user.h"

using namespace delta;

inline RtlirDesign* LowerUnits(const std::vector<std::string>& srcs,
                               SimFixture& f) {
  Elaborator elab(f.arena, f.diag,
                  ParseUnitsApart(srcs, f.mgr, f.arena, f.diag));
  auto* design = elab.Elaborate("");
  EXPECT_NE(design, nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
  if (design == nullptr) return nullptr;
  Lowerer lowerer(f.ctx, f.arena, f.diag);
  lowerer.Lower(design);
  return design;
}

inline uint64_t ValueOf(SimFixture& f, std::string_view name) {
  auto* var = f.ctx.FindVariable(name);
  EXPECT_NE(var, nullptr) << name;
  return var == nullptr ? 0 : var->value.ToUint64();
}
