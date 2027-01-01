#pragma once

#include <gtest/gtest.h>

#include <initializer_list>

#include "fixture_simulator.h"

struct DesignPrinting {
  const char* design;
  const char* printed;
};

inline void ExpectEachPrints(std::initializer_list<DesignPrinting> designs) {
  for (const DesignPrinting& each : designs) {
    SCOPED_TRACE(each.design);
    SimFixture f;
    EXPECT_EQ(RunCapture(each.design, f), each.printed);
    EXPECT_FALSE(f.diag.HasErrors());
  }
}
