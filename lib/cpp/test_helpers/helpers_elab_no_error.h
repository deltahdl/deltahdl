#pragma once

#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"

using namespace delta;

inline void ExpectNoError(const std::string& src) {
  SCOPED_TRACE(src);
  ElabFixture f;
  ElaborateSrc(src, f);
  EXPECT_FALSE(f.has_errors);
}
