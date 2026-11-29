#include <gtest/gtest.h>

#include "helpers_delay_mode_directives.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

namespace {

TEST(Preprocessor, DelayModePath_ReadFromAnIncludedHeader) {
  ExpectReadFromAnIncludedHeader(kPathDirective);
}

}  // namespace
