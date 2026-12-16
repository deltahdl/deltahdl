#include <gtest/gtest.h>

#include "preprocessor/protect_keywords.h"

using namespace delta;

namespace {

TEST(EncryptionFlowGeneral, TheRelevantPragmasAreTheProtectPragmasKeywords) {
  EXPECT_TRUE(IsProtectPragmaKeyword("begin"));
  EXPECT_TRUE(IsProtectPragmaKeyword("end"));
  EXPECT_TRUE(IsProtectPragmaKeyword("data_keyname"));
  EXPECT_FALSE(IsProtectPragmaKeyword("scenario"));
}

}  // namespace
