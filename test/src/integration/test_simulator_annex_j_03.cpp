#include <gtest/gtest.h>

#include <filesystem>

#include "fixture_scratch_dir.h"
#include "simulator/foreign_code.h"

using namespace delta;

namespace {

TEST(ForeignCodeLocation, AWorkingDirectoryThatIsGoneIsNotGuessedAt) {
  const ScratchWorkingDir kTmp;
  const ForeignCodeLocator kLocator;
  EXPECT_EQ(kLocator.Root(), kTmp.dir.string());
  std::filesystem::remove(kTmp.dir);
  EXPECT_THROW(kLocator.Root(), std::filesystem::filesystem_error);
}

}  // namespace
