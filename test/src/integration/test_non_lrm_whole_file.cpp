#include <gtest/gtest.h>

#include <cstddef>
#include <string>

#include "common/whole_file.h"
#include "fixture_scratch_dir.h"

using namespace delta;

namespace {

TEST(WholeFileRead, EveryByteOfAFileLongerThanOneReadIsKept) {
  ScratchDir tmp;
  std::string content;
  for (std::size_t i = 0; i < 200000; ++i) {
    content += static_cast<char>(i % 251);
  }
  WholeFile file = ReadWholeFile(tmp.Write("long.bin", content).string());
  EXPECT_TRUE(file.Read());
  EXPECT_EQ(file.text, content);
}

TEST(WholeFileRead, AnEmptyFileIsReadAndHoldsNothing) {
  ScratchDir tmp;
  WholeFile file = ReadWholeFile(tmp.Write("empty", "").string());
  EXPECT_TRUE(file.Read());
  EXPECT_EQ(file.text, "");
}

TEST(WholeFileRead, AFileThatDoesNotOpenIsReportedWithItsReason) {
  ScratchDir tmp;
  const std::string kAbsent = (tmp.dir / "absent").string();
  WholeFile file = ReadWholeFile(kAbsent);
  EXPECT_FALSE(file.Read());
  EXPECT_EQ(file.Failure("file '" + kAbsent + "'"),
            "cannot open file '" + kAbsent + "': No such file or directory");
}

TEST(WholeFileRead, AFileThatOpensButCannotBeReadIsReportedWithItsReason) {
  ScratchDir tmp;
  WholeFile file = ReadWholeFile(tmp.dir.string());
  EXPECT_FALSE(file.Read());
  EXPECT_EQ(file.text, "");
  EXPECT_EQ(file.Failure("file '" + tmp.dir.string() + "'"),
            "cannot read file '" + tmp.dir.string() + "': Is a directory");
}

}  // namespace
