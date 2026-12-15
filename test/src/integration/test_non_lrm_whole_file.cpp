#include <gtest/gtest.h>

#include <cstdio>
#include <string>

#include "common/whole_file.h"
#include "fixture_scratch_dir.h"

using namespace delta;

namespace {

TEST(WholeFileRead, AFileIsReadToItsEnd) {
  ScratchDir tmp;
  WholeFile file =
      ReadWholeFile(std::fopen(tmp.Write("a", "x\ny").c_str(), "rb"));
  EXPECT_TRUE(file.Read());
  EXPECT_EQ(file.text, "x\ny");
}

TEST(WholeFileRead, AFileThatDoesNotOpenIsReportedWithItsReason) {
  ScratchDir tmp;
  const std::string kAbsent = (tmp.dir / "absent").string();
  WholeFile file = ReadWholeFile(std::fopen(kAbsent.c_str(), "rb"));
  EXPECT_FALSE(file.Read());
  EXPECT_EQ(file.Failure("file '" + kAbsent + "'"),
            "cannot open file '" + kAbsent + "': No such file or directory");
}

TEST(WholeFileRead, AFileThatOpensButCannotBeReadIsReportedWithItsReason) {
  ScratchDir tmp;
  WholeFile file = ReadWholeFile(std::fopen(tmp.dir.c_str(), "rb"));
  EXPECT_FALSE(file.Read());
  EXPECT_EQ(file.text, "");
  EXPECT_EQ(file.Failure("file '" + tmp.dir.string() + "'"),
            "cannot read file '" + tmp.dir.string() + "': Is a directory");
}

}  // namespace
