#include <gtest/gtest.h>
#include <stdio.h>
#include <unistd.h>

#include <array>
#include <cerrno>
#include <cstddef>
#include <cstdio>
#include <string>

#include "common/whole_file.h"

using namespace delta;

namespace {

TEST(WholeFileStream, EveryByteOfAStreamLongerThanOneReadIsKept) {
  std::string content;
  for (std::size_t i = 0; i < 200000; ++i) {
    content += static_cast<char>(i % 251);
  }
  const WholeFile kFile =
      ReadWholeFile(fmemopen(content.data(), content.size(), "r"));
  EXPECT_TRUE(kFile.Read());
  EXPECT_EQ(kFile.text, content);
}

TEST(WholeFileStream, AStreamThatEndsAtOnceHoldsNothing) {
  std::array<int, 2> ends{};
  ASSERT_EQ(pipe(ends.data()), 0);
  close(ends[1]);
  const WholeFile kFile = ReadWholeFile(fdopen(ends[0], "r"));
  EXPECT_TRUE(kFile.Read());
  EXPECT_EQ(kFile.text, "");
}

TEST(WholeFileStream, AStreamThatWasNotOpenedIsReportedWithItsReason) {
  errno = EACCES;
  const WholeFile kFile = ReadWholeFile(nullptr);
  EXPECT_FALSE(kFile.Read());
  EXPECT_EQ(kFile.Failure("file 'a'"),
            "cannot open file 'a': Permission denied");
}

TEST(WholeFileStream, AStreamThatCannotBeReadIsReportedWithItsReason) {
  std::array<int, 2> ends{};
  ASSERT_EQ(pipe(ends.data()), 0);
  std::FILE* in = fdopen(ends[0], "r");
  close(ends[0]);
  close(ends[1]);
  const WholeFile kFile = ReadWholeFile(in);
  EXPECT_FALSE(kFile.Read());
  EXPECT_EQ(kFile.text, "");
  EXPECT_EQ(kFile.Failure("file 'a'"),
            "cannot read file 'a': Bad file descriptor");
}

}  // namespace
