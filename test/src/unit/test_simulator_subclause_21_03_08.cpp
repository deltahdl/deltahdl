#include <gtest/gtest.h>

#include <string>

#include "fixture_memory_files.h"

namespace {

TEST(EndOfMemoryFile, OnlyAReadPastTheEndDetectsIt) {
  EXPECT_EQ(RunReading("z", "  integer c, fresh, at_end, past;\n",
                       "    fresh = $feof(fd);\n"
                       "    c = $fgetc(fd);\n"
                       "    at_end = $feof(fd);\n"
                       "    c = $fgetc(fd);\n"
                       "    past = $feof(fd);\n"
                       "    $display(\"%0d %0d %0d\", fresh != 0, at_end != 0, "
                       "past != 0);\n"),
            "0 0 1\n");
}

TEST(EndOfMemoryFile, AFormattedReadThatRunsIntoTheEndDetectsIt) {
  EXPECT_EQ(RunReading("12 34", "  integer n, v, first, second;\n",
                       "    n = $fscanf(fd, \"%d\", v);\n"
                       "    first = $feof(fd);\n"
                       "    n = $fscanf(fd, \"%d\", v);\n"
                       "    second = $feof(fd);\n"
                       "    $display(\"%0d %0d %0d\", first != 0, second != 0, "
                       "v);\n"),
            "0 1 34\n");
}

TEST(EndOfMemoryFile, ADescriptorClosedBeforeTheEndHasDetectedNone) {
  EXPECT_EQ(RunReading("z", "  integer e;\n",
                       "    $fclose(fd);\n"
                       "    e = $feof(fd);\n"
                       "    $display(\"%0d\", e);\n"),
            "0\n");
}

}  // namespace
