#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "fixture_memory_files.h"

namespace {

constexpr std::string_view kEveryDestination =
    "  class Probe;\n"
    "    string why;\n"
    "    reg [639:0] bits;\n"
    "    static string shared;\n"
    "    function int check(integer fd); return $ferror(fd, why); endfunction\n"
    "  endclass\n"
    "  Probe p = new;\n"
    "  string s;\n"
    "  reg [639:0] v;\n"
    "  integer c, a, b, d, e, g;\n";

constexpr std::string_view kAskIntoEach =
    "    a = p.check(fd);\n"
    "    b = $ferror(fd, p.bits);\n"
    "    d = $ferror(fd, Probe::shared);\n"
    "    e = $ferror(fd, s);\n"
    "    g = $ferror(fd, v);\n"
    "    $display(\"%0d %0d %0d %0d %0d\", a != 0, b != 0, d != 0, e != 0, "
    "g != 0);\n"
    "    $display(\"%0d %0d %0d %0d %0d\", p.why.len() > 0, p.bits != 0, "
    "Probe::shared.len() > 0, s.len() > 0, v != 0);\n";

TEST(ErrorStatusOfMemoryFile, AFailureIsDescribedInEveryKindOfVariable) {
  EXPECT_EQ(
      RunReading("ok", std::string(kEveryDestination),
                 "    c = $fseek(fd, 0, 3);\n" + std::string(kAskIntoEach)),
      "1 1 1 1 1\n1 1 1 1 1\n");
}

TEST(ErrorStatusOfMemoryFile, NoFailureClearsEveryKindOfVariable) {
  EXPECT_EQ(
      RunReading("ok", std::string(kEveryDestination),
                 "    p.why = \"old\"; p.bits = \"old\";\n"
                 "    Probe::shared = \"old\"; s = \"old\"; v = \"old\";\n"
                 "    c = $fgetc(fd);\n" +
                     std::string(kAskIntoEach)),
      "0 0 0 0 0\n0 0 0 0 0\n");
}

TEST(ErrorStatusOfMemoryFile, AWriteTheFileRefusesIsReported) {
  EXPECT_EQ(RunReading("ok", "  integer e;\n  string why;\n",
                       "    $fwrite(fd, \"x\");\n"
                       "    e = $ferror(fd, why);\n"
                       "    $display(\"%0d %0d\", e != 0, why.len() > 0);\n"),
            "1 1\n");
}

TEST(ErrorStatusOfMemoryFile, ADescriptorNoOperationUsedHasNoError) {
  EXPECT_EQ(RunReading("ok", "  integer e;\n  string why = \"old\";\n",
                       "    e = $ferror(32'h8000_0009, why);\n"
                       "    $display(\"%0d %0d\", e, why.len());\n"),
            "0 0\n");
}

}  // namespace
