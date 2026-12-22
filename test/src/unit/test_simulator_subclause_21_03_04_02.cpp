#include <gtest/gtest.h>

#include <string>

#include "fixture_memory_files.h"
#include "fixture_simulator.h"

using namespace delta;

namespace {

TEST(ReadLineFromMemory, AStringTakesTheLineWithItsNewlineAndThenTheRest) {
  EXPECT_EQ(RunReading("ab\ncdef", "  integer n, m, k;\n  string a, b, c;\n",
                       "    n = $fgets(a, fd);\n"
                       "    m = $fgets(b, fd);\n"
                       "    k = $fgets(c, fd);\n"
                       "    $display(\"%0d %0d %0d\", n, m, k);\n"
                       "    $display(\"%0d %0d %0d\", a == \"ab\\n\", "
                       "b == \"cdef\", c.len());\n"),
            "3 4 0\n1 1 0\n");
}

TEST(ReadLineFromMemory, AFilledVectorEndsTheReadAndTheNextGoesOn) {
  EXPECT_EQ(RunReading("abcdefg\nh",
                       "  integer n, m, k;\n  reg [23:0] a, b;\n"
                       "  reg [31:0] c;\n",
                       "    n = $fgets(a, fd);\n"
                       "    m = $fgets(b, fd);\n"
                       "    k = $fgets(c, fd);\n"
                       "    $display(\"%0d %0d %0d\", n, m, k);\n"
                       "    $display(\"%s %s %h\", a, b, c);\n"),
            "3 3 2\nabc def 0000670a\n");
}

TEST(ReadLineFromMemory, APartialByteOfTheVectorHoldsNoCharacter) {
  EXPECT_EQ(RunReading("abc",
                       "  integer n, m, c;\n  reg [19:0] a;\n"
                       "  reg [6:0] b = 7'h55;\n",
                       "    n = $fgets(a, fd);\n"
                       "    m = $fgets(b, fd);\n"
                       "    c = $fgetc(fd);\n"
                       "    $display(\"%0d %h %0d %h %0d\", n, a, m, b, c);\n"),
            "2 06162 0 55 99\n");
}

TEST(ReadLineFromMemory, APropertyTakesTheLineInAMethodAndThroughAHandle) {
  EXPECT_EQ(RunReading("one\ntwo\nthree\n",
                       "  class Reader;\n"
                       "    string line;\n"
                       "    logic [23:0] w;\n"
                       "    function int get(integer fd);\n"
                       "      return $fgets(line, fd);\n"
                       "    endfunction\n"
                       "  endclass\n"
                       "  Reader r = new;\n"
                       "  integer n, m, k;\n",
                       "    n = r.get(fd);\n"
                       "    $write(\"%0d %s\", n, r.line);\n"
                       "    m = $fgets(r.line, fd);\n"
                       "    $write(\"%0d %s\", m, r.line);\n"
                       "    k = $fgets(r.w, fd);\n"
                       "    $display(\"%0d %s\", k, r.w);\n"),
            "4 one\n4 two\n3 thr\n");
}

TEST(ReadLineFromMemory, ADescriptorNotOpenForReadingGivesZeroAndACause) {
  MemoryFiles files;
  files.Writes(0x80000003);
  EXPECT_EQ(RunCapture("module t;\n"
                       "  integer n, err;\n"
                       "  string s = \"kept\", why;\n"
                       "  initial begin\n"
                       "    n = $fgets(s, 32'h8000_0003);\n"
                       "    err = $ferror(32'h8000_0003, why);\n"
                       "    $display(\"%0d %s %0d %0d\", n, s, err != 0, "
                       "why.len() > 0);\n"
                       "  end\n"
                       "endmodule\n",
                       files.f),
            "0 kept 1 1\n");
}

}  // namespace
