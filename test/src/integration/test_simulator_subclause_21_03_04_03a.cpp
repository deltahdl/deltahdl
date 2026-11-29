#include <gtest/gtest.h>

#include <cstdio>
#include <string>

#include "fixture_simulator.h"
#include "helpers_temp_file.h"

using namespace delta;

namespace {

TEST(ReadingFormattedData, FscanfReadsFieldsAndReturnsCount) {
  SysTaskFixture f;
  std::string tmp = "/tmp/deltahdl_213403_fields.txt";
  SeedFile(tmp, "42 ff");
  std::string out = RunCapture(
      "module t;\n"
      "  integer fd, n, m, d, h, e;\n"
      "  initial begin\n"
      "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    n = $fscanf(fd, \"%d %h\", d, h);\n"
          "    $display(\"n=%0d d=%0d h=%0h\", n, d, h);\n"
          "    $fclose(fd);\n"
          "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    m = $fscanf(fd, \"%d %d %d\", d, h, e);\n"
          "    $display(\"m=%0d\", m);\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_NE(out.find("n=2 d=42 h=ff"), std::string::npos) << out;
  EXPECT_NE(out.find("m=1"), std::string::npos) << out;
  std::remove(tmp.c_str());
}

TEST(ReadingFormattedData, FormatMayBeAVariableExpression) {
  SysTaskFixture f;
  std::string tmp = "/tmp/deltahdl_213403_fmtvar.txt";
  SeedFile(tmp, "beef");
  std::string out = RunCapture(
      "module t;\n"
      "  string sfmt;\n"
      "  reg [15:0] ifmt;\n"
      "  integer fd, n, m, d, h;\n"
      "  initial begin\n"
      "    sfmt = \"%d\";\n"
      "    n = $sscanf(\"42\", sfmt, d);\n"
      "    $display(\"n=%0d d=%0d\", n, d);\n"
      "    ifmt = \"%h\";\n"
      "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    m = $fscanf(fd, ifmt, h);\n"
          "    $display(\"m=%0d h=%0h\", m, h);\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_NE(out.find("n=1 d=42"), std::string::npos) << out;
  EXPECT_NE(out.find("m=1 h=beef"), std::string::npos) << out;
  std::remove(tmp.c_str());
}

TEST(ReadingFormattedData, UnformattedTwoValueRoundTripsThroughFwrite) {
  SysTaskFixture f;
  std::string tmp = "/tmp/deltahdl_213403_u.bin";
  std::string out = RunCapture(
      "module t;\n"
      "  reg [15:0] src, dst;\n"
      "  integer fd, n;\n"
      "  initial begin\n"
      "    src = 16'hbeef;\n"
      "    fd = $fopen(\"" +
          tmp +
          "\", \"w\");\n"
          "    $fwrite(fd, \"%u\", src);\n"
          "    $fclose(fd);\n"
          "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    n = $fscanf(fd, \"%u\", dst);\n"
          "    $display(\"n=%0d dst=%h\", n, dst);\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_NE(out.find("n=1 dst=beef"), std::string::npos) << out;
  std::remove(tmp.c_str());
}

TEST(ReadingFormattedData, UnformattedFourValueRoundTripsPreservingXz) {
  SysTaskFixture f;
  std::string tmp = "/tmp/deltahdl_213403_z.bin";
  std::string out = RunCapture(
      "module t;\n"
      "  reg [7:0] src, dst;\n"
      "  integer fd, n;\n"
      "  initial begin\n"
      "    src = 8'b1x0z01zx;\n"
      "    fd = $fopen(\"" +
          tmp +
          "\", \"w\");\n"
          "    $fwrite(fd, \"%z\", src);\n"
          "    $fclose(fd);\n"
          "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    n = $fscanf(fd, \"%z\", dst);\n"
          "    $display(\"n=%0d dst=%b\", n, dst);\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_NE(out.find("n=1 dst=1x0z01zx"), std::string::npos) << out;
  std::remove(tmp.c_str());
}

TEST(ReadingFormattedData, ConflictingAndTrailingCharactersStayUnread) {
  SysTaskFixture f;
  std::string tmp = "/tmp/deltahdl_213403_unread.txt";
  SeedFile(tmp, "12x 34 z");
  std::string out = RunCapture(
      "module t;\n"
      "  integer fd, n, d, c1, c2;\n"
      "  initial begin\n"
      "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    n = $fscanf(fd, \"%d\", d);\n"
          "    c1 = $fgetc(fd);\n"
          "    n = $fscanf(fd, \"%d\", d);\n"
          "    c2 = $fgetc(fd);\n"
          "    $display(\"c1=%0d d=%0d c2=%0d\", c1, d, c2);\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_NE(out.find("c1=120 d=34 c2=32"), std::string::npos) << out;
  std::remove(tmp.c_str());
}

TEST(ReadingFormattedData, EofAndMatchingFailureReturnValues) {
  SysTaskFixture f;
  std::string tmp = "/tmp/deltahdl_213403_empty.txt";
  SeedFile(tmp, "");
  std::string out = RunCapture(
      "module t;\n"
      "  integer fd, n, m, d;\n"
      "  initial begin\n"
      "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    n = $fscanf(fd, \"%d\", d);\n"
          "    $fclose(fd);\n"
          "    m = $sscanf(\"abc\", \"%d\", d);\n"
          "    $display(\"n=%0d m=%0d\", n, m);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_NE(out.find("n=-1 m=0"), std::string::npos) << out;
  std::remove(tmp.c_str());
}

TEST(ReadingFormattedData, WhitespaceDirectiveMatchesRunAndConsumesTrailing) {
  SysTaskFixture f;
  std::string tmp = "/tmp/deltahdl_213403_wsdir.txt";
  SeedFile(tmp, "5  x");
  std::string out = RunCapture(
      "module t;\n"
      "  reg [31:0] src;\n"
      "  integer fd, n, m, a, b, d, c;\n"
      "  initial begin\n"
      "    src = {\"1\", 8'h09, 8'h0a, \"2\"};\n"
      "    n = $sscanf(src, \"%d %d\", a, b);\n"
      "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    m = $fscanf(fd, \"%d \", d);\n"
          "    c = $fgetc(fd);\n"
          "    $display(\"n=%0d a=%0d b=%0d m=%0d d=%0d c=%0d\",\n"
          "             n, a, b, m, d, c);\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_NE(out.find("n=2 a=1 b=2 m=1 d=5 c=120"), std::string::npos) << out;
  std::remove(tmp.c_str());
}

TEST(ReadingFormattedData, FormatExpressionFormsCrossFunctions) {
  SysTaskFixture f;
  std::string tmp = "/tmp/deltahdl_213403_fmtcross.txt";
  SeedFile(tmp, "55");
  std::string out = RunCapture(
      "module t;\n"
      "  reg [15:0] ifmt;\n"
      "  string sfmt;\n"
      "  integer fd, n, m, a, b;\n"
      "  initial begin\n"
      "    ifmt = \"%d\";\n"
      "    n = $sscanf(\"64\", ifmt, a);\n"
      "    sfmt = \"%d\";\n"
      "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    m = $fscanf(fd, sfmt, b);\n"
          "    $display(\"n=%0d a=%0d m=%0d b=%0d\", n, a, m, b);\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_NE(out.find("n=1 a=64 m=1 b=55"), std::string::npos) << out;
  std::remove(tmp.c_str());
}

TEST(ReadingFormattedData, FscanfUnknownBitsInFormatReturnsEof) {
  SysTaskFixture f;
  std::string tmp = "/tmp/deltahdl_213403_fmtxz.txt";
  SeedFile(tmp, "42");
  std::string out = RunCapture(
      "module t;\n"
      "  reg [15:0] bad;\n"
      "  integer fd, n, d;\n"
      "  initial begin\n"
      "    bad = 16'hxxxx;\n"
      "    d = 6;\n"
      "    fd = $fopen(\"" +
          tmp +
          "\", \"r\");\n"
          "    n = $fscanf(fd, bad, d);\n"
          "    $display(\"n=%0d d=%0d\", n, d);\n"
          "    $fclose(fd);\n"
          "  end\n"
          "endmodule\n",
      f);
  EXPECT_NE(out.find("n=-1 d=6"), std::string::npos) << out;
  std::remove(tmp.c_str());
}

}  // namespace
