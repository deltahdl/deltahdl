#include <gtest/gtest.h>

#include <string>

#include "fixture_vcd_dump_from_source.h"

using namespace delta;

namespace {

class DumpfileSysTask : public VcdDumpFromSourceTestBase {
 protected:
  std::string FilesWrittenBy(const std::string& src) {
    RunSource(src);
    return NamesWritten();
  }
};

TEST_F(DumpfileSysTask, StringLiteralSpecifiesFileName) {
  EXPECT_EQ(FilesWrittenBy("module t;\n"
                           "  logic a;\n"
                           "  initial begin\n"
                           "    $dumpfile(\"module1.dump\");\n"
                           "    $dumpvars;\n"
                           "  end\n"
                           "endmodule\n"),
            "module1.dump");
  EXPECT_NE(DumpFile("module1.dump").find("$enddefinitions"),
            std::string::npos);
}

TEST_F(DumpfileSysTask, StringVariableSpecifiesFileName) {
  EXPECT_EQ(FilesWrittenBy("module t;\n"
                           "  logic a;\n"
                           "  string fname;\n"
                           "  initial begin\n"
                           "    fname = \"wave.vcd\";\n"
                           "    $dumpfile(fname);\n"
                           "    $dumpvars;\n"
                           "  end\n"
                           "endmodule\n"),
            "wave.vcd");
}

TEST_F(DumpfileSysTask, IntegralValueSpecifiesFileName) {
  EXPECT_EQ(FilesWrittenBy("module t;\n"
                           "  logic a;\n"
                           "  reg [31:0] code;\n"
                           "  initial begin\n"
                           "    code = \"wave\";\n"
                           "    $dumpfile(code);\n"
                           "    $dumpvars;\n"
                           "  end\n"
                           "endmodule\n"),
            "wave");
}

TEST_F(DumpfileSysTask, OmittedArgumentDefaultsToDumpVcd) {
  EXPECT_EQ(FilesWrittenBy("module t;\n"
                           "  logic a;\n"
                           "  initial begin\n"
                           "    $dumpfile;\n"
                           "    $dumpvars;\n"
                           "  end\n"
                           "endmodule\n"),
            "dump.vcd");
}

TEST_F(DumpfileSysTask, UnspecifiedFileNameWritesTheDefaultDumpVcd) {
  RunSource(
      "module t;\n"
      "  logic a;\n"
      "  initial begin\n"
      "    a = 1'b0;\n"
      "    $dumpvars;\n"
      "    #10 a = 1'b1;\n"
      "  end\n"
      "endmodule\n");

  EXPECT_EQ(NamesWritten(), "dump.vcd");
  EXPECT_NE(DumpFile("dump.vcd").find("$enddefinitions"), std::string::npos);
}

}  // namespace
