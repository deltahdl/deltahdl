#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_memory_dump_run.h"
#include "helpers_text_section.h"

namespace {

struct DumpfileCall {
  const char* call;
  const char* file;
  const char* version;
};

std::string DumpfileDesign(const std::string& call) {
  return "module t;\n"
         "  parameter string PAR = \"par.vcd\";\n"
         "  logic b = 1'b1;\n"
         "  string s = \"var.vcd\";\n"
         "  logic [63:0] bits = \"n.vcd\";\n"
         "  function string named();\n"
         "    return \"fn.vcd\";\n"
         "  endfunction\n"
         "  initial begin\n"
         "    " +
         call +
         ";\n"
         "    $dumpvars;\n"
         "  end\n"
         "endmodule\n";
}

TEST(DumpfileName, EveryFormOfFilenameNamesTheFileAndIsKeptUnevaluated) {
  const std::vector<DumpfileCall> kCalls = {
      {"$dumpfile(\"lit.vcd\")", "lit.vcd ", "  $dumpfile(\"lit.vcd\")\n"},
      {"$dumpfile(\"oct\\056vcd\")", "oct.vcd ",
       "  $dumpfile(\"oct\\056vcd\")\n"},
      {"$dumpfile(\"\"\"tri\"q.vcd\"\"\")", "tri\"q.vcd ",
       "  $dumpfile(\"\"\"tri\"q.vcd\"\"\")\n"},
      {"$dumpfile(s)", "var.vcd ", "  $dumpfile(s)\n"},
      {"$dumpfile(bits)", "n.vcd ", "  $dumpfile(bits)\n"},
      {"$dumpfile(PAR)", "par.vcd ", "  $dumpfile(PAR)\n"},
      {"$dumpfile({\"two\", \".vcd\"})", "two.vcd ",
       "  $dumpfile({\"two\", \".vcd\"})\n"},
      {"$dumpfile(b ? \"y.vcd\" : \"n.vcd\")", "y.vcd ",
       "  $dumpfile(b ? \"y.vcd\" : \"n.vcd\")\n"},
      {"$dumpfile(named())", "fn.vcd ", "  $dumpfile(named())\n"},
      {"$dumpfile($sformatf(\"s%0d.vcd\", 7))", "s7.vcd ",
       "  $dumpfile($sformatf(\"s%0d.vcd\", 7))\n"},
  };
  for (const DumpfileCall& written : kCalls) {
    MemoryDumpRun run;
    run.Run(DumpfileDesign(written.call));
    EXPECT_EQ(run.Names(), written.file) << written.call;
    EXPECT_EQ(TextBetween(run.OnlyFile(), "DeltaHDL 0.1.0\n", "$end"),
              written.version)
        << written.call;
  }
}

TEST(DumpfileName, NoFilenameNamesTheDefaultFile) {
  for (const char* call : {"$dumpfile", "$dumpfile()"}) {
    MemoryDumpRun run;
    run.Run(DumpfileDesign(call));
    EXPECT_EQ(run.Names(), "dump.vcd ") << call;
    EXPECT_EQ(TextBetween(run.OnlyFile(), "DeltaHDL 0.1.0\n", "$end"), "")
        << call;
  }
}

}  // namespace
