#include <gtest/gtest.h>

#include <format>
#include <string>

#include "fixture_memory_dump_run.h"
#include "helpers_reported_error.h"
#include "helpers_text_lines.h"

using namespace delta;

namespace {

constexpr const char* kChangedPort = "pUDUDDUDU";

std::string ControlledDesign(const std::string& dump,
                             const std::string& control) {
  return "module dut(input [7:0] n);\n"
         "endmodule\n"
         "module t;\n"
         "  parameter string PAR = \"q.vcd\";\n"
         "  logic [7:0] d = 8'h00;\n"
         "  string same = \"p.vcd\";\n"
         "  string other = \"q.vcd\";\n"
         "  logic [39:0] bits = \"q.vcd\";\n"
         "  dut u(d);\n"
         "  initial begin\n"
         "    " +
         dump +
         ";\n"
         "    #10 " +
         control +
         ";\n"
         "    #10 d = 8'ha5;\n"
         "    #10;\n"
         "  end\n"
         "endmodule\n";
}

std::string Controlled(const std::string& dump, const std::string& control) {
  MemoryDumpRun run;
  run.Run(ControlledDesign(dump, control));
  return run.OnlyFile();
}

std::string Controlled(const std::string& control) {
  return Controlled("$dumpports(u, \"p.vcd\")", control);
}

TEST(ExtendedVcdTasks, ATaskNamingAFileNoDumpportsNamedIsIgnored) {
  for (const char* dump : {"$dumpports(u, \"p.vcd\")", "$dumpports(u)"}) {
    const std::string kUncontrolled = Controlled(dump, "");
    EXPECT_TRUE(Holds(kUncontrolled, kChangedPort)) << kUncontrolled;
    for (const char* name : {"\"q.vcd\"", "other", "bits", "PAR"}) {
      const std::string kNamed = std::format("({})", name);
      for (const char* task :
           {"$dumpportsoff", "$dumpportsall", "$dumpportsflush"}) {
        EXPECT_EQ(Controlled(dump, task + kNamed), kUncontrolled)
            << dump << " " << task << kNamed;
      }
      EXPECT_EQ(Controlled(dump, std::format("$dumpportslimit(1, {})", name)),
                kUncontrolled)
          << dump << " " << name;
      EXPECT_EQ(Controlled(dump, "$dumpportsoff;\n    $dumpportson" + kNamed),
                Controlled(dump, "$dumpportsoff"))
          << dump << " " << name;
    }
  }
}

TEST(ExtendedVcdTasks, ATaskNamingTheDumpportsFileOrNoneActs) {
  for (const char* list : {"", "()", "(\"p.vcd\")", "(same)"}) {
    const std::string kList = list;
    const std::string kStopped = Controlled("$dumpportsoff" + kList);
    EXPECT_TRUE(Holds(kStopped, "#10\n$dumpportsoff\n")) << kStopped;
    EXPECT_FALSE(Holds(kStopped, kChangedPort)) << kStopped;
    const std::string kResumed =
        Controlled("$dumpportsoff;\n    #5 $dumpportson" + kList);
    EXPECT_TRUE(Holds(kResumed, "#15\n$dumpportson\n")) << kResumed;
    EXPECT_TRUE(Holds(kResumed, kChangedPort)) << kResumed;
    const std::string kChecked = Controlled("$dumpportsall" + kList);
    EXPECT_TRUE(Holds(kChecked, "#10\n$dumpportsall\n")) << kChecked;
    EXPECT_EQ(Controlled("$dumpportsflush" + kList), Controlled("")) << list;
  }
}

TEST(ExtendedVcdTasks, ALimitHoldsForTheDumpportsFileItNamesOrForEvery) {
  for (const char* list : {"(1)", "(1, )", "(1, \"p.vcd\")", "(1, same)"}) {
    const std::string kLimited =
        Controlled("$dumpportslimit" + std::string(list));
    EXPECT_TRUE(Holds(kLimited, "Dump limit of 1 bytes reached")) << kLimited;
    EXPECT_FALSE(Holds(kLimited, kChangedPort)) << kLimited;
  }
}

TEST(ExtendedVcdTasks, ALimitWithNoFilesizeIsReported) {
  for (const char* call : {"$dumpportslimit", "$dumpportslimit()",
                           "$dumpportslimit(, \"p.vcd\")"}) {
    const std::string kSource =
        ControlledDesign("$dumpports(u, \"p.vcd\")", call);
    MemoryDumpRun run;
    run.Run(kSource);
    EXPECT_TRUE(ReportedError(run.f.diag.Diagnostics(),
                              "$dumpportslimit requires a filesize argument",
                              LineHolding(kSource, call), "21.7.3.4"))
        << call;
  }
}

TEST(ExtendedVcdTasks, StoppingAStoppedDumpAndResumingARunningOneAreIgnored) {
  EXPECT_EQ(Controlled("$dumpportson"), Controlled(""));
  EXPECT_EQ(Controlled("$dumpportsoff;\n    #5 $dumpportsoff"),
            Controlled("$dumpportsoff;\n    #5 "));
}

TEST(ExtendedVcdTasks, AClosedDumpRecordsNothingMore) {
  const std::string kClosed = Controlled("$vcdclose");
  EXPECT_TRUE(kClosed.ends_with("$vcdclose #10 $end\n")) << kClosed;
  EXPECT_FALSE(Holds(kClosed, kChangedPort)) << kClosed;
}

}  // namespace
