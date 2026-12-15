#include <gtest/gtest.h>

#include <cstddef>
#include <string>

#include "fixture_diagnosed.h"
#include "fixture_simulator.h"
#include "fixture_vcd_dump_from_source.h"
#include "helpers_reported_error.h"
#include "simulator/vcd_dump_state.h"

namespace delta {
namespace {

class DumpportslimitSysTask : public VcdDumpFromSourceTestBase {
 protected:
  static std::string Counting(const std::string& items,
                              const std::string& calls) {
    return "module dut(input [7:0] n);\n"
           "endmodule\n"
           "module t;\n" +
           items +
           "  logic [7:0] d = 8'h00;\n"
           "  dut u(d);\n"
           "  initial begin\n"
           "    $dumpports(u, \"p.dump\");\n" +
           calls +
           "    repeat (40) #10 d = d + 1;\n"
           "  end\n"
           "endmodule\n";
  }

  std::string RunIn(SimFixture& f, const std::string& items,
                    const std::string& calls) {
    const std::string kSrc = Counting(items, calls);
    auto* design = ElaborateSrc(kSrc, f);
    EXPECT_NE(design, nullptr) << NoDesignReport(f.diag, kSrc);
    if (design == nullptr) return "";
    LowerAndRun(design, f);
    f.ctx.CloseVcdDump();
    return DumpFile("p.dump");
  }

  std::string RunLimited(const std::string& items, const std::string& calls) {
    return RunIn(f_, items, calls);
  }

  static size_t CountTimestamps(const std::string& content) {
    size_t n = 0;
    for (size_t pos = content.find("\n#"); pos != std::string::npos;
         pos = content.find("\n#", pos + 1)) {
      ++n;
    }
    return n;
  }
};

TEST_F(DumpportslimitSysTask, LimitReachedStopsPortDumpAndInsertsComment) {
  auto content = RunLimited("", "    $dumpportslimit(400, \"p.dump\");\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("\n#10\n"), std::string::npos) << content;
  auto comment = content.find("$comment");
  ASSERT_NE(comment, std::string::npos) << content;
  auto text = content.find("Dump limit of 400", comment);
  ASSERT_NE(text, std::string::npos) << content;
  EXPECT_LT(text, content.find("$end", comment)) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, NothingFollowsTheLimitComment) {
  auto content = RunLimited("", "    $dumpportslimit(400, \"p.dump\");\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  auto pos = content.find("Dump limit of");
  ASSERT_NE(pos, std::string::npos) << content;
  EXPECT_EQ(content.find("\n#", pos), std::string::npos) << content;
  EXPECT_EQ(content.find("\np", pos), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, BelowLimitDumpingContinuesWithoutComment) {
  auto content = RunLimited("", "    $dumpportslimit(1000000, \"p.dump\");\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
  EXPECT_NE(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, NoFilenameLimitAppliesToAllDumpportsFiles) {
  auto content = RunLimited("", "    $dumpportslimit(400);\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("Dump limit of 400"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, FilesizeFromParameter) {
  auto content = RunLimited("  parameter LIMIT = 400;\n",
                            "    $dumpportslimit(LIMIT, \"p.dump\");\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("Dump limit of 400"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, FilesizeFromLocalparam) {
  auto content = RunLimited("  localparam LIMIT = 400;\n",
                            "    $dumpportslimit(LIMIT, \"p.dump\");\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("Dump limit of 400"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, FilesizeFromVariableDeclInitializer) {
  auto content = RunLimited("  int lim = 400;\n",
                            "    $dumpportslimit(lim, \"p.dump\");\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("Dump limit of 400"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, FilesizeFromVariableProceduralAssignment) {
  auto content = RunLimited("  int lim;\n",
                            "    lim = 400;\n"
                            "    $dumpportslimit(lim, \"p.dump\");\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("Dump limit of 400"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, FilesizeFromExpression) {
  auto content =
      RunLimited("", "    $dumpportslimit(100 + 300, \"p.dump\");\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("Dump limit of 400"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, FilenameFromStringVariableProceduralAssignment) {
  auto content = RunLimited("  string fn;\n",
                            "    fn = \"p.dump\";\n"
                            "    $dumpportslimit(400, fn);\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("Dump limit of 400"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, FilenameFromStringVariableDeclInitializer) {
  auto content = RunLimited("  string fn = \"p.dump\";\n",
                            "    $dumpportslimit(400, fn);\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("Dump limit of 400"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, FilenameFromIntegralVariable) {
  auto content = RunLimited("  logic [47:0] fn = \"p.dump\";\n",
                            "    $dumpportslimit(400, fn);\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_NE(content.find("Dump limit of 400"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, UnknownFilenameLeavesDumpUnlimited) {
  auto content = RunLimited("", "    $dumpportslimit(400, \"other.vcd\");\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
  EXPECT_NE(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, UnknownFilenameInVariableLeavesDumpUnlimited) {
  auto content = RunLimited("  string fn = \"other.vcd\";\n",
                            "    $dumpportslimit(400, fn);\n");
  EXPECT_FALSE(f_.diag.HasErrors());
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
  EXPECT_NE(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, MissingFilesizeIsReported) {
  auto content = RunLimited("", "    $dumpportslimit;\n");
  EXPECT_TRUE(ReportedError(f_.diag.Diagnostics(),
                            "$dumpportslimit requires a filesize argument", 8,
                            "21.7.3.4"));
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
  EXPECT_NE(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, MissingFilesizeEmptyParenIsReported) {
  auto content = RunLimited("", "    $dumpportslimit();\n");
  EXPECT_TRUE(ReportedError(f_.diag.Diagnostics(),
                            "$dumpportslimit requires a filesize argument", 8,
                            "21.7.3.4"));
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, NullFilesizeWithFilenameIsReported) {
  auto content = RunLimited("", "    $dumpportslimit(, \"p.dump\");\n");
  EXPECT_TRUE(ReportedError(f_.diag.Diagnostics(),
                            "$dumpportslimit requires a filesize argument", 8,
                            "21.7.3.4"));
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
  EXPECT_NE(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(DumpportslimitSysTask, LargerByteBudgetRecordsMoreOfTheDump) {
  SimFixture f_small;
  auto small = RunIn(f_small, "", "    $dumpportslimit(400, \"p.dump\");\n");
  EXPECT_FALSE(f_small.diag.HasErrors());
  ASSERT_NE(small.find("Dump limit of 400"), std::string::npos) << small;
  SimFixture f_large;
  auto large = RunIn(f_large, "", "    $dumpportslimit(600, \"p.dump\");\n");
  EXPECT_FALSE(f_large.diag.HasErrors());
  ASSERT_NE(large.find("Dump limit of 600"), std::string::npos) << large;
  EXPECT_GT(CountTimestamps(large), CountTimestamps(small));
}

TEST_F(DumpportslimitSysTask, WithoutDumpFileIsHarmless) {
  SimFixture f;
  auto* design = ElaborateSrc(
      "module t;\n"
      "  logic [7:0] d;\n"
      "  initial begin\n"
      "    d = 8'h11;\n"
      "    #10 $dumpportslimit(300);\n"
      "    #10 d = 8'h22;\n"
      "  end\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
  EXPECT_EQ(f.ctx.Vcd().GetDumpportsWriter(), nullptr);
  EXPECT_FALSE(f.diag.HasErrors());
}

}  // namespace
}  // namespace delta
