#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_extended_vcd_from_source.h"

namespace delta {
namespace {

class DumpportsflushFiles : public ExtendedVcdFromSource {
 protected:
  int64_t RecordsOnDiskAfter(const std::string& flush) {
    Run("    $dumpports(u, \"one.vcd\");\n"
        "    $dumpports(v, \"two.vcd\");\n"
        "    #1 a = 1'b1;\n"
        "    c = 1'b1;\n"
        "    #1 " +
        flush + ";\n" + CountPortRecordsInto("one.vcd") + "    held = seen;\n" +
        CountPortRecordsInto("two.vcd") +
        "    seen = held * 100 + seen;\n"
        "    #1;\n");
    return Seen();
  }

  static std::string CountRecordsInto(const std::string& state) {
    return "    seen = 0;\n"
           "    rfd = $fopen(\"one.vcd\", \"r\");\n"
           "    while ($fgets(line, rfd))\n"
           "      if (line[0] == \"p\" && line[1] == \"" +
           state +
           "\") seen++;\n"
           "    $fclose(rfd);\n";
  }

  int64_t RunWith(const std::string& items, const std::string& calls) {
    std::string src = Design(calls);
    src.insert(src.find("  initial begin\n"), items);
    RunSource(src);
    return Seen();
  }

  int64_t HighRecordsOnDiskAfter(const std::string& flush,
                                 const std::string& items = "",
                                 const std::string& before = "") {
    return RunWith(items, before +
                              "    $dumpports(u, \"one.vcd\");\n"
                              "    #1 a = 1'b1;\n"
                              "    #1 " +
                              flush + ";\n" + CountRecordsInto("U") +
                              "    #1;\n");
  }
};

TEST_F(DumpportsflushFiles, DISABLED_ANamedFlushPutsThatFilesRecordsOnDisk) {
  EXPECT_EQ(RecordsOnDiskAfter("$dumpportsflush(\"one.vcd\")") / 100, 4);
}

TEST_F(DumpportsflushFiles, DISABLED_TheBareFormFlushesEveryFile) {
  EXPECT_EQ(RecordsOnDiskAfter("$dumpportsflush"), 402);
}

TEST_F(DumpportsflushFiles, DISABLED_TheEmptyParenthesisFormFlushesEveryFile) {
  EXPECT_EQ(RecordsOnDiskAfter("$dumpportsflush()"), 402);
}

TEST_F(DumpportsflushFiles, ANamedFlushOfTheOneFilePutsItsRecordsOnDisk) {
  EXPECT_EQ(HighRecordsOnDiskAfter("$dumpportsflush(\"one.vcd\")"), 1);
}

TEST_F(DumpportsflushFiles, FlushEmitsNoCommandAndDumpingContinues) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsflush(\"one.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(content.find("flush"), std::string::npos) << content;
  EXPECT_EQ(StatesFor(After(content, "#2"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(DumpportsflushFiles, AStringVariableNamesTheFlushedFile) {
  EXPECT_EQ(HighRecordsOnDiskAfter("$dumpportsflush(sname)"), 1);
}

TEST_F(DumpportsflushFiles, AnIntegralVariableNamesTheFlushedFile) {
  EXPECT_EQ(HighRecordsOnDiskAfter("$dumpportsflush(iname)"), 1);
}

TEST_F(DumpportsflushFiles, AParameterNamesTheFlushedFile) {
  EXPECT_EQ(HighRecordsOnDiskAfter("$dumpportsflush(FN)",
                                   "  parameter string FN = \"one.vcd\";\n"),
            1);
}

TEST_F(DumpportsflushFiles, ALocalparamNamesTheFlushedFile) {
  EXPECT_EQ(HighRecordsOnDiskAfter("$dumpportsflush(FN)",
                                   "  localparam string FN = \"one.vcd\";\n"),
            1);
}

TEST_F(DumpportsflushFiles, RepeatedFlushesAccumulateRecordsWithNoneLost) {
  RunWith("",
          "    $dumpports(u, \"one.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1 $dumpportsflush(\"one.vcd\");\n" +
              CountRecordsInto("U") +
              "    held = seen;\n"
              "    #1 a = 1'b0;\n"
              "    #1 a = 1'b1;\n"
              "    #1 $dumpportsflush(\"one.vcd\");\n" +
              CountRecordsInto("U") +
              "    seen = held * 100 + seen;\n"
              "    #1;\n");
  EXPECT_EQ(Seen(), 102);
}

TEST_F(DumpportsflushFiles, ALiteralFlushMatchesAFileNamedThroughAVariable) {
  EXPECT_EQ(RunWith("",
                    "    $dumpports(u, sname);\n"
                    "    #1 a = 1'b1;\n"
                    "    #1 $dumpportsflush(\"one.vcd\");\n" +
                        CountRecordsInto("U") + "    #1;\n"),
            1);
}

TEST_F(DumpportsflushFiles, AFlushNamingAnotherFileIsIgnored) {
  EXPECT_EQ(HighRecordsOnDiskAfter("$dumpportsflush(\"other.vcd\")"), 0);
  auto content = DumpFile("one.vcd");
  EXPECT_EQ(StatesFor(After(content, "#1"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(DumpportsflushFiles, AFlushNamingAnotherFileThroughAVariableIsIgnored) {
  EXPECT_EQ(HighRecordsOnDiskAfter("$dumpportsflush(sname)", "",
                                   "    sname = \"other.vcd\";\n"),
            0);
}

TEST_F(DumpportsflushFiles, AFlushAfterTheOpeningCheckpointPutsItOnDisk) {
  EXPECT_EQ(RunWith("",
                    "    $dumpports(u, \"one.vcd\");\n"
                    "    #1 $dumpportsflush(\"one.vcd\");\n" +
                        CountRecordsInto("D") + "    #1;\n"),
            1);
}

TEST_F(DumpportsflushFiles, AFlushFromAnAlwaysProcessPutsRecordsOnDisk) {
  EXPECT_EQ(RunWith("  always @(posedge c) $dumpportsflush(\"one.vcd\");\n",
                    "    $dumpports(u, \"one.vcd\");\n"
                    "    #1 a = 1'b1;\n"
                    "    #1 c = 1'b1;\n"
                    "    #1;\n" +
                        CountRecordsInto("U") + "    #1;\n"),
            1);
}

TEST_F(DumpportsflushFiles, AFlushWithNoDumpportsFileIsHarmless) {
  RunSource(
      Design("    #1 $dumpportsflush;\n"
             "    #1;\n"));
  EXPECT_EQ(NamesWritten(), "");
}

}  // namespace
}  // namespace delta
