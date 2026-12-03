#include <gtest/gtest.h>

#include <string>

#include "fixture_extended_vcd_from_source.h"

namespace delta {
namespace {

class DumpportsallFiles : public ExtendedVcdFromSource {
 protected:
  void ExpectEveryFileCheckpointed(const std::string& call) {
    auto one =
        Run("    $dumpports(u, \"one.vcd\");\n"
            "    $dumpports(v, \"two.vcd\");\n"
            "    #1 a = 1'b1;\n"
            "    #1 " +
            call +
            ";\n"
            "    #1;\n");
    auto two = DumpFile("two.vcd");
    EXPECT_EQ(StatesFor(Section(one, "$dumpportsall"), PortCode(one, "u", "b")),
              "H")
        << one;
    EXPECT_EQ(StatesFor(Section(two, "$dumpportsall"), PortCode(two, "v", "c")),
              "D")
        << two;
  }

  void ExpectNamedFileCheckpointed(const std::string& call) {
    auto content =
        Run("    $dumpports(u, \"one.vcd\");\n"
            "    #1 a = 1'b1;\n"
            "    #1 " +
            call +
            ";\n"
            "    #1;\n");
    auto all = Section(content, "$dumpportsall");
    EXPECT_EQ(StatesFor(all, PortCode(content, "u", "a")), "U") << content;
    EXPECT_EQ(StatesFor(all, PortCode(content, "u", "b")), "H") << content;
  }
};

TEST_F(DumpportsallFiles, AStringLiteralNamesTheCheckpointedFile) {
  ExpectNamedFileCheckpointed("$dumpportsall(\"one.vcd\")");
}

TEST_F(DumpportsallFiles, AStringVariableNamesTheCheckpointedFile) {
  ExpectNamedFileCheckpointed("$dumpportsall(sname)");
}

TEST_F(DumpportsallFiles, AnIntegralVariableNamesTheCheckpointedFile) {
  ExpectNamedFileCheckpointed("$dumpportsall(iname)");
}

TEST_F(DumpportsallFiles, DISABLED_TheBareFormCheckpointsEveryFile) {
  ExpectEveryFileCheckpointed("$dumpportsall");
}

TEST_F(DumpportsallFiles,
       DISABLED_TheEmptyParenthesisFormCheckpointsEveryFile) {
  ExpectEveryFileCheckpointed("$dumpportsall()");
}

TEST_F(DumpportsallFiles, CheckpointFollowsItsTimeMarker) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsall(\"one.vcd\");\n"
          "    #1;\n");
  EXPECT_NE(content.find("\n#1\n$dumpportsall\n"), std::string::npos)
      << content;
}

TEST_F(DumpportsallFiles, DumpingContinuesAfterTheCheckpoint) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsall(\"one.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(StatesFor(After(content, "#2"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(DumpportsallFiles, CheckpointRecordsAnUnknownValuedPort) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 a = 1'bx;\n"
          "    #1 $dumpportsall(\"one.vcd\");\n"
          "    #1;\n");
  auto all = Section(content, "$dumpportsall");
  EXPECT_EQ(StatesFor(all, PortCode(content, "u", "a")), "N") << content;
  EXPECT_EQ(StatesFor(all, PortCode(content, "u", "b")), "X") << content;
}

TEST_F(DumpportsallFiles, CheckpointAfterASuspendAndResume) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1 $dumpportson(\"one.vcd\");\n"
          "    #1 $dumpportsall(\"one.vcd\");\n"
          "    #1;\n");
  EXPECT_NE(content.find("\n#3\n$dumpportsall\n"), std::string::npos)
      << content;
  EXPECT_EQ(
      StatesFor(Section(content, "$dumpportsall"), PortCode(content, "u", "a")),
      "D")
      << content;
}

TEST_F(DumpportsallFiles, NamingAnotherFileWritesNoCheckpoint) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsall(\"other.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsall"), 0u) << content;
  EXPECT_EQ(StatesFor(After(content, "#2"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(DumpportsallFiles, NamingAnotherFileThroughAVariableWritesNoCheckpoint) {
  auto content =
      Run("    sname = \"other.vcd\";\n"
          "    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsall(sname);\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsall"), 0u) << content;
}

}  // namespace
}  // namespace delta
