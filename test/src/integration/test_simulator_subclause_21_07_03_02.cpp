#include <gtest/gtest.h>

#include <string>

#include "fixture_extended_vcd_from_source.h"
#include "helpers_text_section.h"

namespace delta {
namespace {

class DumpportsOffOn : public ExtendedVcdFromSource {};

TEST_F(DumpportsOffOn, DISABLED_OffWritesUnknownPortRecordsThenNothing) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  auto off = Section(content, "$dumpportsoff");
  EXPECT_EQ(StatesFor(off, PortCode(content, "u", "a")), "N") << content;
  EXPECT_EQ(StatesFor(off, PortCode(content, "u", "b")), "X") << content;
  EXPECT_EQ(off.find("\nx"), std::string::npos) << content;
  auto rest = content.substr(content.find("$end", content.find(off)));
  EXPECT_EQ(StatesFor(rest, PortCode(content, "u", "a")), "") << content;
}

TEST_F(DumpportsOffOn, OnWritesEachPortsCurrentValue) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1 $dumpportson(\"one.vcd\");\n"
          "    #1;\n");
  auto on = Section(content, "$dumpportson");
  EXPECT_EQ(StatesFor(on, PortCode(content, "u", "a")), "U") << content;
  EXPECT_EQ(StatesFor(on, PortCode(content, "u", "b")), "H") << content;
}

TEST_F(DumpportsOffOn, DISABLED_WithNoFilenameEveryFileIsSuspendedAndResumed) {
  auto one =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    $dumpports(v, \"two.vcd\");\n"
          "    #1 $dumpportsoff;\n"
          "    #1 c = 1'b1;\n"
          "    #1 $dumpportson;\n"
          "    #1;\n");
  auto two = DumpFile("two.vcd");
  for (const auto& content : {one, two}) {
    EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
    EXPECT_EQ(CountSections(content, "$dumpportson"), 1u) << content;
  }
  EXPECT_EQ(StatesFor(Section(two, "$dumpportsoff"), PortCode(two, "v", "c")),
            "N")
      << two;
  EXPECT_EQ(StatesFor(Section(two, "$dumpportson"), PortCode(two, "v", "c")),
            "U")
      << two;
}

TEST_F(DumpportsOffOn, RepeatedOffAndOnWriteOneSectionEach) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff;\n"
          "    #1 $dumpportsoff;\n"
          "    #1 $dumpportson;\n"
          "    #1 $dumpportson;\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
  EXPECT_EQ(CountSections(content, "$dumpportson"), 1u) << content;
}

TEST_F(DumpportsOffOn, SuspendCheckpointFollowsItsTimeMarker) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1;\n");
  EXPECT_NE(content.find("\n#1\n$dumpportsoff\n"), std::string::npos)
      << content;
}

TEST_F(DumpportsOffOn, ResumeCheckpointFollowsItsTimeMarker) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1 $dumpportson(\"one.vcd\");\n"
          "    #1;\n");
  EXPECT_NE(content.find("\n#2\n$dumpportson\n"), std::string::npos) << content;
}

TEST_F(DumpportsOffOn, ChangesAfterTheResumeAreDumped) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1 $dumpportson(\"one.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(StatesFor(After(content, "#3"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(DumpportsOffOn, OffOfANamedFileAlreadySuspendedIsIgnored) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
}

TEST_F(DumpportsOffOn, OnOfANamedFileAlreadyDumpingIsIgnored) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportson(\"one.vcd\");\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportson"), 0u) << content;
}

TEST_F(DumpportsOffOn, OnWithNoFilenameWhileDumpingIsIgnored) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportson;\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportson"), 0u) << content;
  EXPECT_EQ(StatesFor(After(content, "#2"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(DumpportsOffOn, OffNamesTheFileThroughAStringVariable) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(sname);\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
}

TEST_F(DumpportsOffOn, OffNamesTheFileThroughAnIntegralVariable) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(iname);\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
}

TEST_F(DumpportsOffOn, OnNamesTheFileThroughAStringVariable) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1 $dumpportson(sname);\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportson"), 1u) << content;
}

TEST_F(DumpportsOffOn, OnNamesTheFileThroughAnIntegralVariable) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1 $dumpportson(iname);\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportson"), 1u) << content;
}

TEST_F(DumpportsOffOn, OffNamingAnotherFileLeavesTheDumpRunning) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"other.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 0u) << content;
  EXPECT_EQ(StatesFor(After(content, "#2"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(DumpportsOffOn, OffNamingAnotherFileThroughAVariableIsIgnored) {
  auto content =
      Run("    sname = \"other.vcd\";\n"
          "    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(sname);\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 0u) << content;
  EXPECT_EQ(StatesFor(After(content, "#2"), PortCode(content, "u", "a")), "U")
      << content;
}

TEST_F(DumpportsOffOn, OnNamingAnotherFileResumesNothing) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"one.vcd\");\n"
          "    #1 $dumpportson(\"other.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportson"), 0u) << content;
  auto off = TextFrom(content, "\n$dumpportsoff\n");
  EXPECT_EQ(StatesFor(TextFrom(off, "$end"), PortCode(content, "u", "a")), "")
      << content;
}

}  // namespace
}  // namespace delta
