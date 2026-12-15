#include <gtest/gtest-spi.h>
#include <gtest/gtest.h>

#include <string>

#include "fixture_extended_vcd_from_source.h"
#include "helpers_text_section.h"
#include "helpers_vcd_mid_run_reader.h"

namespace {

constexpr const char* kPortDump =
    "$scope module t.u $end\n"
    "$var port 1 <0 a $end\n"
    "$upscope $end\n"
    "$enddefinitions $end\n"
    "#0\n"
    "$dumpports\n"
    "pD 6 0 <0\n"
    "$end\n"
    "#10\n"
    "pU 0 6 <0\n";

class PortDumpText : public ExtendedVcdFromSource {
 public:
  using ExtendedVcdFromSource::After;
  using ExtendedVcdFromSource::PortCode;
  using ExtendedVcdFromSource::Section;
};

TEST(TextSection, TextFromKeepsTheMarkerAndWhatFollows) {
  EXPECT_EQ(TextFrom("one two three", "two"), "two three");
}

TEST(TextSection, TextFromFailsTheCaseWithoutTheMarker) {
  EXPECT_NONFATAL_FAILURE(TextFrom("one two", "four"),
                          "no 'four' in:\none two");
}

TEST(TextSection, TextBetweenLeavesBothMarkersOut) {
  EXPECT_EQ(TextBetween("end one two end", "one", "end"), " two ");
}

TEST(TextSection, TextBetweenAdjacentMarkersIsEmpty) {
  EXPECT_EQ(TextBetween("begin end", "begin", " end"), "");
}

TEST(TextSection, TextBetweenFailsTheCaseWithoutTheFirstMarker) {
  EXPECT_NONFATAL_FAILURE(TextBetween("two end", "one", "end"),
                          "no 'one' in:\ntwo end");
}

TEST(TextSection, TextBetweenFailsTheCaseWithoutTheSecondMarkerAfterIt) {
  EXPECT_NONFATAL_FAILURE(TextBetween("end one two", "one", "end"),
                          "no 'end' after 'one' in:\nend one two");
}

TEST(VcdMidRunSnapshotText, TheTextBetweenTheTagsIsGiven) {
  EXPECT_EQ(VcdMidRunSnapshot("A-BEGIN\n#5\n1!\nA-END\n", "A"), "#5\n1!\n");
}

TEST(VcdMidRunSnapshotText, AnOutputWithoutTheTagFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(VcdMidRunSnapshot("A-BEGIN\nA-END\n", "B"),
                          "no 'B-BEGIN\n' in:\nA-BEGIN\nA-END\n");
}

TEST(ExtendedVcdText, AKeywordSectionIsGivenWithItsKeyword) {
  EXPECT_EQ(PortDumpText::Section(kPortDump, "$dumpports"),
            "\n$dumpports\npD 6 0 <0\n");
}

TEST(ExtendedVcdText, AMissingKeywordSectionFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(PortDumpText::Section(kPortDump, "$dumpportsoff"),
                          "no '\n$dumpportsoff\n' in:\n");
}

TEST(ExtendedVcdText, TheTextFromATimeIsGiven) {
  EXPECT_EQ(PortDumpText::After(kPortDump, "#10"), "\n#10\npU 0 6 <0\n");
}

TEST(ExtendedVcdText, ATimeNeverWrittenFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(PortDumpText::After(kPortDump, "#3"),
                          "no '\n#3\n' in:\n");
}

TEST(ExtendedVcdText, ADeclaredPortGivesItsCode) {
  EXPECT_EQ(PortDumpText::PortCode(kPortDump, "u", "a"), "<0");
}

TEST(ExtendedVcdText, APortNotDeclaredInTheScopeFailsTheCase) {
  EXPECT_NONFATAL_FAILURE(PortDumpText::PortCode(kPortDump, "u", "b"),
                          "no port b declared in scope u in:\n");
}

}  // namespace
