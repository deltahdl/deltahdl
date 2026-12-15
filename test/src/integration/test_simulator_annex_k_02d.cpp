#include <gtest/gtest.h>

#include <algorithm>
#include <cctype>
#include <set>
#include <sstream>
#include <string>

#include "helpers_c_compiler.h"
#include "helpers_temp_file.h"

namespace delta {
namespace {

std::set<std::string> NamesNumberedInTheBaseFilesRange() {
  std::set<std::string> names;
  std::istringstream header(
      SlurpFile((RepositoryRoot() / "src/simulator/sv_vpi_user.h").string()));
  std::string line;
  while (std::getline(header, line)) {
    std::istringstream words(line);
    std::string directive;
    std::string name;
    std::string number;
    words >> directive >> name >> number;
    if (directive != "#define" || number.empty()) continue;
    if (!std::all_of(number.begin(), number.end(),
                     [](unsigned char c) { return std::isdigit(c); })) {
      continue;
    }
    int value = std::stoi(number);
    if (value >= 1 && value <= 299) names.insert(name);
  }
  return names;
}

TEST(VpiReservedConstants, OnlyTheReturnValuesOfTheSvFileFallInTheBaseRange) {
  EXPECT_EQ(NamesNumberedInTheBaseFilesRange(),
            (std::set<std::string>{"vpiJoinNone",
                                   "vpiJoinAny",
                                   "vpiForkJoinAcc",
                                   "vpiExternAcc",
                                   "vpiDPIExportAcc",
                                   "vpiDPIImportAcc",
                                   "vpiStaticArray",
                                   "vpiDynamicArray",
                                   "vpiAssocArray",
                                   "vpiQueueArray",
                                   "vpiNotRand",
                                   "vpiRand",
                                   "vpiRandC",
                                   "vpiInterfacePort",
                                   "vpiModportPort",
                                   "vpiPublicVis",
                                   "vpiProtectedVis",
                                   "vpiLocalVis",
                                   "vpiOneStepConst",
                                   "vpiUnboundedConst",
                                   "vpiNullConst",
                                   "vpiAlwaysComb",
                                   "vpiAlwaysFF",
                                   "vpiAlwaysLatch",
                                   "vpiEqualDist",
                                   "vpiDivDist",
                                   "vpiRef",
                                   "vpiMailboxClass",
                                   "vpiSemaphoreClass",
                                   "vpiUserDefinedClass",
                                   "vpiProcessClass",
                                   "vpiUniqueQualifier",
                                   "vpiPriorityQualifier",
                                   "vpiTaggedQualifier",
                                   "vpiRandQualifier",
                                   "vpiInsideQualifier",
                                   "vpiMode1364v1995",
                                   "vpiMode1364v2001",
                                   "vpiMode1364v2005",
                                   "vpiMode1800v2005",
                                   "vpiMode1800v2009",
                                   "vpiAutomaticScheme",
                                   "vpiDynamicScheme",
                                   "vpiOtherScheme",
                                   "vpiDPI",
                                   "vpiDPIC",
                                   "vpiImplyOp",
                                   "vpiNonOverlapImplyOp",
                                   "vpiOverlapImplyOp",
                                   "vpiAcceptOnOp",
                                   "vpiRejectOnOp",
                                   "vpiSyncAcceptOnOp",
                                   "vpiSyncRejectOnOp",
                                   "vpiOverlapFollowedByOp",
                                   "vpiNonOverlapFollowedByOp",
                                   "vpiNexttimeOp",
                                   "vpiAlwaysOp",
                                   "vpiEventuallyOp",
                                   "vpiUntilOp",
                                   "vpiUntilWithOp",
                                   "vpiUnaryCycleDelayOp",
                                   "vpiCycleDelayOp",
                                   "vpiIntersectOp",
                                   "vpiFirstMatchOp",
                                   "vpiThroughoutOp",
                                   "vpiWithinOp",
                                   "vpiRepeatOp",
                                   "vpiConsecutiveRepeatOp",
                                   "vpiGotoRepeatOp",
                                   "vpiPostIncOp",
                                   "vpiPreIncOp",
                                   "vpiPostDecOp",
                                   "vpiPreDecOp",
                                   "vpiMatchOp",
                                   "vpiCastOp",
                                   "vpiIffOp",
                                   "vpiWildEqOp",
                                   "vpiWildNeqOp",
                                   "vpiStreamLROp",
                                   "vpiStreamRLOp",
                                   "vpiMatchedOp",
                                   "vpiTriggeredOp",
                                   "vpiAssignmentPatternOp",
                                   "vpiMultiAssignmentPatternOp",
                                   "vpiIfOp",
                                   "vpiIfElseOp",
                                   "vpiCompAndOp",
                                   "vpiCompOrOp",
                                   "vpiImpliesOp",
                                   "vpiInsideOp",
                                   "vpiTypeOp",
                                   "vpiAssignmentOp",
                                   "vpiOtherFunc",
                                   "vpiValidUnknown"}));
}

}  // namespace
}  // namespace delta
