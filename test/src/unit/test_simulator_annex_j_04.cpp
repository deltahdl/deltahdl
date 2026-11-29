#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "driver/cli_options.h"
#include "helpers_command_line.h"
#include "simulator/foreign_code.h"

using namespace delta;

namespace {

TEST(ForeignCodeObjectInclusion, EachMethodHasItsSwitchAndEitherMayRepeat) {
  EXPECT_EQ(ForeignCodeLibListSwitch(), "-sv_liblist");
  EXPECT_EQ(ForeignCodeLibSwitch(), "-sv_lib");
  EXPECT_EQ(
      ForeignCodeSwitchOf(ForeignCodeSpecificationMethod::kBootstrapFileEntry),
      "-sv_liblist");
  EXPECT_EQ(ForeignCodeSwitchOf(ForeignCodeSpecificationMethod::kLibSwitch),
            "-sv_lib");
  EXPECT_TRUE(ForeignCodeSwitchMayRepeat("-sv_liblist"));
  EXPECT_TRUE(ForeignCodeSwitchMayRepeat("-sv_lib"));
}

TEST(ForeignCodeObjectInclusion, BothMethodsAreConcurrentAndMayBeMixed) {
  EXPECT_TRUE(ForeignCodeMethodsAreAvailableConcurrently());
  EXPECT_TRUE(ForeignCodeMethodsMayBeMixed());
}

TEST(ForeignCodeObjectInclusion, TheApplicationAppendsThePlatformExtension) {
  const std::string kExtension(ForeignCodeSharedLibraryExtension());
  ASSERT_FALSE(kExtension.empty());
  EXPECT_EQ(kExtension.front(), '.');
#if defined(__linux__)
  EXPECT_EQ(kExtension, ".so");
#endif
  EXPECT_EQ(ForeignCodeSharedLibraryFileName("myclibs/lib1"),
            "myclibs/lib1" + kExtension);
  EXPECT_EQ(ForeignCodeResponsibleFor(ForeignCodeDuty::kIdentifyTheExtension),
            ForeignCodeParty::kApplication);
  EXPECT_EQ(ForeignCodeResponsibleFor(ForeignCodeDuty::kAppendTheExtension),
            ForeignCodeParty::kApplication);
}

TEST(ForeignCodeObjectInclusion, TheProviderAnswersForTheObjectsContents) {
  EXPECT_EQ(
      ForeignCodeResponsibleFor(ForeignCodeDuty::kResolveExternalReferences),
      ForeignCodeParty::kProvider);
  EXPECT_EQ(ForeignCodeResponsibleFor(
                ForeignCodeDuty::kAvoidInterferenceWithOtherSoftware),
            ForeignCodeParty::kProvider);
  EXPECT_EQ(
      ForeignCodeResponsibleFor(ForeignCodeDuty::kSelectTheSoftwareVersion),
      ForeignCodeParty::kProvider);
  EXPECT_EQ(ForeignCodeLoadRequired(),
            ForeignCodeLoadScope::kReferencedObjectCodeOnly);
}

TEST(ForeignCodeObjectInclusion, TheDriverTakesSvLibAndSvLiblistAsProcessed) {
  CliOptions opts;
  EXPECT_TRUE(ParseCommandLine(
      {"-sv_lib", "early/lib", "-sv_root", "/ip", "-sv_lib", "late/lib",
       "-sv_liblist", "/abs/boot.txt", "-sv_liblist", "proj/boot", "top.sv"},
      opts));
  const std::string kCwd = ForeignCodeLocator().Root();
  ASSERT_EQ(opts.sv_libs.size(), 2u);
  EXPECT_EQ(opts.sv_libs[0], kCwd + "/early/lib");
  EXPECT_EQ(opts.sv_libs[1], "/ip/late/lib");
  ASSERT_EQ(opts.sv_liblists.size(), 2u);
  EXPECT_EQ(opts.sv_liblists[0].path, "/abs/boot.txt");
  EXPECT_EQ(opts.sv_liblists[1].path, "/ip/proj/boot");
  EXPECT_EQ(opts.source_files, std::vector<std::string>{"top.sv"});
}

TEST(ForeignCodeObjectInclusion, ASwitchWithoutItsValueIsRefused) {
  CliOptions lib;
  EXPECT_FALSE(ParseCommandLine({"top.sv", "-sv_lib"}, lib));
  EXPECT_TRUE(lib.rejected_argument);
  EXPECT_TRUE(lib.sv_libs.empty());
  CliOptions list;
  EXPECT_FALSE(ParseCommandLine({"top.sv", "-sv_liblist"}, list));
  EXPECT_TRUE(list.rejected_argument);
  EXPECT_TRUE(list.sv_liblists.empty());
}

}  // namespace
