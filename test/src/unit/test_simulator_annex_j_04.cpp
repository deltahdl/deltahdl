#include <gtest/gtest.h>

#include <optional>
#include <string>
#include <vector>

#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "fixture_diagnosed.h"
#include "helpers_command_line.h"
#include "helpers_reported_error.h"
#include "simulator/foreign_code.h"

using namespace delta;

namespace {

TEST(ForeignCodeObjectInclusion, EachMethodHasItsSwitch) {
  EXPECT_EQ(ForeignCodeLibListSwitch(), "-sv_liblist");
  EXPECT_EQ(ForeignCodeLibSwitch(), "-sv_lib");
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

TEST(ForeignCodeObjectInclusion, ALibraryGivenBothWaysIsLoadedOnceByItsEntry) {
  const std::vector<ForeignCodeLibrary> kOrder =
      ForeignCodeLoadOrder({"/ip/a"}, {"/ip/a"});
  ASSERT_EQ(kOrder.size(), 1u);
  EXPECT_EQ(kOrder[0].path, "/ip/a");
  EXPECT_EQ(kOrder[0].method,
            ForeignCodeSpecificationMethod::kBootstrapFileEntry);
}

std::optional<std::string> NothingIsThere(const std::string& file) {
  return "is not there: " + file;
}

TEST(ForeignCodeObjectInclusion, AFileThatIsNotLoadedIsReportedByItsMethod) {
  const std::string kFile = ForeignCodeSharedLibraryFileName("/ip/a");
  SourceManager mgr;
  GuardedDiagEngine entry(mgr);
  EXPECT_FALSE(
      ForeignCodeLoadLibraries({"/ip/a"}, {"/ip/a"}, entry, NothingIsThere));
  EXPECT_EQ(entry.Diagnostics().size(), 1U);
  EXPECT_TRUE(ReportedError(entry.Diagnostics(),
                            "object code file '/ip/a', named by a bootstrap "
                            "entry, is not there: " +
                                kFile,
                            0, "J.4"));
  GuardedDiagEngine by_switch(mgr);
  EXPECT_FALSE(
      ForeignCodeLoadLibraries({}, {"/ip/a"}, by_switch, NothingIsThere));
  EXPECT_EQ(by_switch.Diagnostics().size(), 1U);
  EXPECT_TRUE(ReportedError(by_switch.Diagnostics(),
                            "object code file '/ip/a', named by -sv_lib, is "
                            "not there: " +
                                kFile,
                            0, "J.4"));
}

TEST(ForeignCodeObjectInclusion, AFileThatIsLoadedIsAskedForOnceUnreported) {
  std::vector<std::string> asked;
  SourceManager mgr;
  GuardedDiagEngine diag(mgr);
  EXPECT_TRUE(ForeignCodeLoadLibraries(
      {"/ip/a", "/ip/a"}, {"/ip/a"}, diag,
      [&asked](const std::string& file) -> std::optional<std::string> {
        asked.push_back(file);
        return std::nullopt;
      }));
  EXPECT_TRUE(diag.Diagnostics().empty());
  EXPECT_EQ(asked, std::vector<std::string>{
                       ForeignCodeSharedLibraryFileName("/ip/a")});
}

}  // namespace
