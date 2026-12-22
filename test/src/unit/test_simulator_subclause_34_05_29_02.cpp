#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "driver/protect_license_libraries.h"
#include "fixture_diagnosed.h"
#include "helpers_reported_error.h"
#include "preprocessor/protect_license.h"

using namespace delta;

namespace {

struct RuntimeAsking {
  SourceManager mgr;
  GuardedDiagEngine diag{mgr};
  uint32_t file_id = mgr.AddFile("<recovered>", "\n\n\n\n");
  std::vector<ProtectRuntimeLicense> licenses;
  std::vector<std::string> asked;

  void Met(std::string_view feature, uint32_t line) {
    ProtectLicense license;
    license.library = "liblic.so";
    license.entry = "checkout";
    license.feature = std::string(feature);
    license.match = 42;
    license.has_match = true;
    license.stated = true;
    licenses.push_back({license, SourceLoc{file_id, line, 1}});
  }

  bool Granted() {
    return RuntimeLicensesGranted(
        licenses,
        [this](const ProtectLicense& license) {
          asked.push_back(license.feature);
          ProtectLicenseAnswer answer;
          answer.called = license.feature != "unreachable";
          answer.returned = license.feature == "open" ? 42 : 5;
          answer.why_not_called = answer.called ? "" : "no such library";
          return answer;
        },
        diag);
  }
};

TEST(ProtectRuntimeLicenseAnswer, AModelStatingNoLicenceMayRun) {
  RuntimeAsking asking;
  EXPECT_TRUE(asking.Granted());
  EXPECT_TRUE(asking.asked.empty());
}

TEST(ProtectRuntimeLicenseAnswer, TheMatchValueLetsExecutionBegin) {
  RuntimeAsking asking;
  asking.Met("open", 2);
  EXPECT_TRUE(asking.Granted());
  EXPECT_EQ(asking.asked, std::vector<std::string>{"open"});
}

TEST(ProtectRuntimeLicenseAnswer, AnotherValueIsReportedAndTheRestAreAsked) {
  RuntimeAsking asking;
  asking.Met("run", 2);
  asking.Met("open", 3);
  EXPECT_FALSE(asking.Granted());
  EXPECT_EQ(asking.asked, (std::vector<std::string>{"run", "open"}));
  EXPECT_TRUE(ReportedError(
      asking.diag.Diagnostics(),
      "protect pragma runtime_license entry function \"checkout\" in "
      "\"liblic.so\" returned 5 for feature \"run\", not the match value 42, "
      "so this tool is not licensed to execute the model",
      2, "34.5.29.2"));
}

TEST(ProtectRuntimeLicenseAnswer, AnEntryFunctionNeverCalledGrantsNothing) {
  RuntimeAsking asking;
  asking.Met("unreachable", 4);
  EXPECT_FALSE(asking.Granted());
  EXPECT_TRUE(ReportedError(
      asking.diag.Diagnostics(),
      "protect pragma runtime_license entry function \"checkout\" in "
      "\"liblic.so\" was not called for feature \"unreachable\": no such "
      "library, so this tool is not licensed to execute the model",
      4, "34.5.29.2"));
}

}  // namespace
