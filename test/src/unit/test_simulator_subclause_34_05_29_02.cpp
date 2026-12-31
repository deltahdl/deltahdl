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
#include "simulator/shared_library.h"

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

struct LicenseCalls {
  std::vector<std::string> loaded;
  std::vector<std::string> features;
  int released = 0;
};

LicenseCalls& Calls() {
  static LicenseCalls calls;
  return calls;
}

int CheckOut(const char* feature) {
  Calls().features.emplace_back(feature);
  return std::string_view(feature) == "open" ? 42 : 5;
}

void CheckIn() { ++Calls().released; }

LicenseLibraryLoader LoaderInMemory() {
  Calls() = LicenseCalls();
  LicenseLibraryLoader loader;
  loader.load = [](const std::string& file) {
    Calls().loaded.push_back(file);
    SharedLibraryLoad load;
    if (file == "liblic.so") {
      load.handle = &Calls();
    } else {
      load.error = file + " holds no library";
    }
    return load;
  };
  loader.symbol = [](void* handle, const std::string& name) {
    EXPECT_EQ(handle, &Calls());
    void* found = nullptr;
    if (name == "checkout") found = reinterpret_cast<void*>(&CheckOut);
    if (name == "checkin") found = reinterpret_cast<void*>(&CheckIn);
    return found;
  };
  return loader;
}

ProtectLicense LicenseFor(std::string_view feature, std::string_view exit) {
  ProtectLicense license;
  license.library = "liblic.so";
  license.entry = "checkout";
  license.feature = std::string(feature);
  license.exit = std::string(exit);
  license.has_exit = !exit.empty();
  license.match = 42;
  license.has_match = true;
  license.stated = true;
  return license;
}

TEST(ProtectLicenseEntryCall, TheNamedLibrarysFunctionIsGivenTheFeature) {
  ProtectLicenseLibraries libraries(LoaderInMemory());
  ProtectLicenseAnswer granted = libraries.Ask(LicenseFor("open", ""));
  EXPECT_TRUE(granted.called);
  EXPECT_EQ(granted.returned, 42);
  ProtectLicenseAnswer refused = libraries.Ask(LicenseFor("run", ""));
  EXPECT_TRUE(refused.called);
  EXPECT_EQ(refused.returned, 5);
  EXPECT_EQ(Calls().loaded,
            (std::vector<std::string>{"liblic.so", "liblic.so"}));
  EXPECT_EQ(Calls().features, (std::vector<std::string>{"open", "run"}));
}

TEST(ProtectLicenseEntryCall, ALibraryThatDoesNotLoadGivesNoAnswer) {
  ProtectLicenseLibraries libraries(LoaderInMemory());
  ProtectLicense license = LicenseFor("open", "checkin");
  license.library = "other.so";
  ProtectLicenseAnswer answer = libraries.Ask(license);
  EXPECT_FALSE(answer.called);
  EXPECT_EQ(answer.why_not_called, "other.so holds no library");
  EXPECT_TRUE(Calls().features.empty());
}

TEST(ProtectLicenseEntryCall, AnEntryTheLibraryDoesNotDefineGivesNoAnswer) {
  ProtectLicenseLibraries libraries(LoaderInMemory());
  ProtectLicense license = LicenseFor("open", "");
  license.entry = "check_out";
  ProtectLicenseAnswer answer = libraries.Ask(license);
  EXPECT_FALSE(answer.called);
  EXPECT_EQ(answer.why_not_called,
            "the library defines no function of that name");
}

TEST(ProtectLicenseExitCall, ItComesOnceForEachLicenceWhenTheToolEnds) {
  {
    ProtectLicenseLibraries libraries(LoaderInMemory());
    libraries.Ask(LicenseFor("open", "checkin"));
    libraries.Ask(LicenseFor("run", "checkin"));
    libraries.Ask(LicenseFor("open", ""));
    EXPECT_EQ(Calls().released, 0);
    libraries.Release();
    EXPECT_EQ(Calls().released, 2);
  }
  EXPECT_EQ(Calls().released, 2);
}

TEST(ProtectLicenseExitCall, TheEntryIsAskedThoughTheExitIsNotDefined) {
  {
    ProtectLicenseLibraries libraries(LoaderInMemory());
    ProtectLicenseAnswer answer = libraries.Ask(LicenseFor("open", "check_in"));
    EXPECT_TRUE(answer.called);
    EXPECT_EQ(answer.returned, 42);
  }
  EXPECT_EQ(Calls().released, 0);
}

TEST(ProtectLicenseEntryCall, WhatItReturnsDecidesWhetherTheModelRuns) {
  ProtectLicenseLibraries libraries(LoaderInMemory());
  RuntimeAsking licensed;
  licensed.Met("open", 2);
  EXPECT_TRUE(RuntimeLicensesGranted(licensed.licenses, libraries.Asker(),
                                     licensed.diag));
  RuntimeAsking refused;
  refused.Met("run", 3);
  EXPECT_FALSE(RuntimeLicensesGranted(refused.licenses, libraries.Asker(),
                                      refused.diag));
  EXPECT_TRUE(ReportedError(refused.diag.Diagnostics(),
                            "returned 5 for feature \"run\", not the match "
                            "value 42",
                            3, "34.5.29.2"));
}

}  // namespace
