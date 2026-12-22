#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "helpers_held_library.h"
#include "helpers_reported_error.h"
#include "parser/precompiled_library.h"
#include "preprocessor/protect_license.h"

using namespace delta;

namespace {

constexpr std::string_view kModel = "module sealed_m;\nendmodule\n";

ProtectLicense Stating(std::string_view feature, uint64_t match) {
  ProtectLicense license;
  license.library = "liblic.so";
  license.entry = "checkout";
  license.feature = std::string(feature);
  license.exit = "checkin";
  license.has_exit = true;
  license.match = match;
  license.has_match = true;
  license.stated = true;
  return license;
}

void HoldLicensed(HeldLibrary& held, std::vector<ProtectLicense> licenses) {
  PrecompiledDirectives directives;
  directives.runtime_licenses = std::move(licenses);
  held.Hold(kModel, "ip", directives);
}

TEST(PrecompiledRuntimeLicense, EachPartComesBack) {
  HeldLibrary held;
  HoldLicensed(held, {Stating("simulate", 0x500000002AULL)});
  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.licenses.size(), 1u);
  const ProtectLicense& read = cells.licenses[0].license;
  EXPECT_EQ(read.library, "liblic.so");
  EXPECT_EQ(read.entry, "checkout");
  EXPECT_EQ(read.feature, "simulate");
  EXPECT_EQ(read.exit, "checkin");
  EXPECT_TRUE(read.has_exit);
  EXPECT_EQ(read.match, 0x500000002AULL);
  EXPECT_TRUE(read.has_match);
  EXPECT_TRUE(read.stated);
}

TEST(PrecompiledRuntimeLicense, AnUnwrittenExitAndMatchStayUnwritten) {
  ProtectLicense license = Stating("simulate", 0);
  license.exit.clear();
  license.has_exit = false;
  license.has_match = false;
  HeldLibrary held;
  HoldLicensed(held, {license});
  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.licenses.size(), 1u);
  EXPECT_FALSE(cells.licenses[0].license.has_exit);
  EXPECT_FALSE(cells.licenses[0].license.has_match);
  EXPECT_EQ(cells.licenses[0].license.match, 0u);
}

TEST(PrecompiledRuntimeLicense, EveryRecordsLicencesComeBackInOrder) {
  HeldLibrary held;
  HoldLicensed(held, {Stating("simulate", 1), Stating("synthesize", 2)});
  HoldLicensed(held, {Stating("emulate", 3)});
  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.licenses.size(), 3u);
  EXPECT_EQ(cells.licenses[0].license.feature, "simulate");
  EXPECT_EQ(cells.licenses[1].license.feature, "synthesize");
  EXPECT_EQ(cells.licenses[2].license.feature, "emulate");
}

TEST(PrecompiledRuntimeLicense, AModelStatingNoneHasNone) {
  HeldLibrary held;
  HoldLicensed(held, {});
  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  EXPECT_TRUE(cells.licenses.empty());
}

TEST(PrecompiledRuntimeLicense, TheCellsBesideTheLicencesStillLoad) {
  HeldLibrary held;
  HoldLicensed(held, {Stating("simulate", 42)});
  HoldLicensed(held, {Stating("emulate", 7)});
  HeldCells cells;
  ASSERT_TRUE(cells.Load(held));
  ASSERT_EQ(cells.target.modules.size(), 1u);
  EXPECT_EQ(cells.target.modules[0]->name, "sealed_m");
}

TEST(PrecompiledRuntimeLicense, ABindHoldsTheLicencesOfEveryLibraryItLoads) {
  HeldLibrary first;
  HoldLicensed(first, {Stating("simulate", 1)});
  HeldLibrary second;
  HoldLicensed(second, {Stating("emulate", 2)});
  HeldBind h;
  ASSERT_TRUE(h.Load(first));
  ASSERT_TRUE(h.Load(second));
  ASSERT_EQ(h.binder.RuntimeLicenses().size(), 2u);
  EXPECT_EQ(h.binder.RuntimeLicenses()[0].license.feature, "simulate");
  EXPECT_EQ(h.binder.RuntimeLicenses()[1].license.feature, "emulate");
}

TEST(PrecompiledRuntimeLicense, ALibraryCutPastALicensedRecordStopsTheBind) {
  HeldLibrary held;
  HoldLicensed(held, {Stating("simulate", 42)});
  HoldLicensed(held, {Stating("emulate", 7)});
  const std::string kWhole = held.Bytes();
  HeldBind h;
  EXPECT_FALSE(h.Load(kWhole.substr(0, kWhole.size() - 3)));
  EXPECT_TRUE(ReportedError(h.diag.Diagnostics(),
                            "no cells read from library 'held.dpl'", 0, ""));
}

}  // namespace
