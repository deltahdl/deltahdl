#include <gtest/gtest.h>

#include <initializer_list>
#include <string>
#include <vector>

#include "fixture_vpi_run.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

constexpr const char* kThreePorts =
    "module sub(input a, output b, inout c); endmodule\n"
    "module top; wire x, y, z; sub u(x, y, z); endmodule\n";

class ScanOfARun : public VpiDesignRun {
 protected:
  static std::string NameOf(vpiHandle obj) {
    const char* name = vpi_get_str(vpiName, obj);
    return name == nullptr ? "" : name;
  }

  static std::vector<std::string> PortNamesOfU() {
    std::vector<std::string> names;
    vpiHandle iter = vpi_iterate(vpiPort, By("top.u"));
    if (iter == nullptr) return names;
    while (vpiHandle port = vpi_scan(iter)) names.push_back(NameOf(port));
    return names;
  }

  static std::vector<std::string> AllPorts() { return {"a", "b", "c"}; }

  static PLI_INT32 ErrorLevel() {
    s_vpi_error_info info = {};
    return vpi_chk_error(&info);
  }
};

TEST_F(ScanOfARun, ScanReturnsObjectsDirectedByIterator) {
  Run(kThreePorts);
  vpiHandle iter = vpi_iterate(vpiPort, By("top.u"));
  ASSERT_NE(iter, nullptr);
  std::vector<std::string> names;
  while (vpiHandle obj = vpi_scan(iter)) {
    EXPECT_EQ(vpi_get(vpiType, obj), vpiPort);
    names.push_back(NameOf(obj));
  }
  EXPECT_EQ(names, AllPorts());
}

TEST_F(ScanOfARun, ScanReturnsNullWhenExhausted) {
  Run("module sub(input a); endmodule\n"
      "module top; wire x; sub u(x); endmodule\n");
  vpiHandle iter = vpi_iterate(vpiPort, By("top.u"));
  ASSERT_NE(iter, nullptr);
  ASSERT_NE(vpi_scan(iter), nullptr);
  EXPECT_EQ(vpi_scan(iter), nullptr);
}

TEST_F(ScanOfARun, ScanNullIteratorReturnsNull) {
  EXPECT_EQ(vpi_scan(nullptr), nullptr);
}

TEST_F(ScanOfARun, FreshIteratorScansIndependently) {
  Run(kThreePorts);
  EXPECT_EQ(PortNamesOfU(), AllPorts());
  EXPECT_EQ(PortNamesOfU(), AllPorts());
}

TEST_F(ScanOfARun, ScanRefusesAHandleThatIsNotAnIterator) {
  Run(kThreePorts);
  vpiHandle u = By("top.u");
  ASSERT_NE(u, nullptr);
  EXPECT_EQ(vpi_scan(u), nullptr);
  const PLI_INT32 kRefused = ErrorLevel();
  EXPECT_EQ(kRefused, vpiError);
  vpiHandle iter = vpi_iterate(vpiPort, u);
  ASSERT_NE(iter, nullptr);
  EXPECT_NE(vpi_scan(iter), nullptr);
  const PLI_INT32 kScanned = ErrorLevel();
  EXPECT_EQ(kScanned, 0);
  EXPECT_EQ(vpi_release_handle(iter), 1);
}

TEST_F(ScanOfARun, ARefusedScanLeavesTheObjectInPlace) {
  Run(kThreePorts);
  vpiHandle u = By("top.u");
  ASSERT_NE(u, nullptr);
  EXPECT_EQ(vpi_scan(u), nullptr);
  EXPECT_EQ(vpi_scan(u), nullptr);
  EXPECT_EQ(vpi_scan(u), nullptr);
  EXPECT_EQ(vpi_get(vpiType, u), vpiModule);
  EXPECT_EQ(PortNamesOfU(), AllPorts());
}

TEST_F(ScanOfARun, TwoLiveIteratorsScannedInTurnEachKeepTheirOwnPlace) {
  Run(kThreePorts);
  vpiHandle first = vpi_iterate(vpiPort, By("top.u"));
  vpiHandle second = vpi_iterate(vpiPort, By("top.u"));
  ASSERT_NE(first, nullptr);
  ASSERT_NE(second, nullptr);
  for (const char* name : {"a", "b", "c"}) {
    vpiHandle from_first = vpi_scan(first);
    vpiHandle from_second = vpi_scan(second);
    ASSERT_NE(from_first, nullptr) << name;
    ASSERT_NE(from_second, nullptr) << name;
    EXPECT_EQ(NameOf(from_first), name);
    EXPECT_EQ(NameOf(from_second), name);
  }
  EXPECT_EQ(vpi_scan(first), nullptr);
  EXPECT_EQ(vpi_scan(second), nullptr);
}

}  // namespace
}  // namespace delta
