#include <gtest/gtest.h>

#include <vector>

#include "common/types.h"
#include "fixture_port_net_vcd.h"
#include "parser/ast_type.h"

using namespace delta;

namespace {

struct EndConflict {
  const char* name;
  PortDriver input;
  PortDriver output;
  const char* record;
};

TEST(VcdPortConflicts, EndsAtOneValueResolveByTheirStrengthRanges) {
  const std::vector<EndConflict> kConflicts = {
      {"strong and strong at 0", {"0", ""}, {"0", "u."}, "060"},
      {"strong and pull at 0", {"0", ""}, {"0", "u.", Strength::kPull}, "060"},
      {"pull and supply at 1",
       {"1", "", Strength::kPull},
       {"1", "u.", Strength::kSupply},
       "107"},
      {"weak and weak at 1",
       {"1", "", Strength::kWeak},
       {"1", "u.", Strength::kWeak},
       "103"},
      {"strong over weak at 0", {"0", ""}, {"0", "u.", Strength::kWeak}, "d60"},
      {"pull over large at 1",
       {"1", "", Strength::kPull},
       {"1", "u.", Strength::kLarge},
       "u05"},
      {"weak under pull at 0",
       {"0", "", Strength::kWeak},
       {"0", "u.", Strength::kPull},
       "l50"},
      {"weak under strong at 1",
       {"1", "", Strength::kWeak},
       {"1", "u."},
       "h06"},
  };
  for (const EndConflict& ends : kConflicts) {
    EXPECT_EQ(PortRecord(Direction::kInout, {ends.input, ends.output}),
              ends.record)
        << ends.name;
  }
}

TEST(VcdPortConflicts, ADriverWithNoStrengthOfItsOwnIsStrong) {
  PortNetVcd port;
  port.Drive(port.net, {"0", "u.", Strength::kWeak});
  port.Drive(port.net, {"0", ""});
  port.net.driver_strengths.pop_back();
  port.net.driver_origins.pop_back();
  EXPECT_EQ(port.RecordOfNet(Direction::kInout), "d60");
}

TEST(VcdPortConflicts, AnUndrivenPortHasNoStrength) {
  EXPECT_EQ(PortRecord(Direction::kOutput, {{"z", "u."}}), "T00");
}

}  // namespace
