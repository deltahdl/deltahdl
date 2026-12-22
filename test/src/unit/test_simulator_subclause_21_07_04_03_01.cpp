#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_port_net_vcd.h"
#include "parser/ast_type.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

struct PortStateCase {
  const char* name;
  std::vector<PortDriver> drivers;
  char state;
};

void ExpectStates(Direction direction,
                  const std::vector<PortStateCase>& cases) {
  for (const PortStateCase& entry : cases) {
    EXPECT_EQ(PortRecord(direction, entry.drivers).substr(0, 1),
              std::string(1, entry.state))
        << entry.name;
  }
}

TEST(VcdPortStateCharacters, AnInputPortTakesTheTestFixturesCharacters) {
  ExpectStates(Direction::kInput,
               {{"low", {{"0", ""}}, 'D'},
                {"high", {{"1", ""}}, 'U'},
                {"unknown", {{"x", ""}}, 'N'},
                {"three-state", {{"z", ""}}, 'Z'},
                {"low from two drivers", {{"0", ""}, {"0", ""}}, 'd'},
                {"high from two drivers", {{"1", ""}, {"1", ""}}, 'u'}});
}

TEST(VcdPortStateCharacters, AnOutputPortTakesTheDevicesCharacters) {
  ExpectStates(Direction::kOutput,
               {{"low", {{"0", "u."}}, 'L'},
                {"high", {{"1", "u."}}, 'H'},
                {"unknown", {{"x", "u."}}, 'X'},
                {"three-state", {{"z", "u."}}, 'T'},
                {"low from two drivers", {{"0", "u."}, {"0", "u."}}, 'l'},
                {"high from two drivers", {{"1", "u."}, {"1", "u."}}, 'h'}});
}

TEST(VcdPortStateCharacters, AnInoutPortDrivenAtBothEndsHasNoKnownDirection) {
  ExpectStates(
      Direction::kInout,
      {{"both low", {{"0", ""}, {"0", "u."}}, '0'},
       {"both high", {{"1", ""}, {"1", "u."}}, '1'},
       {"both unknown", {{"x", ""}, {"x", "u."}}, '?'},
       {"input 0 and output 1", {{"0", ""}, {"1", "u."}}, 'A'},
       {"input 0 and output x", {{"0", ""}, {"x", "u."}}, 'a'},
       {"input 1 and output 0", {{"1", ""}, {"0", "u."}}, 'B'},
       {"input 1 and output x", {{"1", ""}, {"x", "u."}}, 'b'},
       {"input x and output 0", {{"x", ""}, {"0", "u."}}, 'C'},
       {"input x and output 1", {{"x", ""}, {"1", "u."}}, 'c'},
       {"input x from two drivers", {{"0", ""}, {"1", ""}, {"0", "u."}}, 'C'},
       {"both three-stated", {{"z", ""}, {"z", "u."}}, 'f'},
       {"both unconnected", {}, 'F'}});
}

TEST(VcdPortStateCharacters, AnInoutPortDrivenFromOutsideAloneIsAnInput) {
  ExpectStates(
      Direction::kInout,
      {{"low", {{"0", ""}, {"z", "u."}}, 'D'},
       {"high", {{"1", ""}, {"z", "u."}}, 'U'},
       {"unknown", {{"x", ""}, {"z", "u."}}, 'N'},
       {"low with nothing inside", {{"0", ""}}, 'D'},
       {"low from two drivers", {{"0", ""}, {"0", ""}, {"z", "u."}}, 'd'},
       {"high from two drivers", {{"1", ""}, {"1", ""}, {"z", "u."}}, 'u'}});
}

TEST(VcdPortStateCharacters, AnInoutPortDrivenFromInsideAloneIsAnOutput) {
  ExpectStates(
      Direction::kInout,
      {{"low", {{"z", ""}, {"0", "u."}}, 'L'},
       {"high", {{"z", ""}, {"1", "u."}}, 'H'},
       {"unknown", {{"z", ""}, {"x", "u."}}, 'X'},
       {"high with nothing outside", {{"1", "u."}}, 'H'},
       {"low from two drivers", {{"z", ""}, {"0", "u."}, {"0", "u."}}, 'l'},
       {"high from two drivers", {{"z", ""}, {"1", "u."}, {"1", "u."}}, 'h'}});
}

TEST(VcdPortStateCharacters, EachBitOfAPortTakesItsOwnCharacter) {
  EXPECT_EQ(PortRecord(Direction::kOutput, {{"10xz", "u."}}).substr(0, 4),
            "HLXT");
  EXPECT_EQ(PortRecord(Direction::kInout, {{"10z1", ""}, {"1z01", "u."}})
                .substr(0, 4),
            "1DL1");
}

TEST(VcdPortStateCharacters, AnInputCountsTheDriversOfTheNetItIsConnectedTo) {
  const std::string kOnes(64, '1');
  const std::string kPadded = "0" + kOnes;
  PortNetVcd port;
  port.Drive(port.net, {kPadded, ""});
  port.Drive(port.source, {kOnes, ""});
  port.Drive(port.source, {kOnes, ""});
  EXPECT_EQ(port.RecordOfNet(Direction::kInput).substr(0, 65),
            "D" + std::string(64, 'u'));
}

TEST(VcdPortStateCharacters, APortWithNoNetTakesItsVariablesValue) {
  PortNetVcd output;
  VcdSignalSpec port;
  port.name = "u.p";
  port.var = output.Holding("1");
  port.direction = Direction::kOutput;
  EXPECT_EQ(output.Record(port).substr(0, 1), "H");
  PortNetVcd inout;
  port.var = inout.Holding("x");
  port.direction = Direction::kInout;
  EXPECT_EQ(inout.Record(port).substr(0, 1), "?");
}

}  // namespace
