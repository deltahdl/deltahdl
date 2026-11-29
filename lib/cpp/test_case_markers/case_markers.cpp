#include <gtest/gtest.h>
#include <unistd.h>

#include <string>

namespace {

void WriteMarker(const std::string& event, const testing::TestInfo& info) {
  const std::string kText = "deltahdl-case-" + event + " " +
                            info.test_suite_name() + "." + info.name() + "\n";
  const auto kWritten = ::write(-1, kText.data(), kText.size());
  static_cast<void>(kWritten);
}

class CaseMarkers : public testing::EmptyTestEventListener {
 public:
  void OnTestStart(const testing::TestInfo& info) override {
    WriteMarker("start", info);
  }

  void OnTestEnd(const testing::TestInfo& info) override {
    WriteMarker("end", info);
  }
};

struct CaseMarkersRegistration {
  CaseMarkersRegistration() {
    testing::UnitTest::GetInstance()->listeners().Append(new CaseMarkers);
  }
};

const CaseMarkersRegistration kCaseMarkersRegistration;

}  // namespace
