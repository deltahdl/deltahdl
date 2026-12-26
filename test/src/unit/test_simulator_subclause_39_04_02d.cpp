#include <gtest/gtest.h>

#include <cstddef>
#include <map>
#include <ostream>
#include <string>
#include <vector>

#include "helpers_assertion_run.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

struct Told {
  int step = 0;
  std::vector<std::string> matched;
  std::string failed;
  bool operator==(const Told&) const = default;
};

void PrintTo(const Told& told, std::ostream* out) {
  *out << told.step << " matched";
  for (const std::string& expr : told.matched) *out << " [" << expr << "]";
  *out << " failed at [" << told.failed << "]";
}

std::map<std::string, Told>& ToldByAssertion() {
  static std::map<std::string, Told> told;
  return told;
}

Told& ToldOf(vpiHandle assertion) {
  return ToldByAssertion()[vpi_get_str(vpiFullName, assertion)];
}

std::string Written(vpiHandle expr) {
  const char* text =
      expr != nullptr ? vpi_get_str(vpiDecompile, expr) : nullptr;
  return text != nullptr ? text : "";
}

PLI_INT32 RecordStep(PLI_INT32 reason, p_vpi_time, vpiHandle assertion,
                     p_vpi_attempt_info info, PLI_BYTE8*) {
  Told& told = ToldOf(assertion);
  told.step = reason;
  told.matched.clear();
  const s_vpi_assertion_step_info& step = *info->detail.step;
  for (PLI_INT32 i = 0; i < step.matched_expression_count; ++i) {
    told.matched.push_back(Written(step.matched_exprs[i]));
  }
  return 0;
}

PLI_INT32 RecordFailure(PLI_INT32, p_vpi_time, vpiHandle assertion,
                        p_vpi_attempt_info info, PLI_BYTE8*) {
  if (AssertionTicks(info->attemptStartTime) == 5) {
    ToldOf(assertion).failed = Written(info->detail.failExpr);
  }
  return 0;
}

std::string NameOf(size_t index) { return "a" + std::to_string(index); }

void WatchTheFirstAttemptOf(const std::string& full_name) {
  vpiHandle assertion = vpi_handle_by_name(VpiText(full_name.c_str()), nullptr);
  ASSERT_NE(vpi_register_assertion_cb(assertion, cbAssertionStepSuccess,
                                      &RecordStep, nullptr),
            nullptr);
  ASSERT_NE(vpi_register_assertion_cb(assertion, cbAssertionFailure,
                                      &RecordFailure, nullptr),
            nullptr);
  s_vpi_time start = {vpiSimTime, 0, 5, 0.0};
  EXPECT_EQ(vpi_control(vpiAssertionEnableStep, assertion, &start,
                        vpiAssertionClockSteps),
            1);
}

struct Decided {
  std::string property;
  std::vector<std::string> matched;
};

std::string DesignOf(const std::vector<Decided>& properties) {
  std::string source =
      "module top;\n"
      "  logic clk = 0, a = 1, b = 1, d = 0, e = 0, r = 0, p = 0;\n"
      "  always #5 clk = ~clk;\n"
      "  sequence s; d ##1 b or a ##2 b; endsequence\n";
  for (size_t i = 0; i < properties.size(); ++i) {
    source += "  " + NameOf(i);
    source += ": assert property (@(posedge clk) ";
    source += properties[i].property;
    source += ") else begin end\n";
  }
  source +=
      "  initial begin\n"
      "    $arm;\n"
      "    #11 r = 1; p = 1;\n"
      "    #2 p = 0;\n"
      "    #30 $finish;\n"
      "  end\n"
      "endmodule\n";
  return source;
}

class DecidingExpression : public AssertionRun {
 protected:
  void RunAll(const std::vector<Decided>& properties) {
    ToldByAssertion().clear();
    ArmInTurn({[&properties] {
      for (size_t i = 0; i < properties.size(); ++i) {
        WatchTheFirstAttemptOf("top." + NameOf(i));
      }
    }});
    Run(DesignOf(properties));
  }

  void ExpectFailures(const std::vector<Decided>& properties) {
    RunAll(properties);
    for (size_t i = 0; i < properties.size(); ++i) {
      const std::vector<std::string>& matched = properties[i].matched;
      EXPECT_EQ(ToldByAssertion()["top." + NameOf(i)],
                (Told{cbAssertionStepFailure, matched, matched.back()}))
          << properties[i].property;
    }
  }

  void ExpectSuccesses(const std::vector<Decided>& properties) {
    RunAll(properties);
    for (size_t i = 0; i < properties.size(); ++i) {
      EXPECT_EQ(ToldByAssertion()["top." + NameOf(i)],
                (Told{cbAssertionStepSuccess, properties[i].matched, ""}))
          << properties[i].property;
    }
  }
};

TEST_F(DecidingExpression, OfAPropertyAnAbortFailsIsTheAbortCondition) {
  ExpectFailures({
      {"sync_reject_on(r) a ##3 b", {"r"}},
      {"reject_on(r) a ##3 b", {"r"}},
      {"reject_on(p) a ##3 b", {"p"}},
      {"(sync_reject_on(r) a ##3 b) and (1'b1 ##1 b)", {"b", "r"}},
      {"not (sync_accept_on(r) a ##3 b)", {"r"}},
      {"sync_reject_on(e) a ##1 d", {"d"}},
  });
}

TEST_F(DecidingExpression, OfASucceedingStepHoldsAnAbortConditionThatIsTrue) {
  ExpectSuccesses({
      {"sync_accept_on(r) a ##3 b", {"r"}},
      {"accept_on(p) a ##3 b", {"p"}},
      {"sync_reject_on(d) a ##1 b", {"b"}},
  });
}

TEST_F(DecidingExpression, OfAConditionalPropertyIsOfTheBranchItChooses) {
  ExpectFailures({
      {"if (a) d else e", {"a", "d"}},
      {"if (d) a else e", {"e"}},
      {"not (if (d) a)", {"d"}},
      {"case (a) 1'b1: d; default: e; endcase", {"d"}},
      {"case (d) 1'b1: b; default: e; endcase", {"e"}},
  });
}

TEST_F(DecidingExpression, OfASucceedingStepLeavesTheOtherBranchOut) {
  ExpectSuccesses({
      {"if (a) b else e", {"a", "b"}},
      {"if (e) b else a", {"a"}},
      {"if (a) b else a", {"a", "b"}},
  });
}

TEST_F(DecidingExpression, OfAJunctionIsTheOperandThatDecidesIt) {
  ExpectFailures({
      {"d and (e implies a)", {"a", "d"}},
      {"(a |-> d) and (a |-> b)", {"a", "a", "b", "d"}},
      {"a implies d", {"a", "d"}},
      {"not (e implies d)", {"e"}},
      {"a iff d", {"a", "d"}},
      {"(a ##1 d) iff b", {"d"}},
  });
}

TEST_F(DecidingExpression, OfAnImplicationIsWhatEndsIt) {
  ExpectFailures({
      {"a |-> not b", {"a", "b"}},
      {"not (a |-> b)", {"a", "b"}},
      {"not (d |-> b)", {"d"}},
  });
}

TEST_F(DecidingExpression, OfAPropertyOverTicksIsReadInItsLastOne) {
  ExpectFailures({
      {"nexttime d", {"d"}},
      {"always [0:1] d", {"d"}},
      {"d until_with b", {"b", "d"}},
      {"not (d until b)", {"b"}},
  });
}

TEST_F(DecidingExpression, OfASequenceIsTheOperandThatEndsIt) {
  ExpectFailures({
      {"not (a ##1 b)", {"b"}},
      {"not strong(a ##1 b or a ##1 d)", {"b"}},
      {"(a ##1 b) intersect s", {"b"}},
  });
}

}  // namespace
}  // namespace delta
