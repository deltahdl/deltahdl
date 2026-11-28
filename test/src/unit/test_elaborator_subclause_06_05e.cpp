#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace {

enum class Reach : std::uint8_t { kEveryPlace, kNotAProgram, kNotAChecker };

struct AssertionForm {
  std::string_view name;
  std::string_view text;
  Reach reach = Reach::kEveryPlace;
};

constexpr std::string_view kPlaces[] = {
    "module",      "interface",     "program",      "checker",
    "generate if", "generate loop", "generate case"};

std::string Placed(std::string_view place, const std::string& body) {
  if (place == "generate if") {
    return "module m;\n  if (1) begin : g\n" + body + "  end\nendmodule\n";
  }
  if (place == "generate loop") {
    return "module m;\n  for (genvar i = 0; i < 1; i++) begin : g\n" + body +
           "  end\nendmodule\n";
  }
  if (place == "generate case") {
    return "module m;\n  case (1)\n    1: begin : g\n" + body +
           "    end\n  endcase\nendmodule\n";
  }
  if (place == "module") return "module m;\n" + body + "endmodule\n";
  const std::string kWord(place);
  return kWord + " w;\n" + body + "end" + kWord +
         "\nmodule m;\n  w u();\nendmodule\n";
}

std::string FormIn(std::string_view place, std::string_view text) {
  std::string form(text);
  const std::string_view kAlways = place == "checker" ? "always_ff" : "always";
  const size_t kAt = form.find("ALWAYS");
  if (kAt != std::string::npos) form.replace(kAt, 6, kAlways);
  return form;
}

uint32_t LineOfFirstLate(const std::string& source) {
  const std::string kAbove = source.substr(0, source.find("late"));
  return 1 + static_cast<uint32_t>(std::ranges::count(kAbove, '\n'));
}

class AssertionReadingALaterVariable
    : public ::testing::TestWithParam<AssertionForm> {
 protected:
  bool Reaches(std::string_view place) const {
    switch (GetParam().reach) {
      case Reach::kNotAProgram:
        return place != "program";
      case Reach::kNotAChecker:
        return place != "checker";
      default:
        return true;
    }
  }
};

TEST_P(AssertionReadingALaterVariable, IsReportedInEveryPlace) {
  for (std::string_view place : kPlaces) {
    if (!Reaches(place)) continue;
    const std::string kSource =
        Placed(place, "  logic ck, a;\n" + FormIn(place, GetParam().text) +
                          "  logic late;\n");
    SCOPED_TRACE(kSource);
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "'late' is used before its declaration",
                              LineOfFirstLate(kSource), "6.5"));
  }
}

TEST_P(AssertionReadingALaterVariable, DeclaredAboveIsAcceptedInEveryPlace) {
  for (std::string_view place : kPlaces) {
    if (!Reaches(place)) continue;
    const std::string kSource =
        Placed(place, "  logic ck, a;\n  logic late;\n" +
                          FormIn(place, GetParam().text));
    SCOPED_TRACE(kSource);
    EXPECT_TRUE(ElabOk(kSource));
  }
}

INSTANTIATE_TEST_SUITE_P(
    EveryAssertionForm, AssertionReadingALaterVariable,
    ::testing::Values(
        AssertionForm{"AssertProperty",
                      "  assert property (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"AssumeProperty",
                      "  assume property (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"CoverProperty",
                      "  cover property (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"CoverSequence",
                      "  cover sequence (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"RestrictProperty",
                      "  restrict property (@(posedge ck) a ##1 late);\n"},
        AssertionForm{"DisableIffCondition",
                      "  assert property (@(posedge ck) disable iff (late) "
                      "a);\n"},
        AssertionForm{"InstanceActualAsAnOperand",
                      "  property q(c, x); @(posedge c) x; endproperty\n"
                      "  assert property (q(ck, late));\n"},
        AssertionForm{"ConcurrentActionBlock",
                      "  assert property (@(posedge ck) a) else "
                      "$error(\"%0d\", late);\n"},
        AssertionForm{"ImmediateAssert", "  initial assert (late);\n"},
        AssertionForm{"ImmediateAssume", "  initial assume (late);\n"},
        AssertionForm{"ImmediateCover", "  initial cover (late);\n"},
        AssertionForm{"ImmediateActionBlock",
                      "  initial assert (a) else $error(\"%0d\", late);\n"},
        AssertionForm{"DeferredZeroInAProcedure",
                      "  initial assert #0 (late);\n"},
        AssertionForm{"DeferredFinalInAProcedure",
                      "  initial assert final (late);\n"},
        AssertionForm{"DeferredAssertItem", "  assert #0 (late);\n",
                      Reach::kNotAProgram},
        AssertionForm{"DeferredAssumeItem", "  assume #0 (late);\n",
                      Reach::kNotAProgram},
        AssertionForm{"DeferredCoverItem", "  cover #0 (late);\n",
                      Reach::kNotAProgram},
        AssertionForm{"DeferredFinalItem", "  assert final (late);\n",
                      Reach::kNotAProgram},
        AssertionForm{"ProceduralConcurrentInAnInitialBlock",
                      "  initial assert property (@(posedge ck) a ##1 "
                      "late);\n"},
        AssertionForm{"ProceduralConcurrentDisableIffCondition",
                      "  initial assert property (@(posedge ck) disable iff "
                      "(late) a);\n"},
        AssertionForm{"ExpectStatement",
                      "  initial expect (@(posedge ck) a ##1 late);\n",
                      Reach::kNotAChecker},
        AssertionForm{"ProceduralConcurrentInAnAlwaysBlock",
                      "  ALWAYS @(posedge ck) assert property (a ##1 "
                      "late);\n",
                      Reach::kNotAProgram}),
    [](const ::testing::TestParamInfo<AssertionForm>& info) {
      return std::string(info.param.name);
    });

}  // namespace
