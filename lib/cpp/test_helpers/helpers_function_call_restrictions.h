#pragma once

#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace delta {

inline constexpr std::string_view kTaskEnableInFunction =
    "function cannot enable a task";
inline constexpr std::string_view kOutputInEventExpression =
    "has output argument; cannot be called in an event expression";

inline std::string ClassK() {
  return "class K;\n  task t; endtask\n  function void g(); endfunction\n"
         "endclass\n";
}

inline std::string ClassKOut() {
  return "class K;\n"
         "  function int f(output int o); o = 1; return 1; endfunction\n"
         "endclass\n";
}

inline std::string Replaced(std::string src, std::string_view from,
                            std::string_view to) {
  const std::size_t kAt = src.find(from);
  EXPECT_NE(kAt, std::string::npos) << from;
  if (kAt != std::string::npos) src.replace(kAt, from.size(), to);
  return src;
}

inline void ExpectAccepted(const std::string& src) {
  ElabFixture accepted;
  ElaborateSrc(src, accepted);
  EXPECT_FALSE(accepted.diag.HasErrors()) << src;
}

inline void ExpectReported(const std::string& src, std::string_view report,
                           std::string_view at) {
  ElabFixture reported;
  ElaborateSrc(src, reported);
  EXPECT_TRUE(ReportedError(reported.diag.Diagnostics(), report,
                            LineHolding(src, at), "13.4"))
      << src;
}

struct TaskEnableCase {
  std::string opening;
  std::string closing;
  std::string enable;
  std::string call;
};

inline std::string WithFunction(const TaskEnableCase& c,
                                const std::vector<std::string>& body) {
  std::string src = c.opening + "  function void f();\n";
  for (const std::string& line : body) src += "    " + line + "\n";
  return src + "  endfunction\n" + c.closing;
}

inline uint32_t BodyLine(const TaskEnableCase& c) {
  return static_cast<uint32_t>(
             std::count(c.opening.begin(), c.opening.end(), '\n')) +
         2;
}

inline void ExpectEnableReportedBesideAcceptedTwins(const TaskEnableCase& c) {
  const std::string kReported = WithFunction(c, {c.enable});
  ElabFixture reported;
  ElaborateSrc(kReported, reported);
  EXPECT_TRUE(ReportedError(reported.diag.Diagnostics(), kTaskEnableInFunction,
                            BodyLine(c), "13.4"))
      << kReported;
  ExpectAccepted(WithFunction(c, {"fork " + c.enable + " join_none", c.call}));
}

struct OutputCallCase {
  std::string src;
  std::string call;
  std::string_view report;
};

inline std::string InputOnlyTwin(std::string src) {
  constexpr std::string_view kOutputForm = "output int o); o = 1; return 1;";
  constexpr std::string_view kInputForm = "int o); return o;";
  for (std::size_t at = src.find(kOutputForm); at != std::string::npos;
       at = src.find(kOutputForm, at + kInputForm.size())) {
    src.replace(at, kOutputForm.size(), kInputForm);
  }
  return src;
}

inline void ExpectOutputCallReportedBesideInputOnlyTwin(
    const OutputCallCase& c) {
  ExpectReported(c.src, c.report, c.call);
  ExpectAccepted(InputOnlyTwin(c.src));
}

}  // namespace delta
