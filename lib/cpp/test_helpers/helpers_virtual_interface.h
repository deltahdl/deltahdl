#pragma once

#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"
#include "helpers_reported_error.h"

namespace delta {

inline constexpr char kNullReport[] =
    "reference through a null virtual interface";

inline constexpr char kBusInterface[] = R"sv(
interface leaf; int w; endinterface
interface bus;
  typedef struct { int a, b; } pair_t;
  pair_t st;
  int x, arr[4];
  logic [7:0] vec;
  logic clk = 0;
  event done;
  leaf s();
  function int f(); return x + 1; endfunction
endinterface
package pk; virtual interface bus v, many[2], list[$]; endpackage
)sv";

inline constexpr char kBusTop[] = R"sv({}module top;
  bus b(), b2();
  virtual bus v = b, w;
  {}
  initial begin
    {}
  end
endmodule
)sv";

inline std::string RunStatements(std::string_view declarations,
                                 std::string_view statements, SimFixture& f) {
  return RunCapture(
      std::format(kBusTop, kBusInterface, declarations, statements), f);
}

inline void ExpectNullReference(std::string_view declarations,
                                std::string_view statement,
                                std::string_view use) {
  SCOPED_TRACE(statement);
  SimFixture f;
  const std::string kSource =
      std::format(kBusTop, kBusInterface, declarations,
                  std::format("$display(\"before\");\n    {}\n    "
                              "$display(\"after\");",
                              statement));
  EXPECT_EQ(RunCapture(kSource, f), "before\n");
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), kNullReport,
                            LineHolding(kSource, use), "25.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

}  // namespace delta
