#pragma once

#include <gtest/gtest.h>

#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_reported_error.h"
#include "parser/ast_type.h"

using namespace delta;

inline void ExpectTwoPortDirections(ElabFixture& f,
                                    const std::string& connection) {
  auto* design = ElaborateSrc(
      "module child(input logic a, output logic b);\n"
      "  assign b = a;\n"
      "endmodule\n"
      "module top;\n"
      "  logic a, b;\n"
      "  child u0(" +
          connection +
          ");\n"
          "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  EXPECT_FALSE(f.has_errors);
  auto* mod = design->top_modules[0];
  const auto& bindings = mod->children[0].port_bindings;
  ASSERT_EQ(bindings.size(), 2u);
  EXPECT_EQ(bindings[0].port_name, "a");
  EXPECT_EQ(bindings[0].direction, Direction::kInput);
  EXPECT_EQ(bindings[1].port_name, "b");
  EXPECT_EQ(bindings[1].direction, Direction::kOutput);
}

inline void ExpectPortStatesJudgedByTheWholeType(const std::string& connections,
                                                 std::string_view subclause) {
  const std::string kSrc =
      "typedef struct packed { logic [3:0] a, b; } four_t;\n"
      "typedef struct packed { bit [3:0] a, b; } two_t;\n"
      "typedef union packed { four_t s; logic [7:0] v; } either_t;\n"
      "typedef enum logic [1:0] { IDLE, BUSY } state_t;\n"
      "module child(input var four_t s, output four_t so,\n"
      "             input var either_t u, input var state_t e,\n"
      "             input var two_t lo, input var four_t hi);\n"
      "endmodule\n"
      "module top;\n"
      "  four_t s, so;\n"
      "  either_t u;\n"
      "  state_t e;\n"
      "  logic [7:0] lo;\n"
      "  bit [7:0] hi;\n"
      "  child c(" +
      connections +
      ");\n"
      "endmodule\n";
  ElabFixture f;
  ElaborateSrc(kSrc, f, "top");
  const uint32_t kLine = LineHolding(kSrc, "child c(");
  for (const char* port : {"'.lo'", "'.hi'"}) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::string(port) +
            " requires equivalent data types (the port and the signal differ "
            "in signing or in their number of states)",
        kLine, subclause))
        << port;
  }
  for (const char* port : {"'.s'", "'.so'", "'.u'", "'.e'"}) {
    EXPECT_FALSE(ReportedError(f.diag.Diagnostics(), port, kLine, subclause))
        << port;
  }
}

inline void ExpectElementPortJudgedByItsType(std::string_view form,
                                             std::string_view connection,
                                             std::string_view subclause) {
  const std::string kSrc = std::format(
      "module child(output .x(arr[1]));\n"
      "  logic [7:0] arr [2];\n"
      "endmodule\n"
      "module same;\n"
      "  wire [7:0] x;\n"
      "  child u({0});\n"
      "endmodule\n"
      "module narrow;\n"
      "  wire [6:0] x;\n"
      "  child u({0});\n"
      "endmodule\n"
      "module other;\n"
      "  wire signed [7:0] x;\n"
      "  child u({0});\n"
      "endmodule\n"
      "module top;\n"
      "  same a();\n"
      "  narrow b();\n"
      "  other c();\n"
      "endmodule\n",
      connection);
  SCOPED_TRACE(kSrc);
  ElabFixture f;
  ElaborateSrc(kSrc, f);
  const std::string kReport = std::format(
      "implicit {} port connection '.x' requires equivalent data types ", form);
  EXPECT_FALSE(ErrorOnLine(f.diag.Diagnostics(), 6));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            kReport + "(port width 8, signal width 7)", 10,
                            subclause));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            kReport +
                                "(the port and the signal differ in signing "
                                "or in their number of states)",
                            14, subclause));
}

struct NoSignal {
  uint32_t line;
  const char* name;
};

inline void ExpectNoSignalAt(const std::string& source,
                             const std::vector<NoSignal>& expected) {
  SCOPED_TRACE(source);
  ElabFixture f;
  ElaborateSrc(source, f, "t");
  EXPECT_EQ(f.diag.ErrorCount(), expected.size());
  for (const NoSignal& each : expected) {
    EXPECT_TRUE(ReportedError(
        f.diag.Diagnostics(),
        std::format("since the instantiating scope declares '{}' as something "
                    "that is no signal",
                    each.name),
        each.line, "23.3.2.4"))
        << each.name;
  }
}
