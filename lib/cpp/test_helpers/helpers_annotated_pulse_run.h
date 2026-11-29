#pragma once

#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "driver/cli_options.h"
#include "fixture_simulator.h"
#include "helpers_command_line.h"

using namespace delta;

inline std::string RunAnnotatedPulse(const std::vector<std::string>& args,
                                     const std::string& specify_extra,
                                     const std::string& sdf_path) {
  SimFixture f;
  CliOptions opts;
  EXPECT_TRUE(ParseCommandLine(args, opts));
  ApplyPulseControlOptions(opts, f.ctx.AcquireSpecifyManager());
  const std::string kAnnotate =
      sdf_path.empty() ? "" : "    $sdf_annotate(\"" + sdf_path + "\");\n";
  return RunCapture(
      "module drive(input a, output y);\n"
      "  assign y = a;\n"
      "  specify\n"
      "    (a => y) = 7;\n" +
          specify_extra +
          "  endspecify\n"
          "endmodule\n"
          "module top;\n"
          "  logic in;\n"
          "  wire out;\n"
          "  drive c(.a(in), .y(out));\n"
          "  always @(out) if ($time > 0) $display(\"t=%0t y=%b\", $time, "
          "out);\n"
          "  initial begin\n" +
          kAnnotate +
          "    in = 1;\n"
          "    #10 in = 0;\n"
          "    #4 in = 1;\n"
          "  end\n"
          "endmodule\n",
      f);
}

inline std::vector<std::string> HalfPercent() {
  return {"--pulse-reject-limit", "50", "--pulse-error-limit", "50"};
}
