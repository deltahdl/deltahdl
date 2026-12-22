#pragma once

#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "fixture_sdf_design.h"
#include "simulator/sdf_parser.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"
#include "simulator/specify_timing_check.h"

using namespace delta;

struct SdfInstancePair {
  SdfDesign d;
  SpecifyManager* mgr = nullptr;
  std::vector<std::string> warnings;

  explicit SdfInstancePair(const std::string& cell_items) {
    const std::string kSource =
        "module c #(parameter P = 0)(input a, input b, input en, input clk,\n"
        "    input [3:0] d, output y, output z, output [3:0] q);\n" +
        cell_items +
        "endmodule\n"
        "module top;\n"
        "  wire a, b, en, clk, yu, zu, yv, zv;\n"
        "  wire [3:0] d, qu, qv;\n"
        "  c #(.P(3)) u(a, b, en, clk, d, yu, zu, qu);\n"
        "  c #(.P(9)) v(a, b, en, clk, d, yv, zv, qv);\n"
        "endmodule\n";
    if (d.Lower(kSource)) mgr = d.f.ctx.GetSpecifyManager();
  }

  bool Built() const { return mgr != nullptr && !d.f.diag.HasErrors(); }

  void Annotate(const std::string& prefix, const std::string& sections) {
    SdfFile file;
    ASSERT_TRUE(ParseSdf(
        "(DELAYFILE (CELL (CELLTYPE \"c\") (INSTANCE v) " + sections + "))",
        file));
    ASSERT_EQ(file.cells.size(), 1u);
    file.cells.front().inst_prefix = prefix;
    warnings = AnnotateSdfToManager(file, *mgr, SdfMtm::kTypical).warnings;
  }

  std::string Rises(std::string_view prefix) const {
    std::string listed;
    for (const PathDelay& path : mgr->GetPathDelays()) {
      if (path.inst_prefix != prefix) continue;
      listed += std::to_string(path.delays[0]) + " ";
    }
    return listed;
  }

  std::string PulseLimits(std::string_view prefix) const {
    std::string listed;
    for (const PathDelay& path : mgr->GetPathDelays()) {
      if (path.inst_prefix != prefix) continue;
      listed += std::to_string(path.reject_limit[0]) + "/" +
                std::to_string(path.error_limit[0]) + " ";
    }
    return listed;
  }

  std::string CheckLimits(std::string_view prefix) const {
    std::string listed;
    for (const TimingCheckEntry& check : mgr->GetTimingChecks()) {
      if (check.inst_prefix != prefix) continue;
      listed += std::to_string(check.limit) + " ";
    }
    return listed;
  }
};

inline std::string AbsoluteDelays(const std::string& entries) {
  return "(DELAY (ABSOLUTE " + entries + "))";
}

inline std::string IncrementDelays(const std::string& entries) {
  return "(DELAY (INCREMENT " + entries + "))";
}
