#pragma once

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_sdf_design.h"
#include "fixture_simulator.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"

using namespace delta;

inline constexpr uint64_t kDeclaredDelay = 7;

inline constexpr uint64_t kNoPath = UINT64_MAX;

inline bool BuildAndRun(SdfDesign& d, const std::string& src) {
  if (!d.Lower(src)) return false;
  d.f.scheduler.Run();
  return true;
}

inline uint64_t DelayIn(SdfDesign& d, std::string_view prefix) {
  SpecifyManager* mgr = d.f.ctx.GetSpecifyManager();
  if (mgr == nullptr) return kNoPath;
  for (const auto& pd : mgr->GetPathDelays()) {
    if (pd.inst_prefix == prefix && pd.src_port == "A" && pd.dst_port == "Z") {
      return pd.delays[0];
    }
  }
  return kNoPath;
}

inline std::string CellDecl(const std::string& name) {
  return "module " + name +
         "(input A, output Z);\n"
         "  specify\n"
         "    (A => Z) = " +
         std::to_string(kDeclaredDelay) +
         ";\n"
         "  endspecify\n"
         "endmodule\n";
}

inline std::string OneCellSource(const std::string& decls,
                                 const std::string& body) {
  return CellDecl("timed_cell") +
         "module top;\n"
         "  wire src;\n"
         "  wire dst;\n"
         "  timed_cell a(src, dst);\n" +
         decls + "  initial " + body + "\n" + "endmodule\n";
}

inline std::string OneCellDesign(const std::string& call_args) {
  return OneCellSource("", "$sdf_annotate(" + call_args + ");");
}
