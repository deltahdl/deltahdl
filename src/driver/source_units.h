#pragma once

#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "common/types.h"
#include "driver/cli_options.h"
#include "driver/precompile_run.h"
#include "driver/protect_license_libraries.h"
#include "preprocessor/protect_license.h"

namespace delta {

class Arena;
class DiagEngine;
class SourceManager;
struct CompilationUnit;

struct PreprocResult {
  std::string source;
  bool unreadable = false;
  std::vector<OutputLineOrigin> line_origins;
  NetType default_nettype = NetType::kWire;
  NetType unconnected_drive = NetType::kWire;
  std::vector<std::string> cell_module_names;
  std::vector<ModuleDirectives> module_directives;

  uint64_t default_decay_time = 0;
  double default_decay_time_real = 0.0;
  bool default_decay_time_infinite = true;
  bool default_decay_time_is_real = false;

  uint32_t default_trireg_strength = 0;
  bool has_default_trireg_strength = false;

  DelayModeDirective delay_mode_directive = DelayModeDirective::kNone;

  bool has_global_precision = false;
  TimeUnit global_precision = TimeUnit::kNs;
  int global_precision_magnitude = 1;
  std::vector<std::pair<uint32_t, std::string>> file_first_lines;
  std::vector<ProtectRuntimeLicense> runtime_licenses;
};

using SourceReader =
    std::function<std::optional<std::string>(const std::string& path)>;

struct SourceInput {
  SourceInput(const CliOptions& options, ProtectLicenseLibraries& libraries,
              SourceReader reader = ReadSource)
      : opts(options), licenses(libraries), read(std::move(reader)) {}

  const CliOptions& opts;
  ProtectLicenseLibraries& licenses;
  SourceReader read;
};

PreprocResult PreprocessSources(const SourceInput& input,
                                SourceManager& src_mgr, DiagEngine& diag);

CompilationUnit* ParseSource(const PreprocResult& pp, SourceManager& src_mgr,
                             DiagEngine& diag, Arena& arena);

void ApplyPreprocMetadata(CompilationUnit* cu, const PreprocResult& pp);

std::string_view SourceFileHoldingLine(const PreprocResult& pp, uint32_t line);

struct SeparateUnit {
  CompilationUnit* cu = nullptr;
  PreprocResult pp;
};

struct SeparateUnits {
  std::vector<SeparateUnit> units;
  bool read = false;
};

SeparateUnits ParseSeparateUnits(const SourceInput& input,
                                 SourceManager& src_mgr, DiagEngine& diag,
                                 Arena& arena);

}  // namespace delta
