#pragma once

#include <cstdint>
#include <filesystem>
#include <istream>
#include <ostream>
#include <string>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "preprocessor/protect_license.h"

namespace delta {

class Arena;
class DiagEngine;
class SourceManager;
struct CompilationUnit;

struct PrecompiledViewport {
  std::string object;
  std::string access;
  uint32_t line = 0;
  uint32_t first_line = 0;
  uint32_t last_line = 0;
};

struct PrecompiledDirectives {
  std::vector<ModuleDirectives> modules;
  std::vector<std::string> cell_modules;
  std::vector<ProtectLicense> runtime_licenses;
  std::vector<uint32_t> protected_lines;
  std::vector<PrecompiledViewport> viewports;
};

struct PrecompiledLoad {
  CompilationUnit& target;
  SourceManager& mgr;
  Arena& arena;
  DiagEngine& diag;
  std::vector<ProtectRuntimeLicense>& runtime_licenses;
};

class PrecompiledLibrary {
 public:
  static bool Save(std::string_view source, std::string_view library,
                   const std::filesystem::path& path,
                   const PrecompiledDirectives& directives = {});

  static void Write(std::ostream& os, std::string_view source,
                    std::string_view library,
                    const PrecompiledDirectives& directives, bool first);

  static bool Load(std::istream& is, const std::filesystem::path& path,
                   const PrecompiledLoad& into);
};

}  // namespace delta
