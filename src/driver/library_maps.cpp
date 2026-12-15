#include "driver/library_maps.h"

#include <filesystem>
#include <iostream>
#include <string>
#include <system_error>
#include <vector>

#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "parser/library_map.h"

namespace delta {

namespace {

constexpr const char* kDefaultMapFile = "lib.map";

}  // namespace

bool LoadLibraryMaps(const CliOptions& opts, SourceManager& src_mgr,
                     LibraryMap& lib_map) {
  lib_map.ResolvePositionsAgainst(src_mgr);
  std::vector<std::string> map_files = opts.library_map_files;
  if (map_files.empty()) {
    std::error_code ec;
    const std::filesystem::file_type kFound =
        std::filesystem::status(kDefaultMapFile, ec).type();
    if (kFound == std::filesystem::file_type::none) {
      std::cerr << "error: cannot look for library map file " << kDefaultMapFile
                << ": " << ec.message() << "\n";
      return false;
    }
    if (kFound == std::filesystem::file_type::regular) {
      map_files.emplace_back(kDefaultMapFile);
    }
  }
  for (const auto& map_file : map_files) {
    std::vector<std::string> errors;
    bool loaded = lib_map.LoadMapFile(map_file, &errors);
    for (const auto& err : errors) std::cerr << "error: " << err << "\n";
    if (!loaded) return false;
  }
  return true;
}

}  // namespace delta
