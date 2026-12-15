#pragma once

#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "parser/library_map.h"

namespace delta {

bool LoadLibraryMaps(const CliOptions& opts, SourceManager& src_mgr,
                     LibraryMap& lib_map);

}  // namespace delta
