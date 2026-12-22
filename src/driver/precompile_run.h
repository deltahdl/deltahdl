#pragma once

#include <filesystem>
#include <functional>
#include <optional>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "parser/precompiled_library.h"
#include "preprocessor/preprocessor.h"
#include "preprocessor/protect_license.h"

namespace delta {

PreprocConfig PreprocConfigFor(const CliOptions& opts,
                               ProtectLicenseAsk ask_license);

std::optional<std::string> ReadSource(const std::string& path);

struct PrecompileFiles {
  std::function<std::optional<std::string>(const std::string& path)> read =
      ReadSource;
  std::function<bool(std::string_view source, std::string_view library,
                     const std::filesystem::path& path,
                     const PrecompiledDirectives& directives)>
      save = PrecompiledLibrary::Save;
};

int RunPrecompile(const CliOptions& opts, SourceManager& src_mgr,
                  DiagEngine& diag, const PrecompileFiles& files = {});

}  // namespace delta
