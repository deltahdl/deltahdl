#pragma once

#include <filesystem>
#include <string>

#include "fixture_scratch_dir.h"

inline std::string CompilerScript(ScratchDir& scratch,
                                  const std::string& commands) {
  const std::filesystem::path kScript =
      scratch.Write("compiler.sh", "#!/bin/sh\n" + commands);
  std::filesystem::permissions(kScript, std::filesystem::perms::owner_all);
  return kScript.string();
}
