#pragma once

#include <functional>
#include <string>

#include "common/diagnostic.h"
#include "elaborator/rtlir.h"
#include "elaborator/variable_writers.h"

namespace delta {

struct DeclaredFacts {
  std::function<bool(const RtlirModule& holder, const std::string& path)>
      drives_uwire;
  std::function<bool(const RtlirModule& holder, const std::string& name)>
      is_initialized;
};

void JudgeWriters(const RtlirDesign& design, const WritersOfModules& writers,
                  const DeclaredFacts& facts, DiagEngine& diag);

}  // namespace delta
