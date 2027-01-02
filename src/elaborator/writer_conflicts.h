#pragma once

#include <functional>
#include <string>

#include "common/diagnostic.h"
#include "elaborator/rtlir.h"
#include "elaborator/variable_writers.h"

namespace delta {

using DrivesUwire =
    std::function<bool(const RtlirModule& holder, const std::string& path)>;

void JudgeWriters(const RtlirDesign& design, const WritersOfModules& writers,
                  const DrivesUwire& drives_uwire, DiagEngine& diag);

}  // namespace delta
