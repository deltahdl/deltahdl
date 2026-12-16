#pragma once

#include <cstdint>

#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {

void VpiReportNetStrengths(const VpiObject& obj, uint32_t offset,
                           uint32_t width, s_vpi_value& value);

void VpiOverrideNetStrengths(const VpiObject& obj, uint32_t offset,
                             uint32_t width);

}  // namespace delta
