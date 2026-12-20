#pragma once

#include <string_view>
#include <vector>

#include "elaborator/rtlir_scopes.h"

namespace delta {

struct RtlirModule;
struct UnitParamValue;

std::vector<const RtlirImport*> PlacesOutside(std::string_view name,
                                              const RtlirModule& mod);

const UnitParamValue* ConstantImportedAs(const RtlirImportedName& imported);

const UnitParamValue* ConstantDeclaredOutside(std::string_view name,
                                              const RtlirModule& mod);

}  // namespace delta
