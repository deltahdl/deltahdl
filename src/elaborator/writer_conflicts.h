#pragma once

#include <functional>
#include <optional>
#include <string>
#include <string_view>

#include "common/diagnostic.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/rtlir.h"
#include "elaborator/specialization_names.h"
#include "elaborator/storage_shape.h"
#include "elaborator/variable_writers.h"

namespace delta {

struct CompilationUnit;

struct DeclaredFacts {
  const CompilationUnit& unit;
  const SpecializationNames& specializations;
  std::function<std::optional<std::string>(const RtlirModule& holder,
                                           const ClassSpecialization& handle,
                                           std::string_view element)>
      static_part;
  std::function<bool(const RtlirModule& holder, std::string_view net,
                     const OperandBits& bits)>
      drives_uwire;
  std::function<bool(const RtlirModule& holder, const std::string& name)>
      is_initialized;
};

void JudgeWriters(const RtlirDesign& design, const WritersOfModules& writers,
                  const DeclaredFacts& facts, DiagEngine& diag);

}  // namespace delta
