#pragma once

#include <vector>

#include "elaborator/elaborator_validate_internal.h"

namespace delta {

class ClassPropertyDriverNames;
class DiagEngine;
struct ModuleDecl;
struct RtlirModule;
struct Writer;

struct InputPortCheck {
  const ModuleDecl& decl;
  const RtlirModule& mod;
  const std::vector<Writer>& writers;
  TargetTest is_behind_handle;
  ClassPropertyDriverNames& names;
  DiagEngine& diag;
};

void CheckInputPorts(const InputPortCheck& check);

}  // namespace delta
