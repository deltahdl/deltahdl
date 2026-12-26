#pragma once

#include <cstdint>
#include <optional>

#include "elaborator/const_eval.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"

namespace delta {

class Arena;
struct Expr;
struct ModuleDecl;

class SpecifyConstants {
 public:
  SpecifyConstants(const ModuleDecl& mod, const TypedefMap& typedefs,
                   Arena& arena);

  SpecifyConstants(const RtlirModule& instance, const ScopeMap& constants);

  std::optional<int64_t> Value(const Expr* expr) const;

  bool IsNegative(const Expr* expr) const;

 private:
  RtlirModule specparams_;
  ParamRangeRegistryGuard registered_;
  ScopeMap scope_;
};

}  // namespace delta
