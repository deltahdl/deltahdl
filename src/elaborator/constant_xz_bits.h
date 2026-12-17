#pragma once

#include <functional>

#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"

namespace delta {

struct DataType;
struct Expr;
struct RtlirModule;
struct RtlirParamDecl;

using NamesXzConstant = std::function<bool(const Expr*)>;

struct ParamValueScopes {
  const GenBlockPrefixes& own;
  const GenBlockPrefixes& instantiating;
};

bool ValueReachesXZ(const Expr* e, const NamesXzConstant& names_xz_constant);

bool ConstantNameHoldsXZ(const Expr* name);

bool ModuleConstantHoldsXZ(const Expr* name, const RtlirModule& mod,
                           const GenBlockPrefixes& scopes);

struct WrittenParamValue {
  const Expr* value;
  const RtlirModule* names_in;
  const GenBlockPrefixes& visible;
};

bool WrittenValueHoldsXZ(const RtlirParamDecl& pd, const DataType* declared,
                         const WrittenParamValue& written,
                         const TypedefMap& typedefs);

bool ParamValueHoldsXZ(const RtlirParamDecl& pd, const DataType* declared,
                       const RtlirModule& mod, const ParamValueScopes& scopes,
                       const TypedefMap& typedefs);

}  // namespace delta
