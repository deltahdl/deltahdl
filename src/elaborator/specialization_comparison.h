#pragma once

#include <optional>
#include <vector>

#include "elaborator/value_scopes.h"
#include "parser/ast_type.h"

namespace delta {

struct ClassDecl;
struct ConstantsOfDesign;
struct RtlirModule;

struct KnownArguments {
  std::vector<std::optional<ParameterValue>> values;
  std::vector<DataType> types;
};

class SpecializationComparison {
 public:
  SpecializationComparison(const ValueScopes& scopes,
                           const ConstantsOfDesign& design)
      : scopes_(scopes), design_(design) {}

  bool AreKnownToDiffer(const ScopedValue& a, const ScopedValue& b,
                        const RtlirModule* elaborated) const;

 private:
  KnownArguments ArgumentsOf(const ScopedValue& structure,
                             const RtlirModule* elaborated) const;

  KnownArguments ArgumentsGivenTo(const ClassDecl& cls,
                                  const ScopedValue& structure,
                                  const RtlirModule* instance) const;

  const DataType& TypeDeclaredBy(const DataType& written,
                                 const NameScope& members) const;

  const ValueScopes& scopes_;
  const ConstantsOfDesign& design_;
};

}  // namespace delta
