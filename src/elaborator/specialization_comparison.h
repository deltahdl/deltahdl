#pragma once

#include <optional>
#include <vector>

#include "elaborator/value_scopes.h"
#include "parser/ast_type.h"

namespace delta {

struct ConstantsOfDesign;
struct RtlirModule;

struct TypeInInstance {
  const ScopedValue& value;
  const RtlirModule* instance;
};

struct KnownArguments {
  std::vector<std::optional<ParameterValue>> values = {};
  std::vector<ScopedValue> types = {};
  const RtlirModule* instance = nullptr;
};

class SpecializationComparison {
 public:
  SpecializationComparison(const ValueScopes& scopes,
                           const ConstantsOfDesign& design)
      : scopes_(scopes), design_(design) {}

  bool AreOtherDeclarations(const TypeInInstance& a,
                            const TypeInInstance& b) const;

 private:
  KnownArguments ArgumentsAround(const TypeInInstance& declared) const;

  KnownArguments ArgumentsGivenTo(const NameScope& members,
                                  const TypeInInstance& named) const;

  const DataType& TypeDeclaredBy(const DataType& written,
                                 const NameScope& members) const;

  bool AreKnownToDiffer(const KnownArguments& a, const KnownArguments& b) const;

  bool AreOtherTypes(const TypeInInstance& a, const TypeInInstance& b) const;

  const ValueScopes& scopes_;
  const ConstantsOfDesign& design_;
};

}  // namespace delta
