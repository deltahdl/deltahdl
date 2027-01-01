#pragma once

#include <cstdint>
#include <optional>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_type.h"

namespace delta {

struct ClassDecl;
struct RtlirModule;

struct KnownArguments {
  std::vector<std::optional<int64_t>> values;
  std::vector<DataType> types;
};

class SpecializationComparison {
 public:
  explicit SpecializationComparison(const ValueScopes& scopes)
      : scopes_(scopes) {}

  bool AreKnownToDiffer(const ScopedValue& a, const ScopedValue& b,
                        const RtlirModule* elaborated) const;

 private:
  KnownArguments ArgumentsOf(const ScopedValue& structure,
                             const RtlirModule* elaborated) const;

  KnownArguments ArgumentsGivenTo(const ClassDecl& cls,
                                  const ScopedValue& structure,
                                  const ScopeMap& constants) const;

  const DataType& TypeDeclaredBy(const DataType& written,
                                 const NameScope& members) const;

  const ValueScopes& scopes_;
};

}  // namespace delta
