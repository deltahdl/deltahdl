#include "elaborator/specialization_comparison.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

ScopeMap ConstantsSeenBy(const ScopedValue& structure,
                         const RtlirModule* elaborated) {
  std::vector<std::string_view> hiding;
  const NameScope* at = structure.given_in;
  for (; at != nullptr && at->module == nullptr; at = at->outer) {
    for (const auto& [kName, kSymbol] : at->names) hiding.push_back(kName);
  }
  const RtlirModule* const kInstance =
      structure.instance == nullptr ? elaborated : structure.instance;
  ScopeMap constants;
  if (at == nullptr || kInstance == nullptr || at->module != kInstance->decl)
    return constants;
  BindModuleConstants(*kInstance, {}, constants);
  for (const std::string_view kName : hiding) constants.erase(kName);
  return constants;
}

bool IsOtherValue(const std::optional<ParameterValue>& a,
                  const std::optional<ParameterValue>& b) {
  return a.has_value() && b.has_value() && *a != *b;
}

bool IsOtherType(const DataType& a, const DataType& b) {
  return a.kind != DataTypeKind::kNamed && b.kind != DataTypeKind::kNamed &&
         !TypesMatch(a, b);
}

}  // namespace

const DataType& SpecializationComparison::TypeDeclaredBy(
    const DataType& written, const NameScope& members) const {
  const ScopedValue kDeclared = scopes_.TypeOf(written, members);
  return kDeclared.written == nullptr ? written : *kDeclared.written;
}

KnownArguments SpecializationComparison::ArgumentsGivenTo(
    const ClassDecl& cls, const ScopedValue& structure,
    const ScopeMap& constants) const {
  KnownArguments known;
  ScopeMap values;
  for (std::size_t i = 0; i < cls.params.size(); ++i) {
    const auto& [kName, kDefaultValue] = cls.params[i];
    const DataType* arg = ArgumentFor(*structure.given, i, kName);
    if (cls.type_param_names.contains(kName)) {
      known.types.push_back(TypeParamActual(&cls, i, arg));
      continue;
    }
    const DataType& type = TypeDeclaredBy(cls.param_types[i], *structure.where);
    const std::optional<ParameterValue> kValue =
        GivesArgument(arg) ? ArgumentHeldBy(type, values, *arg, constants)
                           : ValueHeldBy(type, values, {kDefaultValue, values});
    known.values.push_back(kValue);
    const std::optional<int64_t> kWhole = kValue.and_then(WholeNumberIn);
    if (kWhole) values[kName] = *kWhole;
  }
  return known;
}

KnownArguments SpecializationComparison::ArgumentsOf(
    const ScopedValue& structure, const RtlirModule* elaborated) const {
  const SpecializedScope* const kResolved =
      structure.written->origin.specialization;
  if (kResolved != nullptr) {
    return {.values = {kResolved->values.begin(), kResolved->values.end()},
            .types = kResolved->types};
  }
  if (structure.given == nullptr) return {};
  return ArgumentsGivenTo(*structure.where->cls, structure,
                          ConstantsSeenBy(structure, elaborated));
}

bool SpecializationComparison::AreKnownToDiffer(
    const ScopedValue& a, const ScopedValue& b,
    const RtlirModule* elaborated) const {
  const KnownArguments kA = ArgumentsOf(a, elaborated);
  const KnownArguments kB = ArgumentsOf(b, elaborated);
  for (std::size_t i = 0; i < std::min(kA.values.size(), kB.values.size());
       ++i) {
    if (IsOtherValue(kA.values[i], kB.values[i])) return true;
  }
  for (std::size_t i = 0; i < std::min(kA.types.size(), kB.types.size()); ++i) {
    if (IsOtherType(kA.types[i], kB.types[i])) return true;
  }
  return false;
}

}  // namespace delta
