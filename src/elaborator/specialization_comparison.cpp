#include "elaborator/specialization_comparison.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>

#include "elaborator/argument_place.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/type_eval.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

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
    const RtlirModule* instance) const {
  const ArgumentSurroundings kAtArguments =
      SurroundingsOf(*structure.given_in, instance, scopes_, design_);
  ArgumentSurroundings in_class =
      SurroundingsOf(*structure.where, instance, scopes_, design_);
  KnownArguments known;
  for (std::size_t i = 0; i < cls.params.size(); ++i) {
    const auto& [kName, kDefaultValue] = cls.params[i];
    const DataType* arg = ArgumentFor(*structure.given, i, kName);
    if (cls.type_param_names.contains(kName)) {
      known.types.push_back(TypeParamActual(&cls, i, arg));
      continue;
    }
    const bool kGiven = GivesArgument(arg);
    const ArgumentPlace kPlace(kGiven ? kAtArguments : in_class);
    const DataType& type = TypeDeclaredBy(cls.param_types[i], *structure.where);
    const std::optional<ParameterValue> kValue =
        kGiven ? ArgumentHeldBy(type, in_class.constants, *arg,
                                kAtArguments.constants)
               : ValueHeldBy(type, in_class.constants,
                             {kDefaultValue, in_class.constants});
    known.values.push_back(kValue);
    const std::optional<int64_t> kWhole = kValue.and_then(WholeNumberIn);
    if (kWhole) in_class.constants.insert_or_assign(kName, *kWhole);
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
  return ArgumentsGivenTo(
      *structure.where->cls, structure,
      structure.instance == nullptr ? elaborated : structure.instance);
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
