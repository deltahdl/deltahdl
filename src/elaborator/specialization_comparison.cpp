#include "elaborator/specialization_comparison.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <tuple>
#include <unordered_map>

#include "common/source_loc.h"
#include "elaborator/argument_place.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/packed_levels.h"
#include "elaborator/type_eval.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

auto PlaceOf(const DataType& declared) {
  const SourceLoc& at = declared.decl_loc;
  return std::make_tuple(at.file_id, at.line, at.column);
}

bool IsDeclaredBody(const DataType& type) {
  return type.kind == DataTypeKind::kStruct ||
         type.kind == DataTypeKind::kUnion || type.kind == DataTypeKind::kEnum;
}

bool IsResolved(const ScopedValue& type) {
  return type.written != nullptr || !type.std_class.empty();
}

bool IsOtherValue(const std::optional<ParameterValue>& a,
                  const std::optional<ParameterValue>& b) {
  return a.has_value() && b.has_value() && *a != *b;
}

}  // namespace

const DataType& SpecializationComparison::TypeDeclaredBy(
    const DataType& written, const NameScope& members) const {
  const ScopedValue kDeclared = scopes_.TypeOf(written, members);
  return kDeclared.written == nullptr ? written : *kDeclared.written;
}

KnownArguments SpecializationComparison::ArgumentsGivenTo(
    const NameScope& members, const TypeInInstance& named) const {
  if (named.value.given == nullptr) return {};
  const ArgumentSurroundings kAtArguments =
      SurroundingsOf(*named.value.given_in, named.instance, scopes_, design_);
  ArgumentSurroundings in_class =
      SurroundingsOf(members, named.instance, scopes_, design_);
  const ClassDecl& cls = *members.cls;
  std::unordered_map<std::string_view, const DataType*> types;
  KnownArguments known{.instance = named.instance};
  for (std::size_t i = 0; i < cls.params.size(); ++i) {
    const auto& [kName, kDefaultValue] = cls.params[i];
    const DataType* arg = ArgumentFor(*named.value.given, i, kName);
    const bool kGiven = GivesArgument(arg);
    if (cls.type_param_names.contains(kName)) {
      known.types.push_back(kGiven ? scopes_.TypeOf(*arg, *named.value.given_in)
                                   : members.names.at(kName).value);
      types.emplace(kName, known.types.back().written);
      continue;
    }
    const ArgumentPlace kPlace(kGiven ? kAtArguments : in_class);
    const DataType& declared = cls.param_types[i];
    const auto kTyped = types.find(declared.type_name);
    const DataType& type = kTyped == types.end() || kTyped->second == nullptr
                               ? TypeDeclaredBy(declared, members)
                               : *kTyped->second;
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

KnownArguments SpecializationComparison::ArgumentsAround(
    const TypeInInstance& declared) const {
  const ScopedValue& value = declared.value;
  const SpecializedScope* const kResolved =
      value.written->origin.specialization;
  if (kResolved == nullptr) return ArgumentsGivenTo(*value.where, declared);
  KnownArguments known{
      .values = {kResolved->values.begin(), kResolved->values.end()},
      .instance = declared.instance};
  known.types.reserve(kResolved->types.size());
  for (const DataType& type : kResolved->types)
    known.types.push_back(scopes_.TypeOf(type, *value.where));
  return known;
}

bool SpecializationComparison::AreKnownToDiffer(const KnownArguments& a,
                                                const KnownArguments& b) const {
  for (std::size_t i = 0; i < std::min(a.values.size(), b.values.size()); ++i) {
    if (IsOtherValue(a.values[i], b.values[i])) return true;
  }
  for (std::size_t i = 0; i < std::min(a.types.size(), b.types.size()); ++i) {
    if (AreOtherTypes({a.types[i], a.instance}, {b.types[i], b.instance}))
      return true;
  }
  return false;
}

bool SpecializationComparison::AreOtherTypes(const TypeInInstance& a,
                                             const TypeInInstance& b) const {
  const ScopedValue& x = a.value;
  const ScopedValue& y = b.value;
  if (!IsResolved(x) || !IsResolved(y)) return false;
  if (x.dims != y.dims || x.cls != y.cls) return true;
  if (x.cls != nullptr) {
    return AreKnownToDiffer(ArgumentsGivenTo(scopes_.MembersOf(x), a),
                            ArgumentsGivenTo(scopes_.MembersOf(y), b));
  }
  if (x.written == nullptr || y.written == nullptr)
    return x.std_class != y.std_class;
  if (x.written->kind == y.written->kind && IsDeclaredBody(*x.written))
    return x.packed != y.packed || AreOtherDeclarations(a, b);
  if (IsPackedVector(*x.written) && IsPackedVector(*y.written)) {
    return AreOtherLevels(PackedLevelsOf(x, a.instance, scopes_, design_),
                          PackedLevelsOf(y, b.instance, scopes_, design_));
  }
  return !TypesMatch(*x.written, *y.written) ||
         (x.written->kind == DataTypeKind::kVirtualInterface &&
          x.written->type_name != y.written->type_name);
}

bool SpecializationComparison::AreOtherDeclarations(
    const TypeInInstance& a, const TypeInInstance& b) const {
  return PlaceOf(*a.value.written) != PlaceOf(*b.value.written) ||
         AreKnownToDiffer(ArgumentsAround(a), ArgumentsAround(b));
}

}  // namespace delta
