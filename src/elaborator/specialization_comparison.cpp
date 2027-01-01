#include "elaborator/specialization_comparison.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string_view>
#include <tuple>
#include <unordered_map>

#include "common/source_loc.h"
#include "elaborator/argument_place.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/packed_levels.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_levels.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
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
  if (!a || !b) return false;
  const bool kOtherWidth = a->width_taken != 0 && b->width_taken != 0 &&
                           a->width_taken != b->width_taken;
  return kOtherWidth || a->held != b->held || a->high_words != b->high_words;
}

struct DeclaredParameter {
  const DataType& type;
  const ScopeMap& constants;
};

std::optional<ParameterValue> ValueAt(const ArgumentSurroundings& place,
                                      const DeclaredParameter& parameter,
                                      const Expr* value) {
  const ArgumentPlace kPlace(place);
  std::optional<ParameterValue> held = ValueHeldBy(
      parameter.type, parameter.constants, {value, place.constants});
  const bool kNamesALocal =
      std::ranges::any_of(place.locals, [value](std::string_view name) {
        return ExprContainsIdent(value, name);
      });
  if (held && kNamesALocal) held->width_taken = 0;
  return held;
}

std::optional<std::int64_t> WholeNumberHeldBy(
    const std::optional<ParameterValue>& value) {
  const std::optional<std::int64_t> kWhole = value.and_then(WholeNumberIn);
  const bool kFits =
      kWhole && std::ranges::all_of(value->high_words, std::logical_not<>());
  return kFits ? kWhole : std::nullopt;
}

}  // namespace

const DataType& SpecializationComparison::TypeDeclaredBy(
    const DataType& written, const NameScope& members) const {
  const ScopedValue kDeclared = scopes_.TypeOf(written, members);
  return kDeclared.written == nullptr ? written : *kDeclared.written;
}

void KnownSpecialization::Declare(std::string_view name,
                                  std::optional<std::int64_t> value) {
  declared.insert_or_assign(name, value);
  inside.locals.insert(name);
  inside.constants.erase(name);
  if (value) inside.constants.emplace(name, *value);
}

ArgumentSurroundings SpecializationComparison::Around(
    const NameScope& place, const WrittenSpecialization* within,
    const RtlirModule* instance) const {
  if (place.cls == nullptr)
    return SurroundingsOf(place, instance, scopes_, design_);
  const WrittenSpecialization kUnknown{.given = nullptr,
                                       .given_in = nullptr,
                                       .members = &place,
                                       .within = nullptr};
  const WrittenSpecialization* known = NearestOf(place, within);
  return Specialize(known == nullptr ? kUnknown : *known, instance).inside;
}

void SpecializationComparison::TakeArguments(
    const WrittenSpecialization& written, const ArgumentSurroundings& around,
    KnownSpecialization& known) const {
  const ClassDecl& cls = *written.members->cls;
  std::unordered_map<std::string_view, const DataType*> types;
  for (std::size_t i = 0; i < cls.params.size(); ++i) {
    const auto& [kName, kDefaultValue] = cls.params[i];
    const DataType* arg = ArgumentFor(*written.given, i, kName);
    const bool kGiven = GivesArgument(arg);
    if (cls.type_param_names.contains(kName)) {
      known.arguments.types.push_back(
          kGiven
              ? scopes_.TypeStandingIn(*arg, *written.given_in, written.within)
              : written.members->names.at(kName).value);
      types.emplace(kName, known.arguments.types.back().written);
      continue;
    }
    const DataType& declared = cls.param_types[i];
    const auto kTyped = types.find(declared.type_name);
    const DataType& type = kTyped == types.end() || kTyped->second == nullptr
                               ? TypeDeclaredBy(declared, *written.members)
                               : *kTyped->second;
    const ArgumentSurroundings& place = kGiven ? around : known.inside;
    Expr name;
    const Expr* value = kGiven ? ValueGivenBy(*arg, name) : kDefaultValue;
    known.arguments.values.push_back(
        ValueAt(place, {type, known.inside.constants}, value));
    known.Declare(kName, WholeNumberHeldBy(known.arguments.values.back()));
  }
}

void SpecializationComparison::TakeInherited(
    const WrittenSpecialization& written, int derived,
    KnownSpecialization& known) const {
  if (written.members->cls->base_class.empty() || derived == kDeepestChain)
    return;
  ScopedValue base = scopes_.BaseValueOf(*written.members);
  if (base.cls == nullptr) return;
  base.within = &scopes_.Keep(written);
  const KnownSpecialization kAbove = SpecializeDerived(
      WrittenIn(scopes_.MembersOf(base), base),
      base.given_in == written.members
          ? known.inside
          : Around(*base.given_in, base.within, known.arguments.instance),
      known.arguments.instance, derived + 1);
  for (const auto& [kName, kValue] : kAbove.declared) {
    if (!written.members->names.contains(kName)) known.Declare(kName, kValue);
  }
}

KnownSpecialization SpecializationComparison::SpecializeDerived(
    const WrittenSpecialization& written, const ArgumentSurroundings& around,
    const RtlirModule* instance, int derived) const {
  KnownSpecialization known{
      .arguments = {.instance = instance},
      .inside = SurroundingsOf(*written.members, instance, scopes_, design_)};
  if (written.given != nullptr) TakeArguments(written, around, known);
  TakeInherited(written, derived, known);
  for (const ClassMember* member : written.members->cls->members) {
    if (!member->is_param) continue;
    known.Declare(member->name,
                  WholeNumberHeldBy(ValueAt(
                      known.inside, {member->data_type, known.inside.constants},
                      member->init_expr)));
  }
  return known;
}

KnownSpecialization SpecializationComparison::Specialize(
    const WrittenSpecialization& written, const RtlirModule* instance) const {
  return SpecializeDerived(
      written,
      written.given_in == nullptr
          ? ArgumentSurroundings{}
          : Around(*written.given_in, written.within, instance),
      instance, 0);
}

PlaceReader SpecializationComparison::PlacesOf(
    const TypeInInstance& type) const {
  return [this, type](const NameScope& place) {
    const WrittenSpecialization kOwn = WrittenIn(place, type.value);
    const bool kInItsClass =
        &place == type.value.where && type.value.given != nullptr;
    return Around(place, kInItsClass ? &kOwn : type.value.within,
                  type.instance);
  };
}

bool SpecializationComparison::AreOtherDimensions(
    const TypeInInstance& a, const TypeInInstance& b) const {
  const std::vector<UnpackedDimension>& of_a = a.value.unpacked;
  const std::vector<UnpackedDimension>& of_b = b.value.unpacked;
  return !std::ranges::equal(
      of_a, of_b, [&](const UnpackedDimension& x, const UnpackedDimension& y) {
        const UnpackedLevel kX = UnpackedLevelOf(x, scopes_, PlacesOf(a));
        const UnpackedLevel kY = UnpackedLevelOf(y, scopes_, PlacesOf(b));
        if (kX.kind != kY.kind || kX.index.has_value() != kY.index.has_value())
          return false;
        if (kX.index) {
          return !AreOtherTypes({*kX.index, a.instance},
                                {*kY.index, b.instance});
        }
        return !kX.bounds || !kY.bounds || *kX.bounds == *kY.bounds;
      });
}

KnownArguments SpecializationComparison::ArgumentsAround(
    const TypeInInstance& declared) const {
  const ScopedValue& value = declared.value;
  const SpecializedScope* const kResolved =
      value.written->origin.specialization;
  if (kResolved == nullptr) {
    return value.given == nullptr
               ? KnownArguments{}
               : Specialize(WrittenIn(*value.where, value), declared.instance)
                     .arguments;
  }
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
  const bool kBothWritten =
      x.unpacked.size() == x.dims && y.unpacked.size() == y.dims;
  if (kBothWritten && AreOtherDimensions(a, b)) return true;
  if (x.cls != nullptr) {
    return AreKnownToDiffer(
        Specialize(WrittenIn(scopes_.MembersOf(x), x), a.instance).arguments,
        Specialize(WrittenIn(scopes_.MembersOf(y), y), b.instance).arguments);
  }
  if (x.written == nullptr || y.written == nullptr)
    return x.std_class != y.std_class;
  if (x.written->kind == y.written->kind && IsDeclaredBody(*x.written))
    return x.packed != y.packed || AreOtherDeclarations(a, b);
  if (IsPackedVector(*x.written) && IsPackedVector(*y.written)) {
    return AreOtherLevels(PackedLevelsOf(x, PlacesOf(a)),
                          PackedLevelsOf(y, PlacesOf(b)));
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
