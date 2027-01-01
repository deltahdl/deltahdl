#include "elaborator/specialization_comparison.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/argument_place.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/operand_type.h"
#include "elaborator/packed_levels.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_levels.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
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

struct ParameterWritten {
  std::string_view name;
  const DataType& type;
  const Expr* value;
  bool is_type;
  bool is_local;
};

template <typename Declaration>
std::vector<ParameterWritten> HeaderParametersOf(const Declaration& decl) {
  std::vector<ParameterWritten> parameters;
  parameters.reserve(decl.params.size());
  for (std::size_t i = 0; i < decl.params.size(); ++i) {
    parameters.push_back(
        {.name = decl.params[i].first,
         .type = decl.param_types[i],
         .value = decl.params[i].second,
         .is_type = decl.type_param_names.contains(decl.params[i].first),
         .is_local = false});
  }
  return parameters;
}

std::vector<ParameterWritten> ParametersOf(const NameScope& members) {
  if (members.cls != nullptr) return HeaderParametersOf(*members.cls);
  const ModuleDecl& decl = *members.module;
  std::vector<ParameterWritten> parameters = HeaderParametersOf(decl);
  for (ParameterWritten& parameter : parameters) {
    parameter.is_local = decl.localparam_port_names.contains(parameter.name);
  }
  for (const ModuleItem* item : decl.items) {
    if (item->kind != ModuleItemKind::kParamDecl) continue;
    parameters.push_back(
        {.name = item->name,
         .type = item->data_type,
         .value = item->init_expr,
         .is_type = item->data_type.kind == DataTypeKind::kVoid,
         .is_local = item->is_localparam || decl.has_param_port_list});
  }
  return parameters;
}

DataType NamedType(std::string_view name) {
  DataType named;
  named.kind = DataTypeKind::kNamed;
  named.type_name = name;
  return named;
}

void ForgetWidthOfLocals(const ArgumentSurroundings& place, const Expr* value,
                         std::optional<ParameterValue>& held) {
  const bool kNamesALocal =
      std::ranges::any_of(place.locals, [value](std::string_view name) {
        return ExprContainsIdent(value, name);
      });
  if (held && kNamesALocal) held->width_taken = 0;
}

std::optional<std::int64_t> WholeNumberHeldBy(
    const std::optional<ParameterValue>& value) {
  if (!value) return std::nullopt;
  const bool kFits = std::ranges::all_of(
      value->high_words, [](std::uint64_t word) { return word == 0; });
  return kFits ? WholeNumberIn(*value) : std::nullopt;
}

}  // namespace

std::optional<ParameterValue> SpecializationComparison::ArgumentValue(
    const WrittenArgument& argument, const KnownSpecialization& known) const {
  if (argument.value == nullptr) return std::nullopt;
  const DataType& declared = argument.declared;
  const NameScope& members = *argument.written.members;
  ScopedValue type = argument.given_type == nullptr
                         ? scopes_.TypeOf(declared, members)
                         : *argument.given_type;
  if (argument.given_type != nullptr && declared.packed_dim_left != nullptr) {
    type.packed += 1 + declared.extra_packed_dims.size();
    type.packed_over =
        scopes_.AddPackedOver(declared, members, type.packed_over);
  }
  type = Typed({type, known.arguments.instance});
  const DataType& element = type.written == nullptr ? declared : *type.written;
  const ValueWritten kWritten{argument.value, argument.place.constants};
  if (type.packed != 0 || IsPackedVector(element)) {
    const std::optional<ParamTypeShape> kShape = PackedShapeOf(
        type, ShapeOfParamType(element, known.inside.constants),
        [&](const NameScope& place) {
          return &place == &members ? known.inside
                                    : Around(place, argument.written.within,
                                             known.arguments.instance);
        });
    const ArgumentPlace kPlace(argument.place);
    return kShape.and_then([&kWritten](const ParamTypeShape& shape) {
      return ValueHeldIn(shape, kWritten);
    });
  }
  const ArgumentPlace kPlace(argument.place);
  std::optional<ParameterValue> held =
      ValueHeldBy(element, known.inside.constants, kWritten);
  ForgetWidthOfLocals(argument.place, argument.value, held);
  return held;
}

void KnownSpecialization::Declare(std::string_view name,
                                  std::optional<std::int64_t> value) {
  declared.insert_or_assign(name, value);
  inside.locals.insert(name);
  inside.constants.erase(name);
  if (value) inside.constants.emplace(name, *value);
}

ArgumentSurroundings SpecializationComparison::Around(
    const NameScope& place, const GivenSpecialization* within,
    const RtlirModule* instance) const {
  if (place.cls == nullptr)
    return SurroundingsOf(place, instance, scopes_, design_);
  const GivenSpecialization kUnknown{.given = nullptr,
                                     .given_in = nullptr,
                                     .members = &place,
                                     .within = nullptr};
  const GivenSpecialization* known = NearestOf(place, within);
  return Specialize(known == nullptr ? kUnknown : *known, instance).inside;
}

void SpecializationComparison::TakeArguments(const GivenSpecialization& written,
                                             const ArgumentSurroundings& around,
                                             KnownSpecialization& known) const {
  std::unordered_map<std::string_view, std::size_t> types;
  std::size_t place = 0;
  for (const ParameterWritten& parameter : ParametersOf(*written.members)) {
    const DataType* arg =
        parameter.is_local
            ? nullptr
            : ArgumentFor(*written.given, place++, parameter.name);
    const bool kGiven = GivesArgument(arg);
    if (parameter.is_type) {
      types.emplace(parameter.name, known.arguments.types.size());
      known.arguments.types.push_back(
          kGiven
              ? scopes_.TypeStandingIn(*arg, *written.given_in, written.within)
              : scopes_.TypeOf(NamedType(parameter.name), *written.members));
      continue;
    }
    const auto kTyped = types.find(parameter.type.type_name);
    NameOfValue name;
    known.arguments.values.push_back(ArgumentValue(
        {.declared = parameter.type,
         .given_type = kTyped == types.end()
                           ? nullptr
                           : &known.arguments.types[kTyped->second],
         .written = written,
         .place = kGiven ? around : known.inside,
         .value = kGiven ? ValueGivenBy(*arg, name) : parameter.value},
        known));
    known.Declare(parameter.name,
                  WholeNumberHeldBy(known.arguments.values.back()));
  }
}

void SpecializationComparison::TakeInherited(const GivenSpecialization& written,
                                             BaseClassClimb& climb,
                                             KnownSpecialization& known) const {
  if (written.members->cls->base_class.empty() ||
      climb.NeverEnds(*written.members)) {
    return;
  }
  ScopedValue base = scopes_.BaseValueOf(*written.members);
  if (base.cls == nullptr) return;
  base.within = &scopes_.Keep(written);
  const KnownSpecialization kAbove = SpecializeDerived(
      WrittenIn(scopes_.MembersOf(base), base),
      base.given_in == written.members
          ? known.inside
          : Around(*base.given_in, base.within, known.arguments.instance),
      known.arguments.instance, climb);
  for (const auto& [kName, kValue] : kAbove.declared) {
    if (!written.members->names.contains(kName)) known.Declare(kName, kValue);
  }
}

KnownSpecialization SpecializationComparison::SpecializeDerived(
    const GivenSpecialization& written, const ArgumentSurroundings& around,
    const RtlirModule* instance, BaseClassClimb& climb) const {
  KnownSpecialization known{
      .arguments = {.instance = instance},
      .inside = SurroundingsOf(*written.members, instance, scopes_, design_)};
  if (written.given != nullptr) TakeArguments(written, around, known);
  if (written.members->cls != nullptr) {
    TakeInherited(written, climb, known);
    TakeLocalParameters(written, known);
  }
  return known;
}

void SpecializationComparison::TakeLocalParameters(
    const GivenSpecialization& written, KnownSpecialization& known) const {
  for (const ClassMember* member : written.members->cls->members) {
    if (!member->is_param) continue;
    known.Declare(member->name, WholeNumberHeldBy(ArgumentValue(
                                    {.declared = member->data_type,
                                     .given_type = nullptr,
                                     .written = written,
                                     .place = known.inside,
                                     .value = member->init_expr},
                                    known)));
  }
}

KnownSpecialization SpecializationComparison::Specialize(
    const GivenSpecialization& written, const RtlirModule* instance) const {
  BaseClassClimb climb;
  return SpecializeDerived(
      written,
      written.given_in == nullptr
          ? ArgumentSurroundings{}
          : Around(*written.given_in, written.within, instance),
      instance, climb);
}

PlaceReader SpecializationComparison::PlacesOf(
    const TypeInInstance& type) const {
  return [this, type](const NameScope& place) {
    const GivenSpecialization kOwn = WrittenIn(place, type.value);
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

ScopedValue SpecializationComparison::Typed(const TypeInInstance& type) const {
  ScopedValue typed = type.value;
  if (typed.operand == nullptr) return typed;
  std::optional<DataType> own =
      OperandType(typed, {scopes_, PlacesOf(type), operands_});
  typed.operand = nullptr;
  if (!own) return typed;
  typed.kind = own->kind;
  typed.written = operands_.Create<DataType>(std::move(*own));
  return typed;
}

bool SpecializationComparison::AreOtherTypes(const TypeInInstance& a,
                                             const TypeInInstance& b) const {
  const ScopedValue kA = Typed(a);
  const ScopedValue kB = Typed(b);
  return AreOtherKnownTypes({kA, a.instance}, {kB, b.instance});
}

bool SpecializationComparison::AreOtherKnownTypes(
    const TypeInInstance& a, const TypeInInstance& b) const {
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
    return AreOtherStdClasses(a, b);
  return AreOtherWrittenTypes(a, b);
}

KnownArguments SpecializationComparison::ArgumentsOfStdClass(
    const TypeInInstance& named) const {
  const ScopedValue& type = named.value;
  KnownArguments known{.instance = named.instance};
  if (type.given == nullptr) return known;
  known.types.reserve(type.given->size());
  for (const DataType& given : *type.given) {
    known.types.push_back(
        scopes_.TypeStandingIn(given, *type.given_in, type.within));
  }
  return known;
}

bool SpecializationComparison::AreOtherStdClasses(
    const TypeInInstance& a, const TypeInInstance& b) const {
  if (a.value.std_class != b.value.std_class) return true;
  const KnownArguments kA = ArgumentsOfStdClass(a);
  const KnownArguments kB = ArgumentsOfStdClass(b);
  return kA.types.size() != kB.types.size() || AreKnownToDiffer(kA, kB);
}

bool SpecializationComparison::AreOtherWrittenTypes(
    const TypeInInstance& a, const TypeInInstance& b) const {
  const ScopedValue& x = a.value;
  const ScopedValue& y = b.value;
  if (x.written->kind == y.written->kind && IsDeclaredBody(*x.written))
    return x.packed != y.packed || AreOtherDeclarations(a, b);
  if (IsPackedVector(*x.written) && IsPackedVector(*y.written)) {
    return AreOtherLevels(PackedLevelsOf(x, PlacesOf(a)),
                          PackedLevelsOf(y, PlacesOf(b)));
  }
  if (x.written->kind == DataTypeKind::kVirtualInterface &&
      y.written->kind == DataTypeKind::kVirtualInterface)
    return AreOtherInterfaces(a, b);
  return !TypesMatch(*x.written, *y.written);
}

KnownArguments SpecializationComparison::ArgumentsOfInterface(
    const TypeInInstance& named) const {
  const ScopedValue& type = named.value;
  return Specialize({.given = &type.written->type_params,
                     .given_in = type.where,
                     .members = type.inside,
                     .within = type.given == nullptr ? type.within
                                                     : &scopes_.Keep(WrittenIn(
                                                           *type.where, type))},
                    named.instance)
      .arguments;
}

bool SpecializationComparison::AreOtherInterfaces(
    const TypeInInstance& a, const TypeInInstance& b) const {
  const NameScope* x = a.value.inside;
  const NameScope* y = b.value.inside;
  if (x == nullptr || y == nullptr) return false;
  return x->module != y->module ||
         a.value.written->modport_name != b.value.written->modport_name ||
         AreKnownToDiffer(ArgumentsOfInterface(a), ArgumentsOfInterface(b));
}

bool SpecializationComparison::AreOtherDeclarations(
    const TypeInInstance& a, const TypeInInstance& b) const {
  return PlaceOf(*a.value.written) != PlaceOf(*b.value.written) ||
         AreKnownToDiffer(ArgumentsAround(a), ArgumentsAround(b));
}

}  // namespace delta
