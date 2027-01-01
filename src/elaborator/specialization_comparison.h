#pragma once

#include <cstdint>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/arena.h"
#include "elaborator/argument_place.h"
#include "elaborator/packed_levels.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_type.h"

namespace delta {

struct Expr;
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

struct KnownSpecialization {
  KnownArguments arguments = {};
  ArgumentSurroundings inside = {};
  std::unordered_map<std::string_view, std::optional<std::int64_t>> declared =
      {};

  void Declare(std::string_view name, std::optional<std::int64_t> value);
};

struct WrittenArgument {
  const DataType& declared;
  const ScopedValue* given_type;
  const GivenSpecialization& written;
  const ArgumentSurroundings& place;
  const Expr* value;
};

class SpecializationComparison {
 public:
  SpecializationComparison(const ValueScopes& scopes,
                           const ConstantsOfDesign& design)
      : scopes_(scopes), design_(design) {}

  bool AreOtherDeclarations(const TypeInInstance& a,
                            const TypeInInstance& b) const;

  bool AreOtherTypes(const TypeInInstance& a, const TypeInInstance& b) const;

 private:
  KnownArguments ArgumentsAround(const TypeInInstance& declared) const;

  KnownSpecialization Specialize(const GivenSpecialization& written,
                                 const RtlirModule* instance) const;

  KnownSpecialization SpecializeDerived(const GivenSpecialization& written,
                                        const ArgumentSurroundings& around,
                                        const RtlirModule* instance,
                                        BaseClassClimb& climb) const;

  void TakeArguments(const GivenSpecialization& written,
                     const ArgumentSurroundings& around,
                     KnownSpecialization& known) const;

  void TakeInherited(const GivenSpecialization& written, BaseClassClimb& climb,
                     KnownSpecialization& known) const;

  void TakeLocalParameters(const GivenSpecialization& written,
                           KnownSpecialization& known) const;

  ArgumentSurroundings Around(const NameScope& place,
                              const GivenSpecialization* within,
                              const RtlirModule* instance) const;

  PlaceReader PlacesOf(const TypeInInstance& type) const;

  bool AreOtherDimensions(const TypeInInstance& a,
                          const TypeInInstance& b) const;

  std::optional<ParameterValue> ArgumentValue(
      const WrittenArgument& argument, const KnownSpecialization& known) const;

  bool AreKnownToDiffer(const KnownArguments& a, const KnownArguments& b) const;

  ScopedValue Typed(const TypeInInstance& type) const;

  bool AreOtherKnownTypes(const TypeInInstance& a,
                          const TypeInInstance& b) const;

  KnownArguments ArgumentsOfStdClass(const TypeInInstance& named) const;

  bool AreOtherStdClasses(const TypeInInstance& a,
                          const TypeInInstance& b) const;

  bool AreOtherWrittenTypes(const TypeInInstance& a,
                            const TypeInInstance& b) const;

  KnownArguments ArgumentsOfInterface(const TypeInInstance& named) const;

  bool AreOtherInterfaces(const TypeInInstance& a,
                          const TypeInInstance& b) const;

  const ValueScopes& scopes_;
  const ConstantsOfDesign& design_;
  mutable Arena operands_;
};

}  // namespace delta
