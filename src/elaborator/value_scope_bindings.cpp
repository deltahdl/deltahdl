#include <algorithm>
#include <cstddef>
#include <memory>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#include "elaborator/elaborator_items_params.h"
#include "elaborator/expression_spelling.h"
#include "elaborator/type_parameter_values.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

constexpr std::ptrdiff_t kMostThroughOneClass = 8;

using GivenTypes = std::unordered_map<std::string_view, DataType>;

bool GivesNothing(const DataType& given) {
  return given.kind == DataTypeKind::kImplicit &&
         given.type_ref_expr == nullptr;
}

std::vector<TypeParameter> TypeParametersOf(const ClassDecl& cls) {
  std::vector<TypeParameter> parameters;
  for (std::size_t i = 0; i < cls.params.size(); ++i) {
    const std::string_view kName = cls.params[i].first;
    if (cls.type_param_names.contains(kName))
      parameters.push_back({kName, &cls.param_types[i]});
  }
  return parameters;
}

std::vector<TypeParameter> TypeParametersOf(const ModuleDecl& decl) {
  std::vector<TypeParameter> parameters;
  for (std::size_t i = 0; i < decl.params.size(); ++i) {
    const std::string_view kName = decl.params[i].first;
    if (decl.type_param_names.contains(kName))
      parameters.push_back({kName, &decl.param_types[i]});
  }
  for (const ModuleItem* item : decl.items) {
    if (item->kind == ModuleItemKind::kParamDecl &&
        item->data_type.kind == DataTypeKind::kVoid) {
      parameters.push_back({item->name, &item->typedef_type});
    }
  }
  return parameters;
}

GivenTypes TypesGivenTo(const ClassDecl& cls,
                        const std::vector<DataType>& given) {
  GivenTypes types;
  for (std::size_t i = 0; i < given.size(); ++i) {
    const std::string_view kName = AssignedParameter(cls, given[i], i);
    if (cls.type_param_names.contains(kName) && !GivesNothing(given[i]))
      types.emplace(kName, given[i]);
  }
  return types;
}

GivenTypes TypesGivenTo(const ModuleDecl& decl,
                        const std::vector<DataType>& given) {
  const std::vector<std::string_view> kOverridable =
      OverridableParamNames(&decl);
  GivenTypes types;
  for (std::size_t i = 0; i < given.size(); ++i) {
    const std::string_view kWritten = given[i].param_arg_name;
    if (GivesNothing(given[i]) ||
        (kWritten.empty() && i >= kOverridable.size()))
      continue;
    types.emplace(kWritten.empty() ? kOverridable[i] : kWritten, given[i]);
  }
  return types;
}

std::vector<DataType> TypesWrittenOn(const ModuleItem& instance) {
  std::vector<DataType> given;
  given.reserve(instance.inst_params.size());
  for (const auto& [kName, kValue] : instance.inst_params) {
    DataType type;
    if (kValue != nullptr) type = TypeSpelledBy(kValue);
    type.param_arg_name = kName;
    given.push_back(std::move(type));
  }
  return given;
}

const DataType* DeclaredBody(const ScopedValue& value) {
  switch (value.kind) {
    case DataTypeKind::kStruct:
    case DataTypeKind::kUnion:
    case DataTypeKind::kEnum:
      return value.written;
    default:
      return nullptr;
  }
}

std::vector<const NameScope*> NamedThrough(const NameScope& from,
                                           const NameScope& generic) {
  const NameScope* at = &from;
  while (at != nullptr && at->named_through.empty()) at = at->outer;
  std::vector<const NameScope*> through;
  if (at != nullptr) through = at->named_through;
  through.push_back(&generic);
  return through;
}

std::ptrdiff_t TimesThrough(const NameScope& generic, const NameScope& scope) {
  return std::ranges::count(scope.named_through, &generic);
}

bool MayNeverEnd(const NameScope& specialization) {
  return TimesThrough(*specialization.named_through.back(), specialization) >
         kMostThroughOneClass;
}

void CopyMembers(const NameScope& generic, NameScope& members) {
  members = generic;
  members.is_bound = true;
  for (auto& [kName, symbol] : members.names) {
    if (symbol.where == &generic) symbol.where = &members;
  }
}

const NameScope* ScopeDeclaring(const ModuleDecl& nested,
                                const NameScope& from) {
  for (const NameScope* at = &from; at != nullptr; at = at->outer) {
    const auto kFound = at->names.find(nested.name);
    if (kFound != at->names.end() && kFound->second.nested_module == &nested)
      return at;
  }
  return nullptr;
}

bool KeepsItsScope(const NameScope& generic, const NameScope& outer) {
  return generic.outer == &outer && !outer.is_generate_block;
}

bool NamesItselfFrom(const NameScope& start, const NameScope& at) {
  if (at.named_through.empty()) return false;
  const NameScope& generic = *at.named_through.back();
  return TimesThrough(generic, at) - TimesThrough(generic, start) >
         kMostThroughOneClass;
}

}  // namespace

bool BaseClassClimb::NeverEnds(const NameScope& at) {
  if (start_ == nullptr) start_ = &at;
  if (&at == seen_ || NamesItselfFrom(*start_, at)) return true;
  if (++steps_ == steps_until_next_) {
    seen_ = &at;
    steps_ = 0;
    steps_until_next_ *= 2;
  }
  return false;
}

bool SameType(const ScopedValue& a, const ScopedValue& b) {
  return std::tie(a.kind, a.dims, a.packed, a.cls, a.inside, a.std_class) ==
             std::tie(b.kind, b.dims, b.packed, b.cls, b.inside, b.std_class) &&
         std::tie(a.referent.cls, a.referent.std_class, a.referent.inside) ==
             std::tie(b.referent.cls, b.referent.std_class,
                      b.referent.inside) &&
         DeclaredBody(a) == DeclaredBody(b);
}

static GivenSpecialization ArgumentsTheScopeLacks(const ScopedValue& type) {
  const bool kIsInterface = type.kind == DataTypeKind::kVirtualInterface;
  const bool kScopeHoldsAll =
      type.cls != nullptr && type.within == nullptr &&
      type.cls->params.size() == type.cls->type_param_names.size();
  if (kScopeHoldsAll) return {};
  return {.given = kIsInterface ? &type.written->type_params : type.given,
          .given_in = kIsInterface ? type.where : type.given_in,
          .members = nullptr,
          .within = type.within};
}

static bool IsInAClass(const NameScope* scope) {
  while (scope != nullptr && scope->cls == nullptr &&
         scope->header_of == nullptr) {
    scope = scope->outer;
  }
  return scope != nullptr;
}

bool ValueScopes::HaveOneMeaning(const GivenSpecialization& a,
                                 const GivenSpecialization& b) const {
  const auto kMeansAnother = [&](std::string_view name) {
    const NameScope* declared = Find(name, *a.given_in).where;
    return declared != Find(name, *b.given_in).where ||
           (a.within != b.within && IsInAClass(declared));
  };
  return std::ranges::equal(*a.given, *b.given, SameWriting) &&
         std::ranges::none_of(*a.given, [&](const DataType& type) {
           return AnyNameIn(type, kMeansAnother);
         });
}

bool ValueScopes::AreSameArguments(const std::vector<BoundValue>& a,
                                   const std::vector<BoundValue>& b) const {
  return std::ranges::equal(
      a, b, [this](const BoundValue& x, const BoundValue& y) {
        if (x.is_default && y.is_default) return true;
        if (!SameType(x.value, y.value)) return false;
        const GivenSpecialization kX = ArgumentsTheScopeLacks(x.value);
        const GivenSpecialization kY = ArgumentsTheScopeLacks(y.value);
        if (kX.given == nullptr || kY.given == nullptr)
          return kX.given == kY.given;
        return HaveOneMeaning(kX, kY);
      });
}

std::unique_ptr<BoundScope> ValueScopes::StartBinding(
    const NameScope& generic, const NameScope& outer) const {
  auto fresh = std::make_unique<BoundScope>();
  fresh->generic = &generic;
  fresh->outer = &outer;
  fresh->bound_before = bound_count_;
  return fresh;
}

void ValueScopes::Discard(std::unique_ptr<BoundScope> fresh) const {
  if (bound_count_ != fresh->bound_before)
    discarded_.push_back(std::move(fresh));
}

const NameScope& ValueScopes::Intern(std::unique_ptr<BoundScope> fresh) const {
  std::vector<std::unique_ptr<BoundScope>>& bound = bound_[fresh->generic];
  const auto kKnown = std::ranges::find_if(bound, [&](const auto& known) {
    return known->outer == fresh->outer &&
           AreSameArguments(known->values, fresh->values);
  });
  if (kKnown != bound.end()) {
    BoundScope& known = **kKnown;
    if (fresh->members.named_through.size() <
        known.members.named_through.size()) {
      known.header.named_through = fresh->header.named_through;
      known.members.named_through = fresh->members.named_through;
    }
    Discard(std::move(fresh));
    return known.members;
  }
  ++bound_count_;
  return bound.emplace_back(std::move(fresh))->members;
}

ScopedValue ValueScopes::DefaultOf(const DataType& type, const NameScope& into,
                                   const BoundScope& bound) const {
  const bool kOpen =
      std::ranges::any_of(open_defaults_, [&](const OpenDefault& open) {
        return open.type == &type && open.bound->outer == bound.outer &&
               AreSameArguments(open.bound->values, bound.values);
      });
  const bool kEndless =
      std::ranges::count(open_defaults_, &type, &OpenDefault::type) >
      kMostThroughOneClass;
  ScopedValue value;
  value.overridable = kOpen || kEndless;
  if (value.overridable) return value;
  open_defaults_.push_back({&type, &bound});
  value = TypeOf(type, into);
  open_defaults_.pop_back();
  return value;
}

void ValueScopes::BindTypes(const std::vector<TypeParameter>& parameters,
                            const GivenTypes& given, const NameScope& from,
                            NameScope& into, BoundScope& bound) const {
  for (const auto& [kName, kDefault] : parameters) {
    const auto kGiven = given.find(kName);
    const bool kReplaced = kGiven != given.end();
    ValueSymbol symbol;
    symbol.kind = SymbolKind::kType;
    symbol.value = kReplaced
                       ? TypeOf(bound.given.emplace_back(kGiven->second), from)
                       : DefaultOf(*kDefault, into, bound);
    into.names.insert_or_assign(kName, symbol);
    bound.values.push_back({.value = symbol.value, .is_default = !kReplaced});
  }
}

const NameScope* ValueScopes::ClassDeclaredIn(const ClassDecl& cls,
                                              const NameScope& outer) const {
  const NameScope& generic = ClassScope(cls);
  if (!binds_) return &generic;
  if (!cls.type_param_names.empty()) return nullptr;
  if (KeepsItsScope(generic, outer)) return &generic;
  auto fresh = StartBinding(generic, outer);
  CopyMembers(generic, fresh->members);
  fresh->members.outer = &outer;
  return &Intern(std::move(fresh));
}

std::unique_ptr<BoundScope> ValueScopes::StartSpecialization(
    const ValueSymbol& named, const NameScope& from) const {
  const ClassDecl& cls = *named.cls;
  const NameScope& generic = ClassScope(cls);
  auto fresh = StartBinding(generic, *named.where);
  fresh->header.outer = named.where;
  fresh->header.header_of = &cls;
  fresh->header.named_through = NamedThrough(from, generic);
  for (const auto& [kName, kDefault] : cls.params) {
    ValueSymbol& symbol = fresh->header.names[kName];
    symbol = generic.names.at(kName);
    symbol.where = &fresh->header;
  }
  return fresh;
}

const NameScope& ValueScopes::FinishSpecialization(
    std::unique_ptr<BoundScope> fresh) const {
  CopyMembers(*fresh->generic, fresh->members);
  fresh->members.outer = &fresh->header;
  fresh->members.named_through = fresh->header.named_through;
  for (const TypeParameter& parameter :
       TypeParametersOf(*fresh->header.header_of)) {
    fresh->members.names[parameter.name] =
        fresh->header.names.at(parameter.name);
  }
  return Intern(std::move(fresh));
}

const NameScope* ValueScopes::SpecializationOf(
    const ValueSymbol& named, const AppliedArguments& arguments) const {
  const ClassDecl& cls = *named.cls;
  if (cls.type_param_names.empty()) return ClassDeclaredIn(cls, *named.where);
  if (arguments.names_prefix) {
    const NameScope* at = &arguments.where;
    while (at != nullptr && at->cls != &cls && at->header_of != &cls)
      at = at->outer;
    if (at != nullptr) return at->members == nullptr ? at : at->members;
  }
  auto fresh = StartSpecialization(named, arguments.where);
  BindTypes(TypeParametersOf(cls), TypesGivenTo(cls, arguments.given),
            arguments.where, fresh->header, *fresh);
  if (std::ranges::any_of(fresh->values, [](const BoundValue& bound) {
        return bound.value.overridable;
      })) {
    Discard(std::move(fresh));
    return &FinishSpecialization(StartSpecialization(named, arguments.where));
  }
  const NameScope& members = FinishSpecialization(std::move(fresh));
  if (!MayNeverEnd(members) && listed_specializations_.insert(&members).second)
    specializations_.push_back(&members);
  return &members;
}

void ValueScopes::TakeArguments(const ValueSymbol& named,
                                const AppliedArguments& arguments,
                                ScopedValue& value) const {
  TakeReferent(arguments.given, arguments.where, value);
  if (binds_ && named.kind == SymbolKind::kClass)
    value.inside = SpecializationOf(named, arguments);
}

ScopedValue ValueScopes::ConnectionOf(const ModuleItem& instance,
                                      std::size_t index, std::string_view port,
                                      const NameScope& from) const {
  const Expr* written = nullptr;
  bool connected = false;
  for (std::size_t i = 0; i < instance.inst_ports.size(); ++i) {
    const auto& [kName, kActual] = instance.inst_ports[i];
    if (kName.empty() ? i != index : kName != port) continue;
    written = kActual;
    connected = true;
  }
  if (written == nullptr) {
    return !connected && instance.inst_wildcard ? ValueNamed(port, from)
                                                : ScopedValue{};
  }
  ScopedValue value = ValueOf(*written, from);
  if (value.inside == nullptr && written->kind == ExprKind::kMemberAccess)
    value = ValueOf(*written->lhs, from);
  return value;
}

void ValueScopes::BindInterfacePorts(const ModuleDecl& decl,
                                     const ModuleItem& instance,
                                     const NameScope& from,
                                     BoundScope& bound) const {
  for (std::size_t i = 0; i < decl.ports.size(); ++i) {
    const PortDecl& port = decl.ports[i];
    if (!port.is_interface_port &&
        ModuleNamed(port.data_type.type_name) == nullptr) {
      continue;
    }
    ValueSymbol symbol;
    symbol.kind = SymbolKind::kValue;
    symbol.value = ConnectionOf(instance, i, port.name, from);
    if (symbol.value.inside == nullptr) continue;
    bound.members.names.insert_or_assign(port.name, symbol);
    bound.values.push_back({.value = symbol.value, .is_default = false});
  }
}

const NameScope& ValueScopes::BindInstance(const ModuleDecl& decl,
                                           const GivenTypes& given,
                                           const ModuleItem* instance,
                                           const NameScope& from) const {
  const NameScope& generic = ModuleScope(decl);
  const NameScope* declaring = ScopeDeclaring(decl, from);
  auto fresh =
      StartBinding(generic, declaring == nullptr ? *generic.outer : *declaring);
  CopyMembers(generic, fresh->members);
  fresh->members.outer = fresh->outer;
  BindTypes(TypeParametersOf(decl), given, from, fresh->members, *fresh);
  if (instance == nullptr)
    fresh->members.named_through = NamedThrough(from, generic);
  else
    BindInterfacePorts(decl, *instance, from, *fresh);
  if (fresh->values.empty() && KeepsItsScope(generic, *fresh->outer))
    return generic;
  return Intern(std::move(fresh));
}

const NameScope& ValueScopes::InstanceScope(const ModuleDecl& decl,
                                            const ModuleItem* instance,
                                            const NameScope& from) const {
  const auto [kAt, kFresh] =
      instances_.try_emplace({instance, &from, &decl}, &ModuleScope(decl));
  if (kFresh) {
    kAt->second = &BindInstance(
        decl,
        TypesGivenTo(decl, instance == nullptr ? std::vector<DataType>{}
                                               : TypesWrittenOn(*instance)),
        instance, from);
  }
  return *kAt->second;
}

const NameScope* ValueScopes::InstanceNamed(const ValueSymbol& symbol) const {
  if (!binds_ || symbol.instance == nullptr) return ModuleNamed(symbol.module);
  const ModuleDecl* decl = ModuleDeclared(symbol.module, *symbol.where);
  return decl == nullptr
             ? nullptr
             : &InstanceScope(*decl, symbol.instance, *symbol.where);
}

const NameScope* ValueScopes::InterfaceNamed(const DataType& type,
                                             const NameScope& where) const {
  if (!binds_ || type.kind != DataTypeKind::kVirtualInterface)
    return ModuleNamed(type.type_name);
  const ModuleDecl* decl = ModuleDeclared(type.type_name, where);
  return decl == nullptr
             ? nullptr
             : &BindInstance(*decl, TypesGivenTo(*decl, type.type_params),
                             nullptr, where);
}

const NameScope& ValueScopes::OpenGenerateBlock(
    const std::vector<ModuleItem*>& items, std::string_view index,
    const NameScope& outer) const {
  const auto [kAt, kFresh] = generate_blocks_.try_emplace({&items, &outer});
  GenerateBlockScope& opened = kAt->second;
  if (kFresh) {
    opened.loop.outer = &outer;
    if (!index.empty()) DeclareOther(index, opened.loop);
    opened.block.outer = &opened.loop;
    opened.block.is_generate_block = true;
    DeclareItems(items, opened.block);
  }
  return opened.block;
}

}  // namespace delta
