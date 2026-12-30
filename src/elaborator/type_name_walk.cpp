#include "elaborator/type_name_walk.h"

#include <algorithm>
#include <cstddef>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_names_in_expr.h"
#include "elaborator/type_parameter_values.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "parser/member_type.h"

namespace delta {

namespace {

const std::vector<DataType> kNoArguments;

bool GivesNothing(const DataType& given) {
  return given.kind == DataTypeKind::kImplicit &&
         given.type_ref_expr == nullptr;
}

template <typename Decl>
const DataType& DefaultOf(const Decl& decl, std::string_view name) {
  const auto kParameter = std::ranges::find(
      decl.params, name, &std::pair<std::string_view, Expr*>::first);
  return decl
      .param_types[static_cast<std::size_t>(kParameter - decl.params.begin())];
}

bool DeclaresTypeInHeader(const NameScope& scope, std::string_view name) {
  return scope.module != nullptr &&
         scope.module->type_param_names.contains(name);
}

const DataType* DeclaredType(const NameScope& scope, std::string_view name,
                             const ValueSymbol& symbol) {
  return DeclaresTypeInHeader(scope, name) ? &DefaultOf(*scope.module, name)
                                           : symbol.type;
}

const std::vector<DataType>* GivenToScope(const DataType& type,
                                          std::string_view scope) {
  const auto kGiven =
      std::ranges::find(type.specialized_scopes, scope, &DataType::type_name);
  return kGiven == type.specialized_scopes.end() ? nullptr
                                                 : &kGiven->type_params;
}

bool IsDeclaredIn(const NameScope& scope, std::string_view name,
                  const TypeDefinition& definition) {
  if (definition.scope == &scope) return true;
  const auto kFound = scope.names.find(name);
  return kFound != scope.names.end() && kFound->second.where == &scope;
}

}  // namespace

bool IsForwardTypedef(const ModuleItem& item) {
  return item.typedef_type.kind == DataTypeKind::kImplicit &&
         item.typedef_type.type_ref_expr == nullptr;
}

bool IsInterfaceBased(const TypeDefinition& definition) {
  return definition.item != nullptr &&
         !definition.item->typedef_ifc_port.empty();
}

bool WrittenBefore(const TypeDefinition& a, const TypeDefinition& b) {
  return a.scope == b.scope && b.order != kPlacedByText
             ? a.order < b.order
             : PrecedesInText(a.loc, b.loc);
}

void TypeDefinitions::Add(TypeDefinition definition) {
  definition.order = count_++;
  declared_in_[definition.name].insert(definition.scope);
  of_.emplace(definition.type, &all_.emplace_back(definition));
}

void TypeDefinitions::AddForward(ModuleItem& item, const NameScope& scope) {
  const auto [kAt, kFresh] = forwards_.try_emplace({&scope, item.name});
  if (kFresh) {
    kAt->second.first = {.type = nullptr,
                         .name = item.name,
                         .loc = item.loc,
                         .scope = &scope,
                         .order = count_++,
                         .item = nullptr,
                         .is_parameter = false};
  }
  kAt->second.items.push_back(&item);
}

void TypeDefinitions::ConformForwardsTo(
    const TypeDefinition& definition) const {
  const auto kFound = forwards_.find({definition.scope, definition.name});
  if (kFound == forwards_.end()) return;
  for (ModuleItem* forward : kFound->second.items) {
    if (forward->forward_type_kind != DataTypeKind::kImplicit)
      forward->forward_type_kind = definition.type->kind;
  }
}

void TypeDefinitions::Rename(const TypeDefinition& definition,
                             std::string_view name) const {
  definition.item->name = name;
  const auto kFound = forwards_.find({definition.scope, definition.name});
  if (kFound == forwards_.end()) return;
  for (ModuleItem* forward : kFound->second.items) forward->name = name;
}

void TypeDefinitions::AddClass(std::string_view name, const NameScope& scope) {
  declared_in_[name].insert(&scope);
}

bool TypeDefinitions::IsDeclaredBeside(std::string_view name,
                                       const NameScope& scope) const {
  const auto kFound = declared_in_.find(name);
  return kFound != declared_in_.end() &&
         kFound->second.size() > kFound->second.count(&scope);
}

void TypeDefinitions::CountScopes(
    std::unordered_map<std::string_view, std::size_t>& declaring) const {
  for (const auto& [kName, kScopes] : declared_in_)
    declaring[kName] += kScopes.size();
}

const TypeDefinition* TypeDefinitions::Of(const DataType* type) const {
  const auto kFound = of_.find(type);
  return kFound == of_.end() ? nullptr : kFound->second;
}

const TypeDefinition* TypeDefinitions::ForwardOf(std::string_view name,
                                                 const NameScope* scope) const {
  const auto kFound = forwards_.find({scope, name});
  return kFound == forwards_.end() ? nullptr : &kFound->second.first;
}

std::vector<TypeNameWalk::Segment> TypeNameWalk::PathOf(const DataType& type) {
  std::vector<Segment> path;
  path.reserve(type.outer_scope_names.size() + 2);
  for (const std::string_view kOuter : type.outer_scope_names)
    path.push_back({kOuter, GivenToScope(type, kOuter)});
  if (!type.scope_name.empty())
    path.push_back({type.scope_name, GivenToScope(type, type.scope_name)});
  const bool kOfTheScope =
      type.scope_param_assignment_written && !type.param_assignment_written;
  path.push_back({type.type_name, kOfTheScope ? nullptr : &type.type_params});
  return path;
}

std::size_t TypeNameWalk::DepthOf(const Place& at) {
  return at.arguments == nullptr ? 0 : at.arguments->depth;
}

TypeNameWalk::Place TypeNameWalk::Outward(const Place& at) const {
  const bool kLeavesArguments =
      at.arguments != nullptr && at.scope->cls == at.arguments->cls;
  const bool kLeavesPackage =
      at.scope->outer == nullptr && at.scope != &scopes_.Unit();
  return {kLeavesPackage ? &scopes_.Unit() : at.scope->outer,
          kLeavesArguments ? at.arguments->outer : at.arguments, at.written_in};
}

TypedefCycle TypeNameWalk::CycleFrom(const TypeDefinition& start) {
  visits_.clear();
  cycle_ = {};
  FollowHeld({start.type, {start.scope, nullptr, &start}});
  if (!cycle_.members.empty()) Forget();
  return std::move(cycle_);
}

void TypeNameWalk::Forget() {
  acyclic_.clear();
  of_member_.clear();
  spelled_.clear();
  arguments_.clear();
}

void TypeNameWalk::FollowHeld(Step step) {
  if (!cycle_.members.empty()) return;
  const std::size_t kBefore = visits_.size();
  std::size_t followed_whole = kBefore;
  bool is_held = true;
  while (step.type != nullptr &&
         !acyclic_.contains({step.type, step.at.arguments})) {
    if (!EnterVisit(*step.type, step.at)) {
      if (cycle_.members.empty()) visits_.resize(kBefore);
      return;
    }
    if (is_held) followed_whole = visits_.size();
    is_held = FollowStep(step, is_held);
    if (!cycle_.members.empty()) return;
  }
  for (std::size_t i = kBefore; i < followed_whole; ++i)
    acyclic_.emplace(visits_[i].type, visits_[i].arguments);
  visits_.resize(kBefore);
}

bool TypeNameWalk::FollowStep(Step& step, bool is_held) {
  const bool kIsHeld = is_held && !IsSizedAtRunTime(step);
  FollowDims(step, kIsHeld);
  if (kIsHeld) FollowParts(*step.type, step.at);
  if (!cycle_.members.empty()) return kIsHeld;
  const std::string_view kName = step.type->type_name;
  step = Next(*step.type, step.at);
  if (kIsHeld && step.value != nullptr) FollowValue(kName, step);
  return kIsHeld;
}

void TypeNameWalk::FollowDims(const Step& step, bool is_held) {
  const TypeDefinition* definition = definitions_.Of(step.type);
  if (definition == nullptr || definition->item == nullptr) return;
  for (const Expr* dim : definition->item->unpacked_dims)
    FollowNamesIn(dim, step.at, is_held);
}

void TypeNameWalk::FollowParts(const DataType& type, const Place& at) {
  for (const Expr* part :
       {type.type_ref_expr, type.packed_dim_left, type.packed_dim_right,
        type.enum_base_name_dim_left, type.enum_base_name_dim_right})
    FollowNamesIn(part, at);
  for (const auto& [kLeft, kRight] : type.extra_packed_dims) {
    FollowNamesIn(kLeft, at);
    FollowNamesIn(kRight, at);
  }
  for (const StructMember& member : type.struct_members)
    FollowMember(member, at);
}

void TypeNameWalk::FollowMember(const StructMember& member, const Place& at) {
  if (!cycle_.members.empty()) return;
  const bool kIsHeld = !IsSizedAtRunTime(member.unpacked_dims, at);
  for (const Expr* dim : member.unpacked_dims) FollowNamesIn(dim, at, kIsHeld);
  if (kIsHeld) FollowHeld({&TypeOf(member), at});
}

void TypeNameWalk::FollowNamesIn(const Expr* e, const Place& at, bool is_held) {
  VisitTypeNamesIn(
      e,
      {.name =
           [&](const Expr& name, bool is_prefix) {
             if (!is_prefix) FollowName(name, at, is_held);
           },
       .argument = [&](const Expr* given) { FollowNamesIn(given, at, false); },
       .type = [&](const DataType& type) { FollowHeld({&type, at}); }});
}

void TypeNameWalk::FollowName(const Expr& name, const Place& at, bool is_held) {
  if (!cycle_.members.empty()) return;
  const auto [kAt, kFresh] = spelled_.try_emplace(&name);
  if (kFresh) kAt->second = TypeNamedByExpr(name);
  const DataType& named = kAt->second;
  const TypeDefinition* later = named.kind == DataTypeKind::kNamed
                                    ? NamedBy(PathOf(named), at, at).later
                                    : nullptr;
  if (later != nullptr) {
    cycle_.members = {at.written_in};
    cycle_.named_too_early = later;
  } else if (is_held) {
    FollowHeld({&named, at});
  }
}

void TypeNameWalk::FollowValue(std::string_view name, const Step& step) {
  const ValueSymbol& value = *step.value;
  const Arguments* arguments = step.at.arguments;
  if (value.constant == ConstantKind::kParameter && arguments != nullptr &&
      step.at.scope->cls == arguments->cls) {
    const std::vector<DataType>& given = *arguments->given;
    for (std::size_t i = 0; i < given.size(); ++i) {
      if (AssignedParameter(*arguments->cls, given[i], i) == name) {
        FollowHeld({&given[i], arguments->given_at});
        return;
      }
    }
  }
  if (value.constant != ConstantKind::kNone) {
    FollowNamesIn(value.constant_value, step.at);
  } else if (value.kind == SymbolKind::kData &&
             !IsSizedAtRunTime(*value.written_dims, step.at)) {
    for (const Expr* dim : *value.written_dims) FollowNamesIn(dim, step.at);
    FollowHeld({value.type, step.at});
  }
}

bool TypeNameWalk::IsSizedAtRunTime(const Step& step) {
  const TypeDefinition* definition = definitions_.Of(step.type);
  return definition != nullptr && definition->item != nullptr &&
         IsSizedAtRunTime(definition->item->unpacked_dims, step.at);
}

bool TypeNameWalk::IsSizedAtRunTime(const std::vector<Expr*>& dims,
                                    const Place& at) {
  return std::ranges::any_of(dims, [&](const Expr* dim) {
    return dim == nullptr || IsQueueDim(dim) || NamesIndexType(*dim, at);
  });
}

bool TypeNameWalk::NamesIndexType(const Expr& dim, const Place& at) {
  if (dim.kind == ExprKind::kTypeRef || dim.text == "*") return true;
  const DataType& written = *Spelled(dim);
  if (written.kind != DataTypeKind::kNamed)
    return written.kind != DataTypeKind::kImplicit;
  const Step kNamed = NamedBy(PathOf(written), at, at);
  return kNamed.type != nullptr || kNamed.cls.scope != nullptr ||
         kNamed.parameter != nullptr;
}

const DataType& TypeNameWalk::TypeOf(const StructMember& member) {
  if (member.nested_type != nullptr) return *member.nested_type;
  const auto [kAt, kFresh] = of_member_.try_emplace(&member);
  if (kFresh) kAt->second = TypeOfMember(member);
  return kAt->second;
}

NamedType TypeNameWalk::NamedIn(const DataType& type,
                                const TypeDefinition& writer) {
  if (type.kind != DataTypeKind::kNamed || IsInterfaceBased(writer)) return {};
  visits_.assign(1, Visit{.type = writer.type,
                          .arguments = nullptr,
                          .depth = 0,
                          .least_depth = 0,
                          .through_forward = false});
  const Place kWriter{writer.scope, nullptr, &writer};
  const Step kNamed = NamedBy(PathOf(type), kWriter, kWriter);
  const TypeDefinition* definition = definitions_.Of(kNamed.type);
  if (definition == nullptr) definition = kNamed.parameter;
  return {.definition = definition,
          .scope = kNamed.found_in,
          .is_class = kNamed.cls.scope != nullptr,
          .is_object = kNamed.value != nullptr,
          .seen_in = kNamed.seen_in,
          .later = kNamed.later};
}

bool TypeNameWalk::NamesClass(const TypeDefinition& definition) {
  visits_.assign(1, Visit{});
  const Place kEnd =
      ClassAtEnd(*definition.type, {definition.scope, nullptr, &definition});
  cycle_ = {};
  return kEnd.scope != nullptr;
}

const NameScope* TypeNameWalk::DeclaredFor(std::string_view name,
                                           const NameScope& reader) {
  visits_.assign(1, Visit{});
  const Place kReader{&reader, nullptr, nullptr};
  return Bare({name, nullptr}, kReader, kReader).found_in;
}

const DataType* TypeNameWalk::Written(const DataType& type) {
  return type.type_ref_expr == nullptr ? &type : Spelled(*type.type_ref_expr);
}

void TypeNameWalk::Touch(std::size_t depth) {
  visits_.back().least_depth = std::min(visits_.back().least_depth, depth);
}

void TypeNameWalk::TakeCycle(std::size_t first) {
  auto least = static_cast<std::size_t>(-1);
  for (std::size_t i = first; i < visits_.size(); ++i) {
    cycle_.through_forward |= visits_[i].through_forward;
    if (definitions_.Of(visits_[i].type) != nullptr)
      least = std::min(least, visits_[i].depth);
  }
  for (std::size_t i = first; i < visits_.size(); ++i) {
    const TypeDefinition* member = definitions_.Of(visits_[i].type);
    if (member != nullptr && visits_[i].depth == least)
      cycle_.members.push_back(member);
  }
}

void TypeNameWalk::LeaveVisits(std::size_t before) {
  bool through_forward = false;
  auto least_depth = static_cast<std::size_t>(-1);
  for (std::size_t i = before; i < visits_.size(); ++i) {
    through_forward |= visits_[i].through_forward;
    least_depth = std::min(least_depth, visits_[i].least_depth);
  }
  visits_.resize(before);
  visits_.back().through_forward |= through_forward;
  Touch(least_depth);
}

bool TypeNameWalk::EnterVisit(const DataType& type, const Place& at) {
  const std::size_t kDepth = DepthOf(at);
  std::size_t shallowest = kDepth;
  std::size_t first = visits_.size();
  for (std::size_t i = visits_.size(); i-- > 0;) {
    shallowest = std::min(shallowest, visits_[i].least_depth);
    if (visits_[i].type == &type && (visits_[i].arguments == at.arguments ||
                                     shallowest >= visits_[i].depth))
      first = i;
  }
  if (first < visits_.size()) {
    TakeCycle(first);
    return false;
  }
  visits_.push_back({&type, at.arguments, kDepth, kDepth, false});
  return true;
}

TypeNameWalk::Place TypeNameWalk::ClassAtEnd(const DataType& type, Place at) {
  const std::size_t kBefore = visits_.size();
  Step step{&type, at, {}, nullptr};
  while (step.type != nullptr) {
    if (!EnterVisit(*step.type, step.at)) return {};
    step = Next(*step.type, step.at);
    if (!cycle_.members.empty()) return {};
  }
  LeaveVisits(kBefore);
  return step.cls;
}

TypeNameWalk::Place TypeNameWalk::ClassOf(const Step& step) {
  return step.type == nullptr ? step.cls : ClassAtEnd(*step.type, step.at);
}

const DataType* TypeNameWalk::Spelled(const Expr& written) {
  if (written.type_value != nullptr) return written.type_value;
  const auto [kAt, kFresh] = spelled_.try_emplace(&written);
  if (kFresh) {
    const bool kTypeOperator = written.kind == ExprKind::kTypeRef;
    kAt->second = TypeSpelledBy(kTypeOperator ? written.lhs : &written);
  }
  return &kAt->second;
}

TypeNameWalk::Step TypeNameWalk::Next(const DataType& type, const Place& at) {
  if (type.type_ref_expr != nullptr)
    return {Spelled(*type.type_ref_expr), at, {}, nullptr};
  if (type.kind == DataTypeKind::kEnum && !type.enum_base_name.empty())
    return Bare({type.enum_base_name, nullptr}, at, at);
  if (type.kind != DataTypeKind::kNamed) return {};
  if (at.written_in != nullptr && IsInterfaceBased(*at.written_in)) return {};
  return NamedBy(PathOf(type), at, at);
}

TypeNameWalk::Step TypeNameWalk::NotYetDeclared(const TypeDefinition* later) {
  Step nothing;
  nothing.later = later;
  return nothing;
}

TypeNameWalk::Step TypeNameWalk::NamedBy(const std::vector<Segment>& path,
                                         const Place& at,
                                         const Place& given_at) {
  Step step = Bare(path[0], at, given_at);
  std::size_t next = 1;
  if (path.size() > 1 && step.type == nullptr && step.cls.scope == nullptr) {
    const TypeDefinition* const kLater = step.later;
    step = InPackage(path[0], path[1], given_at);
    if (step.found_in == nullptr) step.later = kLater;
    next = 2;
  }
  for (; next < path.size(); ++next) {
    const Place kClass = ClassOf(step);
    if (kClass.scope == nullptr) return NotYetDeclared(step.later);
    step = Member(path[next], kClass, given_at, false);
  }
  return step;
}

TypeNameWalk::Step TypeNameWalk::InPackage(const Segment& package,
                                           const Segment& name,
                                           const Place& at) {
  const NameScope& scope = package.name == "$unit"
                               ? scopes_.Unit()
                               : scopes_.PackageScope(package.name);
  const ValueSymbol* symbol = scopes_.FindHere(name.name, scope);
  if (symbol == nullptr) return {};
  Step found = SymbolStep(name, *symbol, {&scope, nullptr, nullptr}, at);
  found.seen_in = &scope;
  return found;
}

bool TypeNameWalk::Reaches(const Place& from, std::string_view name,
                           const DataType* type,
                           const NameScope& found_in) const {
  const TypeDefinition* writer = from.written_in;
  if (writer == nullptr) return true;
  const TypeDefinition* target = definitions_.Of(type);
  if (target == nullptr || !IsDeclaredIn(found_in, name, *target))
    return writer->scope != &found_in || writer->name != name;
  if (WrittenBefore(*target, *writer)) return true;
  const TypeDefinition* forward = definitions_.ForwardOf(name, target->scope);
  return forward != nullptr && WrittenBefore(*forward, *writer);
}

const TypeDefinition* TypeNameWalk::DefinedIn(const NameScope& scope,
                                              std::string_view name) const {
  if (scope.cls != nullptr && scope.cls->type_param_names.contains(name))
    return definitions_.Of(&DefaultOf(*scope.cls, name));
  const ValueSymbol* symbol = scopes_.FindHere(name, scope);
  return symbol == nullptr
             ? nullptr
             : definitions_.Of(DeclaredType(scope, name, *symbol));
}

TypeNameWalk::Step TypeNameWalk::Bare(const Segment& name, const Place& at,
                                      const Place& given_at) {
  const TypeDefinition* later = nullptr;
  for (Place here = at; here.scope != nullptr; here = Outward(here)) {
    if (here.scope->cls != nullptr) {
      Step member = Member(name, here, given_at, true);
      if (member.found_in != nullptr) {
        member.seen_in = member.found_in;
        return member;
      }
    } else {
      const ValueSymbol* symbol = scopes_.FindHere(name.name, *here.scope);
      if (symbol != nullptr &&
          Reaches(given_at, name.name,
                  DeclaredType(*here.scope, name.name, *symbol), *here.scope)) {
        Step found = SymbolStep(name, *symbol, here, given_at);
        found.seen_in = here.scope;
        return found;
      }
    }
    if (later == nullptr) later = DefinedIn(*here.scope, name.name);
  }
  return NotYetDeclared(later);
}

bool TypeNameWalk::SeesParameter(std::string_view name, const Place& cls,
                                 const Place& from, bool bare) const {
  const ClassDecl& decl = *cls.scope->cls;
  return decl.type_param_names.contains(name) &&
         (!bare || Reaches(from, name, &DefaultOf(decl, name), *cls.scope));
}

TypeNameWalk::Step TypeNameWalk::Member(const Segment& name, Place cls,
                                        const Place& from, bool bare) {
  std::unordered_set<const NameScope*> searched;
  while (cls.scope != nullptr && searched.insert(cls.scope).second) {
    if (SeesParameter(name.name, cls, from, bare))
      return ParameterStep(name.name, cls);
    const auto kFound = cls.scope->names.find(name.name);
    const bool kIsMember =
        kFound != cls.scope->names.end() &&
        !cls.scope->cls->type_param_names.contains(name.name);
    if (kIsMember &&
        (!bare || Reaches(from, name.name, kFound->second.type, *cls.scope))) {
      return SymbolStep(name, kFound->second, cls, from);
    }
    cls = BaseOf(cls);
  }
  return {};
}

TypeNameWalk::Step TypeNameWalk::SymbolStep(const Segment& name,
                                            const ValueSymbol& symbol,
                                            const Place& found_in,
                                            const Place& from) {
  if (DeclaresTypeInHeader(*found_in.scope, name.name)) {
    Step parameter;
    parameter.found_in = found_in.scope;
    parameter.parameter =
        definitions_.Of(&DefaultOf(*found_in.scope->module, name.name));
    return parameter;
  }
  if (definitions_.ForwardOf(name.name, symbol.where) != nullptr)
    visits_.back().through_forward = true;
  const Arguments* arguments =
      symbol.where == found_in.scope ? found_in.arguments : nullptr;
  if (symbol.kind == SymbolKind::kClass)
    return {
        nullptr, {}, OpenClass(name, symbol, arguments, from), symbol.where};
  if (symbol.kind != SymbolKind::kType)
    return {nullptr, {symbol.where, arguments}, {}, found_in.scope, nullptr,
            &symbol};
  return {symbol.type,
          {symbol.where, arguments, definitions_.Of(symbol.type)},
          {},
          symbol.where};
}

TypeNameWalk::Step TypeNameWalk::ParameterStep(std::string_view name,
                                               const Place& cls) {
  const ClassDecl& decl = *cls.scope->cls;
  const Arguments* arguments = cls.arguments;
  if (arguments == nullptr)
    return {
        nullptr, {}, {}, cls.scope, definitions_.Of(&DefaultOf(decl, name))};
  const std::vector<DataType>& given = *arguments->given;
  for (std::size_t i = 0; i < given.size(); ++i) {
    if (AssignedParameter(decl, given[i], i) == name && !GivesNothing(given[i]))
      return {&given[i], arguments->given_at, {}, cls.scope};
  }
  Touch(arguments->depth - 1);
  const DataType& fallback = DefaultOf(decl, name);
  return {&fallback,
          {cls.scope, arguments, definitions_.Of(&fallback)},
          {},
          cls.scope};
}

TypeNameWalk::Place TypeNameWalk::BaseOf(const Place& cls) {
  const ClassDecl& decl = *cls.scope->cls;
  if (decl.base_class.empty()) return {};
  if (decl.type_param_names.contains(decl.base_class))
    return ClassOf(ParameterStep(decl.base_class, cls));
  std::vector<Segment> path;
  if (!decl.base_class_scope.empty())
    path.push_back({decl.base_class_scope, &decl.base_class_scope_type_params});
  path.push_back({decl.base_class, &decl.base_class_type_params});
  Place outside = Outward(cls);
  outside.written_in = nullptr;
  return ClassOf(NamedBy(path, outside, {cls.scope, cls.arguments, nullptr}));
}

TypeNameWalk::Place TypeNameWalk::OpenClass(const Segment& name,
                                            const ValueSymbol& symbol,
                                            const Arguments* outer,
                                            const Place& from) {
  const ClassDecl& cls = *symbol.cls;
  const NameScope& members = scopes_.ClassScope(cls);
  if (cls.params.empty()) return {&members, outer, nullptr};
  if (name.given == nullptr) {
    for (Place at = from; at.scope != nullptr; at = Outward(at)) {
      if (at.scope->cls == &cls) return {at.scope, at.arguments, nullptr};
    }
  }
  return {&members,
          Intern({.cls = &cls,
                  .given = name.given == nullptr ? &kNoArguments : name.given,
                  .given_at = from,
                  .outer = outer,
                  .depth = 0}),
          nullptr};
}

const TypeNameWalk::Arguments* TypeNameWalk::Intern(
    const Arguments& arguments) {
  const Place& given_at = arguments.given_at;
  const auto [kAt, kFresh] =
      arguments_.try_emplace({arguments.cls, arguments.given, given_at.scope,
                              given_at.arguments, arguments.outer},
                             arguments);
  if (kFresh) {
    const std::size_t kOuter =
        arguments.outer == nullptr ? 0 : arguments.outer->depth;
    kAt->second.depth = 1 + std::max(DepthOf(given_at), kOuter);
  }
  return &kAt->second;
}

}  // namespace delta
