#include "elaborator/type_name_walk.h"

#include <algorithm>
#include <cstddef>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/type_parameter_values.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

const std::vector<DataType> kNoArguments;

bool GivesNothing(const DataType& given) {
  return given.kind == DataTypeKind::kImplicit &&
         given.type_ref_expr == nullptr;
}

const DataType& DefaultOf(const ClassDecl& cls, std::string_view name) {
  const auto kParameter = std::ranges::find(
      cls.params, name, &std::pair<std::string_view, Expr*>::first);
  return cls
      .param_types[static_cast<std::size_t>(kParameter - cls.params.begin())];
}

const std::vector<DataType>* GivenToScope(const DataType& type,
                                          std::string_view scope) {
  const auto kGiven =
      std::ranges::find(type.specialized_scopes, scope, &DataType::type_name);
  return kGiven == type.specialized_scopes.end() ? nullptr
                                                 : &kGiven->type_params;
}

}  // namespace

bool IsInterfaceBased(const TypeDefinition& definition) {
  return definition.item != nullptr &&
         !definition.item->typedef_ifc_port.empty();
}

bool WrittenBefore(const TypeDefinition& a, const TypeDefinition& b) {
  return a.scope == b.scope ? a.order < b.order : PrecedesInText(a.loc, b.loc);
}

void TypeDefinitions::Add(TypeDefinition definition) {
  definition.order = count_++;
  of_.emplace(definition.type, &all_.emplace_back(definition));
}

void TypeDefinitions::AddForward(std::string_view name, SourceLoc loc,
                                 const NameScope& scope) {
  forwards_.try_emplace({&scope, name}, TypeDefinition{.type = nullptr,
                                                       .name = name,
                                                       .loc = loc,
                                                       .scope = &scope,
                                                       .order = count_++,
                                                       .item = nullptr,
                                                       .is_parameter = false,
                                                       .class_members = nullptr,
                                                       .block_items = nullptr});
}

const TypeDefinition* TypeDefinitions::Of(const DataType* type) const {
  const auto kFound = of_.find(type);
  return kFound == of_.end() ? nullptr : kFound->second;
}

const TypeDefinition* TypeDefinitions::ForwardOf(std::string_view name,
                                                 const NameScope* scope) const {
  const auto kFound = forwards_.find({scope, name});
  return kFound == forwards_.end() ? nullptr : &kFound->second;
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
  ClassAtEnd(*start.type, {start.scope, nullptr, &start});
  return std::move(cycle_);
}

NamedType TypeNameWalk::NamedIn(const DataType& type,
                                const TypeDefinition& writer) {
  if (type.kind != DataTypeKind::kNamed || IsInterfaceBased(writer)) return {};
  visits_.assign(1, Visit{.type = writer.type,
                          .arguments = nullptr,
                          .depth = 0,
                          .shallowest = 0,
                          .through_forward = false});
  const Place kWriter{writer.scope, nullptr, &writer};
  const Step kNamed = NamedBy(PathOf(type), kWriter, kWriter);
  return {definitions_.Of(kNamed.type), kNamed.found_in,
          kNamed.cls.scope != nullptr};
}

const DataType& TypeNameWalk::Written(const DataType& type) {
  return type.type_ref_expr == nullptr ? type : *Spelled(*type.type_ref_expr);
}

void TypeNameWalk::Touch(std::size_t depth) {
  for (Visit& visit : visits_)
    visit.shallowest = std::min(visit.shallowest, depth);
}

void TypeNameWalk::TakeCycle(std::size_t first) {
  std::size_t least = static_cast<std::size_t>(-1);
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
  const bool kThroughForward = std::any_of(
      visits_.begin() + static_cast<std::ptrdiff_t>(before), visits_.end(),
      [](const Visit& v) { return v.through_forward; });
  visits_.resize(before);
  if (before > 0) visits_.back().through_forward |= kThroughForward;
}

bool TypeNameWalk::EnterVisit(const DataType& type, const Place& at) {
  const std::size_t kDepth = DepthOf(at);
  Touch(kDepth);
  for (std::size_t i = 0; i < visits_.size(); ++i) {
    if (visits_[i].type != &type) continue;
    if (visits_[i].arguments == at.arguments ||
        visits_[i].shallowest >= visits_[i].depth) {
      TakeCycle(i);
      return false;
    }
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

TypeNameWalk::Step TypeNameWalk::NamedBy(const std::vector<Segment>& path,
                                         const Place& at,
                                         const Place& given_at) {
  Step step = Bare(path[0], at, given_at);
  std::size_t next = 1;
  if (path.size() > 1 && step.type == nullptr && step.cls.scope == nullptr) {
    step = InPackage(path[0], path[1], given_at);
    next = 2;
  }
  for (; next < path.size(); ++next) {
    const Place kClass = ClassOf(step);
    if (kClass.scope == nullptr) return {};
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
  return symbol == nullptr
             ? Step{}
             : SymbolStep(name, *symbol, {&scope, nullptr, nullptr}, at);
}

bool TypeNameWalk::Reaches(const Place& from, std::string_view name,
                           const DataType* type,
                           const NameScope& found_in) const {
  const TypeDefinition* writer = from.written_in;
  if (writer == nullptr) return true;
  const TypeDefinition* target = definitions_.Of(type);
  if (target == nullptr || target->scope != &found_in)
    return writer->scope != &found_in || writer->name != name;
  if (WrittenBefore(*target, *writer)) return true;
  const TypeDefinition* forward = definitions_.ForwardOf(name, &found_in);
  return forward != nullptr && WrittenBefore(*forward, *writer);
}

TypeNameWalk::Step TypeNameWalk::Bare(const Segment& name, const Place& at,
                                      const Place& given_at) {
  for (Place here = at; here.scope != nullptr; here = Outward(here)) {
    if (here.scope->cls != nullptr) {
      const Step kMember = Member(name, here, given_at, true);
      if (kMember.found_in != nullptr) return kMember;
    } else {
      const ValueSymbol* symbol = scopes_.FindHere(name.name, *here.scope);
      if (symbol != nullptr &&
          Reaches(given_at, name.name, symbol->type, *here.scope)) {
        return SymbolStep(name, *symbol, here, given_at);
      }
    }
  }
  return {};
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
  if (definitions_.ForwardOf(name.name, symbol.where) != nullptr)
    visits_.back().through_forward = true;
  const Arguments* arguments =
      symbol.where == found_in.scope ? found_in.arguments : nullptr;
  if (symbol.kind == SymbolKind::kClass)
    return {
        nullptr, {}, OpenClass(name, symbol, arguments, from), symbol.where};
  if (symbol.kind != SymbolKind::kType)
    return {nullptr, {}, {}, found_in.scope};
  return {symbol.type,
          {symbol.where, arguments, definitions_.Of(symbol.type)},
          {},
          symbol.where};
}

TypeNameWalk::Step TypeNameWalk::ParameterStep(std::string_view name,
                                               const Place& cls) {
  const ClassDecl& decl = *cls.scope->cls;
  const Arguments* arguments = cls.arguments;
  if (arguments == nullptr) return {nullptr, {}, {}, cls.scope};
  const std::vector<DataType>& given = *arguments->given;
  for (std::size_t i = 0; i < given.size(); ++i) {
    if (AssignedParameter(decl, given[i], i) == name && !GivesNothing(given[i]))
      return {&given[i], arguments->given_at, {}, cls.scope};
  }
  Touch(arguments->depth - 1);
  const DataType& kDefault = DefaultOf(decl, name);
  return {&kDefault,
          {cls.scope, arguments, definitions_.Of(&kDefault)},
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
  if (cls.type_param_names.empty()) return {&members, outer, nullptr};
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
