#pragma once

#include <cstddef>
#include <deque>
#include <map>
#include <set>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "parser/ast_type.h"

namespace delta {

class ValueScopes;
struct ClassDecl;
struct Expr;
struct ModuleItem;
struct NameScope;
struct ValueSymbol;

inline constexpr auto kPlacedByText = static_cast<std::size_t>(-1);

struct TypeDefinition {
  DataType* type = nullptr;
  std::string_view name = {};
  SourceLoc loc = {};
  const NameScope* scope = nullptr;
  std::size_t order = 0;
  ModuleItem* item = nullptr;
  bool is_parameter = false;
};

bool IsForwardTypedef(const ModuleItem& item);

bool IsInterfaceBased(const TypeDefinition& definition);

bool WrittenBefore(const TypeDefinition& a, const TypeDefinition& b);

class TypeDefinitions {
 public:
  void Add(TypeDefinition definition);

  void AddForward(ModuleItem& item, const NameScope& scope);

  void ConformForwardsTo(const TypeDefinition& definition) const;

  void Rename(const TypeDefinition& definition, std::string_view name) const;

  const std::deque<TypeDefinition>& All() const { return all_; }

  const TypeDefinition* Of(const DataType* type) const;

  const TypeDefinition* ForwardOf(std::string_view name,
                                  const NameScope* scope) const;

  void AddClass(std::string_view name, const NameScope& scope);

  bool IsDeclaredBeside(std::string_view name, const NameScope& scope) const;

  void CountScopes(
      std::unordered_map<std::string_view, std::size_t>& declaring) const;

 private:
  std::deque<TypeDefinition> all_;
  std::unordered_map<const DataType*, const TypeDefinition*> of_;
  struct Forwards {
    TypeDefinition first;
    std::vector<ModuleItem*> items;
  };

  std::map<std::pair<const NameScope*, std::string_view>, Forwards> forwards_;
  std::unordered_map<std::string_view, std::unordered_set<const NameScope*>>
      declared_in_;
  std::size_t count_ = 0;
};

struct TypedefCycle {
  std::vector<const TypeDefinition*> members;
  bool through_forward = false;
  const TypeDefinition* named_too_early = nullptr;
};

struct NamedType {
  const TypeDefinition* definition = nullptr;
  const NameScope* scope = nullptr;
  bool is_class = false;
  bool is_object = false;
  const NameScope* seen_in = nullptr;
  const TypeDefinition* later = nullptr;
};

class TypeNameWalk {
 public:
  TypeNameWalk(const ValueScopes& scopes, const TypeDefinitions& definitions)
      : scopes_(scopes), definitions_(definitions) {}

  TypedefCycle CycleFrom(const TypeDefinition& start);

  NamedType NamedIn(const DataType& type, const TypeDefinition& writer);

  bool NamesClass(const TypeDefinition& definition);

  const NameScope* DeclaredFor(std::string_view name, const NameScope& reader);

  const DataType* Written(const DataType& type);

 private:
  struct Arguments;

  struct Place {
    const NameScope* scope = nullptr;
    const Arguments* arguments = nullptr;
    const TypeDefinition* written_in = nullptr;
  };

  struct Arguments {
    const ClassDecl* cls = nullptr;
    const std::vector<DataType>* given = nullptr;
    Place given_at = {};
    const Arguments* outer = nullptr;
    std::size_t depth = 0;
  };

  struct Segment {
    std::string_view name;
    const std::vector<DataType>* given = nullptr;
  };

  struct Step {
    const DataType* type = nullptr;
    Place at = {};
    Place cls = {};
    const NameScope* found_in = nullptr;
    const TypeDefinition* parameter = nullptr;
    const ValueSymbol* value = nullptr;
    const TypeDefinition* later = nullptr;
    const NameScope* seen_in = nullptr;
  };

  struct Visit {
    const DataType* type = nullptr;
    const Arguments* arguments = nullptr;
    std::size_t depth = 0;
    std::size_t least_depth = 0;
    bool through_forward = false;
  };

  static std::vector<Segment> PathOf(const DataType& type);

  static std::size_t DepthOf(const Place& at);

  Place Outward(const Place& at) const;

  bool EnterVisit(const DataType& type, const Place& at);

  void Touch(std::size_t depth);

  void TakeCycle(std::size_t first);

  void LeaveVisits(std::size_t before);

  void FollowHeld(Step step);

  bool FollowStep(Step& step, bool is_held);

  void FollowDims(const Step& step, bool is_held);

  void FollowParts(const DataType& type, const Place& at);

  void FollowMember(const StructMember& member, const Place& at);

  void FollowNamesIn(const Expr* e, const Place& at, bool is_held = true);

  void FollowName(const Expr& name, const Place& at, bool is_held);

  void FollowValue(std::string_view name, const Step& step);

  const TypeDefinition* DefinedIn(const NameScope& scope,
                                  std::string_view name) const;

  bool IsSizedAtRunTime(const Step& step);

  bool IsSizedAtRunTime(const std::vector<Expr*>& dims, const Place& at);

  bool NamesIndexType(const Expr& dim, const Place& at);

  const DataType& TypeOf(const StructMember& member);

  void Forget();

  Place ClassAtEnd(const DataType& type, Place at);

  Place ClassOf(const Step& step);

  Step Next(const DataType& type, const Place& at);

  static Step NotYetDeclared(const TypeDefinition* later);

  Step NamedBy(const std::vector<Segment>& path, const Place& at,
               const Place& given_at);

  Step Bare(const Segment& name, const Place& at, const Place& given_at);

  Step InPackage(const Segment& package, const Segment& name, const Place& at);

  Step Member(const Segment& name, Place cls, const Place& from, bool bare);

  Step SymbolStep(const Segment& name, const ValueSymbol& symbol,
                  const Place& found_in, const Place& from);

  Step ParameterStep(std::string_view name, const Place& cls);

  Place BaseOf(const Place& cls);

  Place OpenClass(const Segment& name, const ValueSymbol& symbol,
                  const Arguments* outer, const Place& from);

  const Arguments* Intern(const Arguments& arguments);

  bool Reaches(const Place& from, std::string_view name, const DataType* type,
               const NameScope& found_in) const;

  bool SeesParameter(std::string_view name, const Place& cls, const Place& from,
                     bool bare) const;

  const DataType* Spelled(const Expr& written);

  using ArgumentsKey =
      std::tuple<const ClassDecl*, const std::vector<DataType>*,
                 const NameScope*, const Arguments*, const Arguments*>;

  const ValueScopes& scopes_;
  const TypeDefinitions& definitions_;
  std::map<ArgumentsKey, Arguments> arguments_;
  std::unordered_map<const Expr*, DataType> spelled_;
  std::unordered_map<const StructMember*, DataType> of_member_;
  std::set<std::pair<const DataType*, const Arguments*>> acyclic_;
  std::vector<Visit> visits_;
  TypedefCycle cycle_;
};

}  // namespace delta
