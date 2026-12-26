#pragma once

#include <cstddef>
#include <deque>
#include <map>
#include <optional>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "parser/ast_type.h"

namespace delta {

class ValueScopes;
struct ClassDecl;
struct Expr;
struct NameScope;
struct ValueSymbol;

struct TypeDefinition {
  DataType* type = nullptr;
  std::string_view name = {};
  SourceLoc loc = {};
  const NameScope* scope = nullptr;
  std::size_t order = 0;
};

bool WrittenBefore(const TypeDefinition& a, const TypeDefinition& b);

class TypeDefinitions {
 public:
  void Add(DataType& type, std::string_view name, SourceLoc loc,
           const NameScope& scope);

  void AddForward(std::string_view name, SourceLoc loc, const NameScope& scope);

  const std::deque<TypeDefinition>& All() const { return all_; }

  const TypeDefinition* Of(const DataType* type) const;

  const TypeDefinition* ForwardOf(std::string_view name,
                                  const NameScope* scope) const;

 private:
  std::deque<TypeDefinition> all_;
  std::unordered_map<const DataType*, const TypeDefinition*> of_;
  std::map<std::pair<const NameScope*, std::string_view>, TypeDefinition>
      forwards_;
  std::size_t count_ = 0;
};

struct TypedefCycle {
  std::vector<const TypeDefinition*> members;
  bool through_forward = false;
};

class TypeNameWalk {
 public:
  TypeNameWalk(const ValueScopes& scopes, const TypeDefinitions& definitions)
      : scopes_(scopes), definitions_(definitions) {}

  TypedefCycle CycleFrom(const TypeDefinition& start);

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
  };

  struct Visit {
    const DataType* type = nullptr;
    const Arguments* arguments = nullptr;
    std::size_t depth = 0;
    std::size_t shallowest = 0;
    bool through_forward = false;
  };

  static std::vector<Segment> PathOf(const DataType& type);

  static std::size_t DepthOf(const Place& at);

  static Place Outward(const Place& at);

  bool EnterVisit(const DataType& type, const Place& at);

  void Touch(std::size_t depth);

  void TakeCycle(std::size_t first);

  void LeaveVisits(std::size_t before);

  Place ClassAtEnd(const DataType& type, Place at);

  Place ClassOf(const Step& step);

  Step Next(const DataType& type, const Place& at);

  Step NamedBy(const std::vector<Segment>& path, const Place& at,
               const Place& given_at);

  Step Bare(const Segment& name, const Place& at, const Place& given_at);

  Step InPackage(const Segment& package, const Segment& name, const Place& at);

  Step Member(const Segment& name, Place cls, const Place& from, bool bare);

  Step SymbolStep(const Segment& name, const ValueSymbol& symbol,
                  const Arguments* arguments, const Place& from);

  Step ParameterStep(std::string_view name, const Place& cls);

  Place BaseOf(const Place& cls);

  Place OpenClass(const Segment& name, const ValueSymbol& symbol,
                  const Arguments* outer, const Place& from);

  const Arguments* Intern(const Arguments& arguments);

  bool Reaches(const Place& from, const Segment& name,
               const ValueSymbol& symbol, const NameScope& found_in) const;

  const DataType* Spelled(const Expr& written);

  using ArgumentsKey =
      std::tuple<const ClassDecl*, const std::vector<DataType>*,
                 const NameScope*, const Arguments*, const Arguments*>;

  const ValueScopes& scopes_;
  const TypeDefinitions& definitions_;
  std::map<ArgumentsKey, Arguments> arguments_;
  std::unordered_map<const Expr*, DataType> spelled_;
  std::vector<Visit> visits_;
  TypedefCycle cycle_;
};

}  // namespace delta
