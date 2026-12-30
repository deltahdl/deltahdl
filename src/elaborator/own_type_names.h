#pragma once

#include <cstddef>
#include <map>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace delta {

class Arena;
class TypeDefinitions;
class TypeNameWalk;
class ValueScopes;
struct ClassDecl;
struct CompilationUnit;
struct DataType;
struct NameScope;
struct TypeDefinition;
struct ValueSymbol;

class OwnTypeNames {
 public:
  explicit OwnTypeNames(Arena& arena) : arena_(arena) {}

  void Give(const ClassDecl& cls, std::string_view name);

  void Give(const TypeDefinition& definition);

  void KeepIn(const NameScope& members);

  std::string_view Of(const ClassDecl& cls, std::string_view name) const;

  std::string_view Of(const DataType* type) const;

  std::string_view Of(const ValueSymbol& symbol) const;

  std::string_view OfAnyClass(std::string_view name);

  bool GivenFor(std::string_view name) const { return names_.contains(name); }

  bool AnyGiven() const { return !names_.empty(); }

  void NameUses(const CompilationUnit& unit, ValueScopes& scopes,
                TypeNameWalk& walk);

  void NameParameters(ClassDecl& cls) const;

  void NameMembers(ClassDecl& cls) const;

  void NameTypedefs(const TypeDefinitions& definitions) const;

 private:
  std::string_view Next(std::string_view name);

  Arena& arena_;
  std::map<std::pair<const ClassDecl*, std::string_view>, std::string_view>
      own_;
  std::unordered_map<const DataType*, std::string_view> typedefs_;
  std::unordered_map<std::string_view, std::string_view> shared_;
  std::unordered_set<std::string_view> kept_;
  std::unordered_set<std::string_view> named_in_any_class_;
  std::size_t count_ = 0;
  std::unordered_set<std::string_view> names_;
};

}  // namespace delta
