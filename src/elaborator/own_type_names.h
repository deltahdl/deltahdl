#pragma once

#include <map>
#include <string_view>
#include <unordered_set>
#include <utility>

namespace delta {

class Arena;
class TypeNameWalk;
class ValueScopes;
struct ClassDecl;
struct CompilationUnit;

class OwnTypeNames {
 public:
  explicit OwnTypeNames(Arena& arena) : arena_(arena) {}

  void Give(const ClassDecl& cls, std::string_view name);

  std::string_view Of(const ClassDecl& cls, std::string_view name) const;

  bool GivenFor(std::string_view name) const { return names_.contains(name); }

  bool AnyGiven() const { return !own_.empty(); }

  void NameUses(const CompilationUnit& unit, ValueScopes& scopes,
                TypeNameWalk& walk) const;

  void NameParameters(ClassDecl& cls) const;

 private:
  Arena& arena_;
  std::map<std::pair<const ClassDecl*, std::string_view>, std::string_view>
      own_;
  std::unordered_set<std::string_view> names_;
};

}  // namespace delta
