#pragma once

#include <cstddef>
#include <map>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "elaborator/type_name_paths.h"
#include "elaborator/type_name_walk.h"

namespace delta {

class Arena;
struct ClassMember;
struct ModuleItem;
struct NameScope;
struct Stmt;

struct DeclaringList {
  std::vector<ModuleItem*>* items = nullptr;
  std::vector<ClassMember*>* class_members = nullptr;
  std::vector<Stmt*>* stmts = nullptr;
  std::size_t* items_above_ports = nullptr;
};

using DeclaringLists = std::unordered_map<const NameScope*, DeclaringList>;

class SecondTypeNames {
 public:
  SecondTypeNames(const DeclaringLists& lists, const ScopeNames& names,
                  Arena& arena)
      : lists_(lists), names_(names), arena_(arena) {}

  std::string_view Of(const NamedType& named, std::string_view name);

  const NamedType* StandsFor(std::string_view second_name) const;

  bool AnyGiven() const { return !stand_for_.empty(); }

  void PutInPlace();

 private:
  struct Declared {
    ModuleItem* second = nullptr;
    const ModuleItem* first = nullptr;
    const NameScope* scope = nullptr;
  };

  ModuleItem* Declare(const NamedType& named, std::string_view name);

  void PutInPlace(const Declared& declared);

  const DeclaringLists& lists_;
  const ScopeNames& names_;
  Arena& arena_;
  std::map<std::pair<const NameScope*, std::string_view>, std::string_view>
      given_;
  std::unordered_map<std::string_view, NamedType> stand_for_;
  std::vector<Declared> declared_;
};

}  // namespace delta
