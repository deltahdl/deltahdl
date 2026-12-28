#pragma once

#include <cstddef>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/type_name_paths.h"

namespace delta {

class Arena;
class SecondTypeNames;
class TypeNameWalk;
struct DataType;
struct Expr;
struct NamedType;
struct StructMember;
struct TypeDefinition;

struct TypeNamingTools {
  TypeNameWalk& walk;
  const ScopeNames& names;
  SecondTypeNames& second_names;
  Arena& arena;
};

class TypeNaming {
 public:
  explicit TypeNaming(const TypeNamingTools& tools) : tools_(tools) {}

  virtual ~TypeNaming() = default;

  TypeNaming(const TypeNaming&) = delete;

  TypeNaming& operator=(const TypeNaming&) = delete;

  void NameIn(DataType& type, const TypeDefinition& writer);

  void NameArgument(Expr* given, const TypeDefinition& writer);

 protected:
  virtual bool IsMistaken(std::string_view name,
                          const NamedType& named) const = 0;

  virtual bool IsReachedBy(const std::vector<std::string_view>& path) const = 0;

  virtual void Rename(Expr& name, std::string_view spelled,
                      const NamedType& named) const;

  std::vector<std::string_view> PathOf(const NamedType& named) const;

  void Visit(const TypeDefinition* definition);

  void VisitAgain() { visited_.clear(); }

  TypeNameWalk& Walk() const { return tools_.walk; }

  Arena& Storage() const { return tools_.arena; }

 private:
  void NameIn(StructMember& member, const TypeDefinition& writer);

  void NameIn(Expr* e, const TypeDefinition& writer);

  void NameType(DataType& type, const TypeDefinition& writer);

  void NameEnumBase(DataType& type, const TypeDefinition& writer);

  void NameInExpr(Expr& name, const TypeDefinition& writer, bool takes_class);

  NamedType Named(const DataType& type, const TypeDefinition& writer) const;

  bool TakesAnotherName(std::string_view name, const NamedType& named) const;

  TypeNamingTools tools_;
  std::size_t written_ = 0;
  std::unordered_set<const TypeDefinition*> visited_;
};

}  // namespace delta
