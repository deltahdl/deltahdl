#pragma once

#include <cstddef>
#include <cstdint>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace delta {

struct ClassDecl;
struct CompilationUnit;
struct DataType;
struct ModuleItem;

enum class ModuleItemKind : std::uint8_t;

enum class SiteKind : std::uint8_t { kModule, kUnit, kPackage };

struct TypeSite {
  const std::vector<ModuleItem*>* items = nullptr;
  std::size_t end = 0;
  SiteKind kind = SiteKind::kModule;
  const TypeSite* outer = nullptr;
  const std::unordered_map<std::string_view, DataType>* actuals = nullptr;
  const std::unordered_set<std::string_view>* type_parameters = nullptr;
};

struct FoundItem {
  const ModuleItem* item = nullptr;
  TypeSite site = {};
};

TypeSite UnitSite(const CompilationUnit& unit);

const ClassDecl* ClassIn(const CompilationUnit& unit, const TypeSite& site,
                         std::string_view name);

const ClassDecl* ScopedClass(const CompilationUnit& unit, const TypeSite& site,
                             std::string_view scope_name,
                             std::string_view name);

const ClassDecl* BaseClassIn(const CompilationUnit& among,
                             const ClassDecl& cls);

const CompilationUnit& UnitDeclaring(const ClassDecl& cls,
                                     const CompilationUnit& among);

TypeSite DeclaringSite(const ClassDecl& cls, const CompilationUnit& unit);

FoundItem NamedItemOf(const CompilationUnit& unit, const TypeSite& site,
                      const DataType& type, ModuleItemKind kind);

FoundItem TypedefOf(const CompilationUnit& unit, const TypeSite& site,
                    const DataType& type);

}  // namespace delta
