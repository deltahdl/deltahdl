#include "elaborator/class_member_names.h"

#include <cstddef>
#include <initializer_list>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

void AddOwnMemberNames(const ClassDecl& cls,
                       std::unordered_set<std::string_view>& names,
                       std::unordered_set<std::string>& generated) {
  const ScopeMap kNoScope;
  for (const auto& [kName, kValue] : cls.params) {
    names.insert(kName);
    names.insert(FirstNameOf(kName));
  }
  for (const ClassMember* member : cls.members) names.insert(member->name);
  ForEachEnumTypeOfClass(cls, [&](std::string_view, const DataType& type) {
    for (const EnumMember& constant : type.enum_members) {
      for (std::string& name : EnumMemberDeclaredNames(constant, kNoScope)) {
        names.insert(*generated.insert(std::move(name)).first);
      }
    }
  });
}

}  // namespace

ScopedNames NamedBasesOf(const ClassDecl& cls) {
  ScopedNames bases;
  if (!cls.base_class.empty())
    bases.emplace_back(cls.base_class_scope, cls.base_class);
  for (const InterfaceRef& ref : cls.extends_interfaces)
    bases.emplace_back(ref.scope, ref.name);
  return bases;
}

static ScopedNames BasesAndImplementedOf(const ClassDecl& cls) {
  ScopedNames named = NamedBasesOf(cls);
  for (const InterfaceRef& ref : cls.implements_types)
    named.emplace_back(ref.scope, ref.name);
  return named;
}

void SoleClassIndex::Build() const {
  if (built_) return;
  built_ = true;
  std::unordered_set<std::string_view> shared;
  for (const ClassDecl* cls : AllClassDecls(&unit_)) {
    if (!by_name_.emplace(cls->name, cls).second) shared.insert(cls->name);
  }
  for (const std::string_view kName : shared) by_name_.erase(kName);
  const TypeSite kUnit{&unit_.cu_items, unit_.cu_items.size(), SiteKind::kUnit};
  for (const ClassDecl* cls : unit_.classes) sites_.emplace(cls, kUnit);
  for (const auto* group :
       {&unit_.modules, &unit_.interfaces, &unit_.programs, &unit_.checkers}) {
    for (const ModuleDecl* decl : *group) {
      AddSites(decl->items, SiteKind::kModule);
    }
  }
  for (const PackageDecl* package : unit_.packages) {
    AddSites(package->items, SiteKind::kPackage);
  }
}

void SoleClassIndex::AddSites(const std::vector<ModuleItem*>& items,
                              SiteKind kind) const {
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kClassDecl) {
      sites_.emplace(item->class_decl, TypeSite{&items, items.size(), kind});
    }
  }
}

const ClassDecl* SoleClassIndex::Find(std::string_view name) const {
  Build();
  const auto kFound = by_name_.find(name);
  return kFound == by_name_.end() ? nullptr : kFound->second;
}

const SoleClassIndex& SoleClassIndex::OfUnitDeclaring(
    const ClassDecl& cls) const {
  const CompilationUnit& unit = UnitDeclaring(cls, unit_);
  if (&unit == &unit_) return *this;
  std::unique_ptr<SoleClassIndex>& index = of_other_units_[&unit];
  if (index == nullptr) index = std::make_unique<SoleClassIndex>(unit);
  return *index;
}

const ClassDecl* SoleClassIndex::FindFrom(const ClassDecl& from,
                                          std::string_view name) const {
  const SoleClassIndex& index = OfUnitDeclaring(from);
  index.Build();
  const auto kSite = index.sites_.find(&from);
  const ClassDecl* seen = kSite == index.sites_.end()
                              ? nullptr
                              : ClassIn(index.unit_, kSite->second, name);
  return seen != nullptr ? seen : index.Find(name);
}

const ClassDecl* SoleClassIndex::FindFrom(const ClassDecl& from,
                                          std::string_view scope,
                                          std::string_view name) const {
  const ClassDecl* in_package = FindClassInPackage(scope, name, &unit_);
  return in_package != nullptr ? in_package : FindFrom(from, name);
}

const ClassDecl* SoleClassIndex::BaseOf(const ClassDecl& cls) const {
  return FindFrom(cls, cls.base_class_scope, cls.base_class);
}

bool SoleClassIndex::SelectableNames(
    const ClassDecl& cls, std::unordered_set<std::string_view>& names) const {
  names.insert({"randomize", "pre_randomize", "post_randomize", "rand_mode",
                "constraint_mode", "srandom", "get_randstate",
                "set_randstate"});
  std::unordered_set<const ClassDecl*> seen;
  std::vector<const ClassDecl*> work{&cls};
  while (!work.empty()) {
    const ClassDecl* walked = work.back();
    work.pop_back();
    if (!seen.insert(walked).second) continue;
    AddOwnMemberNames(*walked, names, generated_);
    for (const auto& [kScope, kName] : BasesAndImplementedOf(*walked)) {
      const ClassDecl* base = FindFrom(*walked, kScope, kName);
      if (base == nullptr) return false;
      work.push_back(base);
    }
  }
  return true;
}

void SoleClassIndex::AddLocalTypes(
    const ClassDecl& cls, std::unordered_set<std::string_view>& names) const {
  for (const ClassDecl* walked = &cls; walked != nullptr;
       walked = BaseOf(*walked)) {
    names.insert(walked->type_param_names.begin(),
                 walked->type_param_names.end());
    for (const ClassMember* member : walked->members) {
      if (member->kind == ClassMemberKind::kTypedef ||
          member->kind == ClassMemberKind::kClassDecl) {
        names.insert(member->name);
      }
    }
  }
}

const ClassDecl* SoleClassIndex::PropertyClass(const ClassDecl& cls,
                                               std::string_view name,
                                               std::size_t selects) const {
  for (const ClassDecl* walked = &cls; walked != nullptr;
       walked = BaseOf(*walked)) {
    for (const ClassMember* member : walked->members) {
      if (member->kind != ClassMemberKind::kProperty || member->name != name) {
        continue;
      }
      const DataType& type = member->data_type;
      std::unordered_set<std::string_view> local;
      AddLocalTypes(*walked, local);
      const bool kClassName = type.kind == DataTypeKind::kNamed &&
                              member->unpacked_dims.size() == selects &&
                              !local.contains(type.type_name);
      return kClassName ? FindFrom(*walked, type.type_name) : nullptr;
    }
  }
  return nullptr;
}

}  // namespace delta
