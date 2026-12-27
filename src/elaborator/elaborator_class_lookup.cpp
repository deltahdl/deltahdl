#include "elaborator/elaborator_class_lookup.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

OwnedMember FindMemberAndOwner(const ClassDecl* cls, std::string_view name,
                               const CompilationUnit* unit) {
  for (const auto* c = cls; c;) {
    for (const auto* m : c->members) {
      if (m->name == name) return {m, c};
      if (m->method != nullptr && m->method->name == name) return {m, c};
    }
    if (c->base_class.empty()) break;
    c = FindBaseClass(c, unit);
  }
  return {};
}

OwnedClassValue FindClassValue(const ClassDecl* cls, std::string_view name,
                               const ScopeMap& constants,
                               const CompilationUnit* unit) {
  const OwnedMember kMember = FindMemberAndOwner(cls, name, unit);
  for (; cls != kMember.owner; cls = FindBaseClass(cls, unit)) {
    if (const DataType* enumeration =
            EnumDeclaringConstantOfClass(*cls, name, constants))
      return {.owner = cls, .member = nullptr, .enumeration = enumeration};
  }
  return {.owner = cls, .member = kMember.member, .enumeration = nullptr};
}

void AddClassMemberNames(const ClassDecl* cls,
                         std::unordered_set<std::string_view>& members) {
  for (const auto& [kName, kValue] : cls->params) members.insert(kName);
  for (const DataType& type : cls->param_types)
    InsertEnumConstantNames(type, members);
  for (const ClassMember* m : cls->members) {
    members.insert(m->kind == ClassMemberKind::kMethod ? m->method->name
                                                       : m->name);
    InsertEnumConstantNames(m->data_type, members);
    if (m->typedef_item != nullptr)
      InsertEnumConstantNames(m->typedef_item->typedef_type, members);
  }
}

const ClassMember* FindMemberInClass(const ClassDecl* cls,
                                     std::string_view name,
                                     const CompilationUnit* unit) {
  return FindMemberAndOwner(cls, name, unit).member;
}

const ClassDecl* FindClassInPackage(std::string_view pkg_name,
                                    std::string_view cls_name,
                                    const CompilationUnit* unit) {
  for (const auto* pkg : unit->packages) {
    if (pkg->name != pkg_name) continue;
    for (const auto* item : pkg->items) {
      if (item->kind == ModuleItemKind::kClassDecl &&
          item->class_decl->name == cls_name) {
        return item->class_decl;
      }
    }
  }
  return nullptr;
}

const ClassDecl* ClassNamedThroughTypedefs(std::string_view name,
                                           const CompilationUnit* unit,
                                           const TypedefMap& typedefs) {
  const ClassDecl* cls = FindClassDecl(name, unit);
  if (cls != nullptr) return cls;
  for (const DataType* type : TypesNamed(name, typedefs)) {
    cls = FindClassDecl(type->type_name, unit);
    if (cls != nullptr) return cls;
  }
  return nullptr;
}

const ClassDecl* FindReferencedClass(const InterfaceRef& ref,
                                     const CompilationUnit* unit) {
  const ClassDecl* in_package = FindClassInPackage(ref.scope, ref.name, unit);
  return in_package != nullptr ? in_package : FindClassDecl(ref.name, unit);
}

const ClassDecl* FindNestedClass(const ClassDecl* cls, std::string_view name) {
  for (const auto* m : cls->members) {
    if (m->kind == ClassMemberKind::kClassDecl &&
        m->nested_class->name == name) {
      return m->nested_class;
    }
  }
  return nullptr;
}

bool DeclaresTypeName(const ClassDecl& cls, std::string_view name) {
  return cls.type_param_names.contains(name) ||
         std::ranges::any_of(cls.members, [name](const ClassMember* m) {
           return m->name == name && (m->kind == ClassMemberKind::kClassDecl ||
                                      m->kind == ClassMemberKind::kTypedef);
         });
}

const ClassDecl* NestedClassInHierarchy(const ClassDecl* cls,
                                        std::string_view name,
                                        const CompilationUnit* unit) {
  const ClassDecl* holder = cls;
  while (holder != nullptr && !DeclaresTypeName(*holder, name))
    holder = FindBaseClass(holder, unit);
  return holder == nullptr ? nullptr : FindNestedClass(holder, name);
}

namespace {

class NestedClassNames {
 public:
  NestedClassNames(const CompilationUnit* unit,
                   std::unordered_set<std::string_view>& names, Arena& arena)
      : unit_(unit), names_(names), arena_(arena) {}

  void Under(const ClassDecl* cls, std::string_view scope) {
    for (const ClassDecl* holder = cls; holder != nullptr;
         holder = FindBaseClass(holder, unit_)) {
      const bool kGoesRound = std::ranges::contains(open_, holder);
      open_.push_back(holder);
      for (const ClassMember* m : holder->members) {
        if (m->kind != ClassMemberKind::kClassDecl ||
            NestedClassInHierarchy(cls, m->name, unit_) != m->nested_class)
          continue;
        const std::string_view kKey = Record(scope, m->name);
        if (kGoesRound) {
          DeclaredUnder(*m->nested_class, kKey);
        } else {
          Under(m->nested_class, kKey);
        }
      }
      open_.pop_back();
    }
  }

 private:
  std::string_view Record(std::string_view scope, std::string_view name) {
    const std::string_view kKey =
        *arena_.Create<std::string>(std::format("{}::{}", scope, name));
    names_.insert(kKey);
    return kKey;
  }

  void DeclaredUnder(const ClassDecl& cls, std::string_view scope) {
    for (const ClassMember* m : cls.members) {
      if (m->kind == ClassMemberKind::kClassDecl)
        DeclaredUnder(*m->nested_class, Record(scope, m->name));
    }
  }

  const CompilationUnit* unit_;
  std::unordered_set<std::string_view>& names_;
  Arena& arena_;
  std::vector<const ClassDecl*> open_;
};

}  // namespace

void RecordNestedClassNames(const ClassDecl& cls, std::string_view scope,
                            const CompilationUnit* unit,
                            std::unordered_set<std::string_view>& class_names,
                            Arena& arena) {
  NestedClassNames(unit, class_names, arena).Under(&cls, scope);
}

static std::vector<std::string_view> ScopeChainNames(const Expr* prefix) {
  std::vector<std::string_view> names;
  const Expr* e = prefix;
  while (e && e->kind == ExprKind::kMemberAccess && e->is_scope_resolution) {
    if (!e->rhs || e->rhs->kind != ExprKind::kIdentifier) return {};
    names.push_back(e->rhs->text);
    e = e->lhs;
  }
  if (!e || e->kind != ExprKind::kIdentifier) return {};
  names.push_back(e->text);
  return {names.rbegin(), names.rend()};
}

std::vector<const ClassDecl*> ClassChainOfScopePrefix(
    const Expr* prefix, const CompilationUnit* unit) {
  const std::vector<std::string_view> kNames = ScopeChainNames(prefix);
  if (kNames.empty()) return {};
  size_t next = 1;
  const ClassDecl* cls = nullptr;
  if (kNames.size() > 1) {
    cls = FindClassInPackage(kNames[0], kNames[1], unit);
    if (cls) next = 2;
  }
  if (!cls) cls = FindClassDecl(kNames[0], unit);
  std::vector<const ClassDecl*> chain;
  for (; cls; ++next) {
    chain.push_back(cls);
    if (next == kNames.size()) return chain;
    cls = NestedClassInHierarchy(cls, kNames[next], unit);
  }
  return {};
}

static const ClassDecl* ClassAmongEnclosing(
    std::string_view name, const std::vector<const ClassDecl*>& chain,
    const CompilationUnit* unit) {
  for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
    if ((*it)->name == name) return *it;
    if (const ClassDecl* nested = NestedClassInHierarchy(*it, name, unit))
      return nested;
  }
  return nullptr;
}

std::vector<std::string_view> ScopesBeforeName(const DataType& dt) {
  std::vector<std::string_view> names = dt.outer_scope_names;
  if (!dt.scope_name.empty()) names.push_back(dt.scope_name);
  return names;
}

static std::vector<std::string_view> TypeChainNames(const DataType& dt) {
  std::vector<std::string_view> names = ScopesBeforeName(dt);
  names.push_back(dt.type_name);
  return names;
}

static const ClassDecl* ClassAlongNames(
    const std::vector<std::string_view>& names,
    const std::vector<const ClassDecl*>& chain, const CompilationUnit* unit) {
  size_t next = 1;
  const ClassDecl* cls = ClassAmongEnclosing(names[0], chain, unit);
  if (cls == nullptr && names.size() > 1) {
    cls = names[0] == "$unit" ? FindClassDecl(names[1], unit)
                              : FindClassInPackage(names[0], names[1], unit);
    if (cls != nullptr) next = 2;
  }
  if (cls == nullptr) cls = FindClassDecl(names[0], unit);
  for (; cls != nullptr && next < names.size(); ++next) {
    cls = NestedClassInHierarchy(cls, names[next], unit);
  }
  return cls;
}

const ClassDecl* ClassOfDeclaredType(const DataType& dt,
                                     const std::vector<const ClassDecl*>& chain,
                                     const CompilationUnit* unit) {
  if (dt.kind != DataTypeKind::kNamed) return nullptr;
  return ClassAlongNames(TypeChainNames(dt), chain, unit);
}

const ClassDecl* ClassSeenFrom(const DataType& dt,
                               std::vector<std::string_view> scopes,
                               const CompilationUnit* unit) {
  const std::vector<std::string_view> kWritten = TypeChainNames(dt);
  for (; !scopes.empty(); scopes.pop_back()) {
    std::vector<std::string_view> names = scopes;
    names.insert(names.end(), kWritten.begin(), kWritten.end());
    if (const ClassDecl* cls = ClassAlongNames(names, {}, unit)) return cls;
  }
  return ClassAlongNames(kWritten, {}, unit);
}

const ClassDecl* ClassOfChainedScope(const DataType& dt,
                                     const CompilationUnit* unit) {
  std::vector<std::string_view> names = OuterScopePrefixes(dt);
  names.push_back(dt.scope_name);
  return ClassAlongNames(names, {}, unit);
}

const ClassDecl* ClassOfOuterScopes(const DataType& dt,
                                    const CompilationUnit* unit) {
  const std::vector<std::string_view> kNames = OuterScopePrefixes(dt);
  if (kNames.empty()) return nullptr;
  return ClassAlongNames(kNames, {}, unit);
}

}  // namespace delta
