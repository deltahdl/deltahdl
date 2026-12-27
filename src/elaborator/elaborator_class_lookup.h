#pragma once

#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

class Arena;

const ClassMember* FindMemberInClass(const ClassDecl* cls,
                                     std::string_view name,
                                     const CompilationUnit* unit);

struct OwnedMember {
  const ClassMember* member = nullptr;
  const ClassDecl* owner = nullptr;
};
OwnedMember FindMemberAndOwner(const ClassDecl* cls, std::string_view name,
                               const CompilationUnit* unit);

struct OwnedClassValue {
  const ClassDecl* owner = nullptr;
  const ClassMember* member = nullptr;
  const DataType* enumeration = nullptr;
};

OwnedClassValue FindClassValue(const ClassDecl* cls, std::string_view name,
                               const ScopeMap& constants,
                               const CompilationUnit* unit);

void AddClassMemberNames(const ClassDecl* cls,
                         std::unordered_set<std::string_view>& members);

const ClassDecl* FindClassInPackage(std::string_view pkg_name,
                                    std::string_view cls_name,
                                    const CompilationUnit* unit);

const ClassDecl* ClassNamedThroughTypedefs(std::string_view name,
                                           const CompilationUnit* unit,
                                           const TypedefMap& typedefs);

const ClassDecl* FindReferencedClass(const InterfaceRef& ref,
                                     const CompilationUnit* unit);

const ClassDecl* FindNestedClass(const ClassDecl* cls, std::string_view name);

bool DeclaresTypeName(const ClassDecl& cls, std::string_view name);

const ClassDecl* NestedClassInHierarchy(const ClassDecl* cls,
                                        std::string_view name,
                                        const CompilationUnit* unit);

void RecordNestedClassNames(const ClassDecl& cls, std::string_view scope,
                            const CompilationUnit* unit,
                            std::unordered_set<std::string_view>& class_names,
                            Arena& arena);

std::vector<const ClassDecl*> ClassChainOfScopePrefix(
    const Expr* prefix, const CompilationUnit* unit);

const ClassDecl* ClassOfDeclaredType(const DataType& dt,
                                     const std::vector<const ClassDecl*>& chain,
                                     const CompilationUnit* unit);

std::vector<std::string_view> ScopesBeforeName(const DataType& dt);

const ClassDecl* ClassSeenFrom(const DataType& dt,
                               std::vector<std::string_view> scopes,
                               const CompilationUnit* unit);

const ClassDecl* ClassOfChainedScope(const DataType& dt,
                                     const CompilationUnit* unit);

const ClassDecl* ClassOfOuterScopes(const DataType& dt,
                                    const CompilationUnit* unit);

}  // namespace delta
