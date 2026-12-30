#pragma once

#include <cstddef>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace delta {

struct AssocArrayObject;
struct ClassMember;
struct ClassDecl;
struct ClassObject;
struct ClassTypeInfo;
struct DataType;
struct Expr;
struct ModuleItem;
struct Stmt;
struct Variable;
class SimContext;
class Arena;

const ModuleItem* ClassScopeTypedefItem(const ClassTypeInfo* from,
                                        std::string_view name);

const ModuleItem* TypedefItemSeenFrom(const DataType& type,
                                      const ClassTypeInfo* from,
                                      SimContext& ctx);

struct TypeScope {
  const ClassTypeInfo* cls = nullptr;
  std::string_view package;
};

struct ScopedTypedef {
  const ModuleItem* item = nullptr;
  TypeScope scope;
};

TypeScope TypeScopeOf(const ClassTypeInfo* cls);

ScopedTypedef PackageTypedefSeenFrom(const DataType& type,
                                     std::string_view package,
                                     const SimContext& ctx);

ScopedTypedef TypedefSeenFrom(const DataType& type, const TypeScope& from,
                              SimContext& ctx);

struct ClassTypeActual {
  const DataType* type = nullptr;
  bool from_header = false;
};

ClassTypeActual ClassTypeParamActual(const DataType& type,
                                     const ClassTypeInfo* cls);

const ModuleItem* PropertyNamedTypedef(const ClassMember* member,
                                       const ClassTypeInfo* declaring,
                                       SimContext& ctx);

const ModuleItem* PropertyTypedefItem(const ClassMember* member,
                                      const ClassTypeInfo* declaring,
                                      SimContext& ctx);

std::vector<Expr*> PropertyUnpackedDims(const ClassMember* member,
                                        const ClassTypeInfo* declaring,
                                        SimContext& ctx);

const DataType* ArrayTypedefElement(const DataType& type,
                                    const ClassTypeInfo* from, SimContext& ctx);

const Stmt* DeclShapedByTypedef(const Stmt* stmt, SimContext& ctx,
                                Arena& arena);

AssocArrayObject* ClassAssocProperty(ClassObject* obj,
                                     const ClassTypeInfo* from,
                                     std::string_view name, SimContext& ctx);

size_t LeadingAssocDims(std::span<const Expr* const> dims,
                        const ClassTypeInfo* declaring, SimContext& ctx);

bool IsAssocPropertyDecl(const ClassMember* member,
                         const ClassTypeInfo* declaring, SimContext& ctx);

const ClassMember* OwnPropertyDecl(const ClassTypeInfo* type,
                                   std::string_view name);

bool IsHeldByClass(const ClassMember* member);

bool InitStaticClassAssocProperty(const ClassTypeInfo* info,
                                  std::string_view name, const Expr* init,
                                  SimContext& ctx);

const ClassTypeInfo* DeclaredClassOfHandle(const Expr* side, SimContext& ctx);

const ClassTypeInfo* ClassNamedByScope(const Expr* scope, SimContext& ctx);

bool NamesSuper(const Expr* side);

bool NamesTheRunningObject(const Expr* side);

const ClassTypeInfo* ClassSearchedThrough(const Expr* access,
                                          const ClassObject& obj,
                                          SimContext& ctx);

AssocArrayObject* FindAssocArrayOfName(std::string_view name, SimContext& ctx,
                                       ClassObject** owner = nullptr);

AssocArrayObject* FindAssocArrayOfBase(const Expr* base, SimContext& ctx,
                                       Arena& arena,
                                       ClassObject** owner = nullptr);

AssocArrayObject* FindWrittenAssocArrayOfBase(const Expr* base, SimContext& ctx,
                                              Arena& arena,
                                              ClassObject** owner = nullptr);

struct AssocTarget {
  const Expr* base = nullptr;
  AssocArrayObject* array = nullptr;
  ClassObject* owner = nullptr;
};

void AnnounceAssocChange(const AssocTarget& target, SimContext& ctx);

void ReplaceAssocContents(const AssocTarget& target,
                          const AssocArrayObject& source, SimContext& ctx);

void TypeForeachIterVar(std::string_view iter_name, const Variable* iter_var,
                        const AssocArrayObject* aa, SimContext& ctx);

const DataType* TypeParamActual(const ClassObject* obj, const ClassDecl* decl,
                                std::string_view pname);

std::string_view TypeParamNamedBy(const ClassDecl* decl, std::string_view name);

std::string_view PropertyClassName(const ClassObject* obj,
                                   const ClassTypeInfo* from,
                                   std::string_view field, SimContext& ctx);

bool PropertyIsArray(const ClassTypeInfo* from, std::string_view field,
                     SimContext& ctx);

bool PropertyIsRandom(const ClassTypeInfo* from, std::string_view field);

bool IsHandlePath(const Expr* expr);

bool NamesAnInstance(const Expr* side, SimContext& ctx);

ClassObject* HandleSideObject(const Expr* side, SimContext& ctx, Arena& arena);

ClassObject* ObjectHoldingMember(const Expr* side, SimContext& ctx,
                                 Arena& arena);

std::string InstanceMemberKey(const Expr* access, SimContext& ctx,
                              Arena& arena);

}  // namespace delta
