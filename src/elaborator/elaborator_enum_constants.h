#pragma once

#include <functional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/rtlir_enum_member.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

struct ClassDecl;
struct ClassMember;

bool TakesATypeDeclaredElsewhere(const DataType& type);

const std::vector<EnumMember>& EnumMembersWrittenIn(const DataType& type);

using EnumTypeVisitor = std::function<void(std::string_view member_path,
                                           const DataType& enum_type)>;
void ForEachEnumTypeIn(const DataType& type, const EnumTypeVisitor& fn);

void ForEachEnumTypeOfItem(const ModuleItem* item, const EnumTypeVisitor& fn);

void ForEachEnumTypeOfMember(const ClassMember& member,
                             const EnumTypeVisitor& fn);

void ForEachEnumTypeOfClass(const ClassDecl& cls, const EnumTypeVisitor& fn);

EnumTypeVisitor BindingLabelsIn(ScopeMap& scope);

const DataType* EnumDeclaringConstantOfItems(std::span<ModuleItem* const> items,
                                             std::string_view name,
                                             const ScopeMap& scope);

const DataType* EnumDeclaringConstantOfClass(const ClassDecl& cls,
                                             std::string_view name,
                                             const ScopeMap& scope);

bool LiteralHasXZ(std::string_view txt);

bool ExprContainsXZ(const Expr* e);

std::vector<RtlirEnumMember> FoldEnumMembers(
    const std::vector<EnumMember>& decl_members, const ScopeMap& scope,
    Arena& arena);

std::vector<std::string> EnumMemberDeclaredNames(const EnumMember& member,
                                                 const ScopeMap& scope);

std::vector<RtlirEnumMember> BindEnumConstantsOfItem(const ModuleItem* item,
                                                     ScopeMap& scope,
                                                     Arena& arena);

std::vector<std::string> ConstantNamesExportedBy(
    const PackageDecl& pkg, const ScopeMap& cu_param_scope);

void RecordPackageExportConstants(const PackageDecl& pkg,
                                  ScopeMap& cu_param_scope, Arena& arena);

void BindImportConstants(std::span<ModuleItem* const> items,
                         const ModuleItem* imp, const ScopeMap& cu_param_scope,
                         ScopeMap& scope);

}  // namespace delta
