#pragma once

#include <functional>
#include <span>
#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "parser/ast_type.h"

namespace delta {

class Arena;
struct ClassDecl;
struct CompilationUnit;
struct Expr;
struct ModuleItem;
struct PackageDecl;
struct Stmt;

struct ProceduralLocal {
  std::string_view name;
  const DataType* type;
  const std::vector<Expr*>* unpacked_dims;
};

using TypeRefResolver = std::function<std::vector<Expr*>(
    DataType&, SourceLoc, std::span<const ProceduralLocal>)>;

using MemberTypeResolver = std::function<std::vector<Expr*>(DataType&)>;

using ProceduralStmtVisitor =
    std::function<void(Stmt*, std::span<const ProceduralLocal>)>;

void ResolveProceduralTypeRefs(ModuleItem* item,
                               const TypeRefResolver& resolve_outer,
                               Arena& arena,
                               const ProceduralStmtVisitor& visit = {});

void ResolveItemPrefixTypeRefs(ModuleItem& item, const TypeRefResolver& resolve,
                               Arena& arena);

const Expr* TypeRefOperand(const Expr* written);

void ResolveMemberTypeRefs(DataType& dt, const MemberTypeResolver& resolve,
                           Arena& arena);

bool WritesTypeRefAmong(const std::vector<DataType>& args);

bool WritesTypeRefArgument(const DataType& type);

void ResolveTypeRefArguments(std::vector<DataType>& args,
                             const std::function<void(DataType&)>& resolve);

void ResolveArgumentTypeRef(DataType& arg, SourceLoc loc,
                            const std::vector<ProceduralLocal>& locals,
                            const TypeRefResolver& resolve_outer);

void ResolveLocalTypeRef(DataType& dt, std::vector<Expr*>& unpacked_dims,
                         SourceLoc loc,
                         const std::vector<ProceduralLocal>& locals,
                         const TypeRefResolver& resolve_outer);

void ResolveLocalMemberTypeRefs(DataType& dt, SourceLoc loc,
                                const std::vector<ProceduralLocal>& locals,
                                const TypeRefResolver& resolve_outer,
                                Arena& arena);

std::vector<ProceduralLocal> ResolveClassHeaderTypeRefs(
    ClassDecl& cls, const TypeRefResolver& resolve_outer, Arena& arena);

void ResolveClassTypeNames(ClassDecl& cls, const TypeRefResolver& resolve_outer,
                           const CompilationUnit* unit, Arena& arena);

void ResolveClassTypeRefs(ClassDecl& cls, const TypeRefResolver& resolve_outer,
                          const CompilationUnit* unit, Arena& arena,
                          const ProceduralStmtVisitor& visit = {});

struct UnitScopeTypeRef {
  const Expr* operand;
  SourceLoc loc;
  const PackageDecl* package;
  std::vector<ProceduralLocal> locals;
};

void ResolveUnitScopeTypeRefs(CompilationUnit* unit, Arena& arena,
                              std::vector<UnitScopeTypeRef>& written);

void ResolveUnitScopeTypeNames(
    CompilationUnit* unit, Arena& arena,
    const std::function<void(const PackageDecl*)>& enter,
    const TypeRefResolver& resolve);

void ResolveUnitScopeProcedureTypeRefs(
    CompilationUnit* unit, Arena& arena,
    const std::function<void(const PackageDecl*)>& enter,
    const TypeRefResolver& resolve, const ProceduralStmtVisitor& visit);

}  // namespace delta
