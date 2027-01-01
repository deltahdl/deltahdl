#pragma once

#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/net_data_type.h"
#include "elaborator/type_eval.h"
#include "parser/ast_type.h"

namespace delta {

class DiagEngine;
struct ClassDecl;
struct CompilationUnit;
struct Expr;
struct ModuleDecl;
struct ModuleItem;
struct RtlirParamDecl;

struct DeclPatternScope {
  TypeShapeTables types;
  const std::unordered_map<std::string_view, DataTypeKind>& var_types;
  PatternConstants constants;
};

struct DeclPatternTypes {
  const TypedefMap& typedefs;
  const std::unordered_map<std::string_view, std::vector<Expr*>>& td_array_dims;
};

struct ScopeTypeTables {
  TypedefMap typedefs;
  std::unordered_map<std::string_view, std::vector<Expr*>> td_array_dims;
};

ScopeTypeTables TypesVisibleIn(const std::vector<ModuleItem*>& items,
                               std::string_view scope,
                               const CompilationUnit& unit,
                               const DeclPatternTypes& all);

struct DeclPatternSite {
  const Expr* init;
  const DataType& type;
  const std::vector<Expr*>& dims;
  SourceLoc loc;
};

void CheckDeclPattern(const DeclPatternSite& site,
                      const DeclPatternScope& scope, DiagEngine& diag,
                      bool includes_unions);

void CheckScopeDeclPatterns(const std::vector<ModuleItem*>& items,
                            const std::vector<ClassDecl*>& classes,
                            const DeclPatternScope& outer, DiagEngine& diag);

void CheckClassDeclPatterns(const ClassDecl& cls, const DeclPatternScope& outer,
                            DiagEngine& diag);

void CheckModuleDeclPatterns(
    const ModuleDecl& decl,
    const std::unordered_set<std::string_view>& overridden,
    const DeclPatternScope& scope, DiagEngine& diag);

void CheckOverridePattern(const RtlirParamDecl& pd, const ScopeMap& constants,
                          const TypeShapeTables& types, DiagEngine& diag);

void CheckClassArgumentPattern(const ClassDecl& cls, std::string_view param,
                               const Expr* value, const DeclPatternScope& scope,
                               DiagEngine& diag);

}  // namespace delta
