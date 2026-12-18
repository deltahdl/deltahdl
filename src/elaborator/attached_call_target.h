#pragma once

#include <string_view>
#include <vector>

#include "elaborator/type_site_lookup.h"

namespace delta {

struct ClassDecl;
struct CompilationUnit;
struct Expr;
struct ModuleDecl;
struct ModuleItem;

struct ModuleInUnit {
  const ModuleDecl& decl;
  const CompilationUnit& unit;
};

struct CallTarget {
  const ModuleItem* subroutine = nullptr;
  const ClassDecl* owner = nullptr;
  TypeSite site = {};
};

struct ItemsInUnit {
  const std::vector<ModuleItem*>& items;
  SiteKind kind = SiteKind::kModule;
  const ClassDecl* cls = nullptr;
  const CompilationUnit& unit;
};

CallTarget MethodCallTarget(const ClassDecl* cls, std::string_view name,
                            const CompilationUnit& unit);

CallTarget AttachedCall(const Expr& call, const ModuleInUnit& scope);

CallTarget AttachedCallIn(const Expr& call, const ItemsInUnit& scope);

const ModuleItem* AttachedCallTarget(const Expr& call,
                                     const ModuleInUnit& scope);

}  // namespace delta
