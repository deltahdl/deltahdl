#pragma once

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

CallTarget AttachedCall(const Expr& call, const ModuleInUnit& scope);

const ModuleItem* AttachedCallTarget(const Expr& call,
                                     const ModuleInUnit& scope);

}  // namespace delta
