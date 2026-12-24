#include "elaborator/procedural_names.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/rtlir_enum_member.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

void ProceduralNames::DeclareVariable(std::string_view name) {
  constants.erase(name);
  variables.insert(name);
  locals.insert(name);
}

void ProceduralNames::DeclareConstant(std::string_view name,
                                      std::optional<int64_t> value) {
  constants.erase(name);
  if (value) BindDeclaredConstant(constants, name, *value);
  variables.erase(name);
  locals.insert(name);
}

namespace {

constexpr size_t kEnumNameBlockSize = 256;

using DeclaredNames = std::unordered_set<std::string_view>;

DeclaredNames LoopVariables(const Stmt& s) {
  const std::vector<std::string_view> kHeader = ForHeaderDeclaredNames(&s);
  DeclaredNames names(kHeader.begin(), kHeader.end());
  names.insert(s.foreach_vars.begin(), s.foreach_vars.end());
  return names;
}

DeclaredNames PatternVariables(const Stmt& s) {
  DeclaredNames names = MatchesBindingsOf(s.condition);
  names.merge(MatchesBindingsOf(s.rhs));
  names.merge(MatchesBindingsOf(s.expr));
  return names;
}

template <typename Use>
void WithVariables(const DeclaredNames& variables, const ProceduralNames& outer,
                   Use use) {
  if (variables.empty()) {
    use(outer);
    return;
  }
  ProceduralNames own = outer;
  for (const std::string_view kName : variables) own.DeclareVariable(kName);
  use(own);
}

bool DeclaresNames(const Stmt* s) { return DeclaresInBlock(*s); }

std::optional<int64_t> ParameterValue(const Stmt& param,
                                      const ScopeMap& constants) {
  if (param.var_init == nullptr) return std::nullopt;
  return FoldParamHeldIn64Bits(param.var_init, param.var_decl_type, constants);
}

class NamedStmtWalk {
 public:
  explicit NamedStmtWalk(const NamedStmtVisitor& visit) : visit_(visit) {}

  void WalkScope(std::span<Stmt* const> stmts, const ProceduralNames& outer) {
    if (std::ranges::none_of(stmts, DeclaresNames)) {
      for (const Stmt* s : stmts) Walk(s, outer);
      return;
    }
    ProceduralNames own = outer;
    for (const Stmt* s : stmts) {
      if (DeclaresNames(s)) Declare(*s, own);
      Walk(s, own);
    }
  }

  void Walk(const Stmt* s, const ProceduralNames& outer) {
    if (s == nullptr) return;
    if (s->kind == StmtKind::kBlock) {
      WalkScope(s->stmts, outer);
    } else if (s->kind == StmtKind::kFork) {
      WalkScope(s->fork_stmts, outer);
    } else if (s->kind == StmtKind::kRandsequence) {
      WalkProductions(*s, outer);
    } else {
      WalkParts(*s, outer);
    }
  }

 private:
  void WalkParts(const Stmt& s, const ProceduralNames& outer) {
    WithVariables(LoopVariables(s), outer, [&](const ProceduralNames& names) {
      WithVariables(PatternVariables(s), names,
                    [&](const ProceduralNames& own) { visit_(s, own); });
      ForEachChildStmtWithBindings(
          &s, [&](const Stmt* sub, const DeclaredNames& bound) {
            WithVariables(bound, names,
                          [&](const ProceduralNames& own) { Walk(sub, own); });
          });
    });
  }

  void WalkProductions(const Stmt& s, const ProceduralNames& outer) {
    DeclaredNames ports;
    CollectRandsequenceDeclaredNames(&s, ports);
    WithVariables(ports, outer, [&](const ProceduralNames& names) {
      for (const RsProduction& production : s.rs_productions) {
        for (const RsRule& rule : production.rules) WalkRule(rule, names);
      }
    });
  }

  void WalkRule(const RsRule& rule, const ProceduralNames& names) {
    WalkScope(rule.weight_code, names);
    for (const RsProd& prod : rule.prods) WalkScope(prod.code_stmts, names);
  }

  void Declare(const Stmt& s, ProceduralNames& names) {
    if (s.kind == StmtKind::kVarDecl) {
      DeclareEnumConstants(s.var_decl_type, names);
      if (s.var_is_param) {
        names.DeclareConstant(s.var_name, ParameterValue(s, names.constants));
      } else {
        names.DeclareVariable(s.var_name);
      }
      return;
    }
    const ModuleItem& item = *s.decl_item;
    if (item.kind == ModuleItemKind::kTypedef) {
      DeclareEnumConstants(item.typedef_type, names);
    } else if (item.kind == ModuleItemKind::kLetDecl) {
      names.DeclareConstant(item.name,
                            ConstEvalInt(item.init_expr, names.constants));
    }
  }

  void DeclareEnumConstants(const DataType& type, ProceduralNames& names) {
    ForEachEnumTypeIn(type, [&](std::string_view, const DataType& enumeration) {
      for (const RtlirEnumMember& member : FoldEnumMembers(
               enumeration.enum_members, names.constants, enum_names_)) {
        names.DeclareConstant(member.name, member.value);
      }
    });
  }

  const NamedStmtVisitor& visit_;
  Arena enum_names_{kEnumNameBlockSize};
};

}  // namespace

void ForEachStmtWithNames(const Stmt* s, const ProceduralNames& outer,
                          const NamedStmtVisitor& visit) {
  NamedStmtWalk(visit).Walk(s, outer);
}

void ForEachStmtWithNames(std::span<Stmt* const> stmts,
                          const ProceduralNames& outer,
                          const NamedStmtVisitor& visit) {
  NamedStmtWalk(visit).WalkScope(stmts, outer);
}

}  // namespace delta
