#include "elaborator/block_import_binding.h"

#include <cstddef>
#include <deque>
#include <initializer_list>
#include <optional>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

constexpr int kWholeScope = -1;

struct ScopedName {
  std::string_view name;
  int index;
};

struct ScopedImport {
  const ImportItem* item;
  int index;
};

struct Frame {
  std::vector<ScopedName> names;
  std::vector<ScopedImport> imports;
  int pos = 0;
};

Frame NamesFrame(const std::unordered_set<std::string_view>& names) {
  Frame frame;
  for (std::string_view n : names) frame.names.push_back({n, kWholeScope});
  return frame;
}

bool DeclaresFromHereOn(const Frame& f, std::string_view name) {
  for (const ScopedName& n : f.names) {
    if (n.name == name && n.index >= f.pos) return true;
  }
  for (const ScopedImport& imp : f.imports) {
    if (!imp.item->is_wildcard && imp.item->item_name == name &&
        imp.index >= f.pos)
      return true;
  }
  return false;
}

bool DeclaresBefore(const Frame& f, std::string_view name, bool is_call) {
  for (const ScopedName& n : f.names) {
    if (n.name == name && (is_call || n.index < f.pos)) return true;
  }
  return false;
}

const ImportItem* ExplicitImportOf(const Frame& f, std::string_view name,
                                   bool is_call) {
  for (const ScopedImport& imp : f.imports) {
    if (imp.item->is_wildcard || imp.item->item_name != name) continue;
    if (is_call || imp.index < f.pos) return imp.item;
  }
  return nullptr;
}

class BlockImportBinder {
 public:
  BlockImportBinder(const CompilationUnit& unit, Arena& arena)
      : unit_(unit), arena_(arena) {}

  void BindItems(const std::vector<ModuleItem*>& items) {
    for (ModuleItem* item : items) BindItem(item);
  }

  void BindClass(ClassDecl* cls) {
    if (cls == nullptr) return;
    for (ClassMember* m : cls->members) {
      if (m == nullptr) continue;
      BindItem(m->method);
      BindClass(m->nested_class);
    }
  }

 private:
  void BindItem(ModuleItem* item) {
    if (item == nullptr) return;
    BindStmt(item->body);
    for (Stmt* s : item->func_body_stmts) BindStmt(s);
    BindItems(item->gen_body);
    BindItem(item->gen_else);
    for (GenerateCaseItem& ci : item->gen_case_items) BindItems(ci.body);
    if (item->nested_module_decl != nullptr)
      BindItems(item->nested_module_decl->items);
    BindClass(item->class_decl);
  }

  std::string_view Origin(std::string_view pkg, std::string_view name) {
    return ProvidedNameOrigin(&unit_, provided_, pkg, name);
  }

  std::optional<std::string_view> WildcardOrigin(const Frame& f,
                                                 std::string_view name) {
    std::string_view origin;
    std::string_view via;
    for (const ScopedImport& imp : f.imports) {
      if (!imp.item->is_wildcard || imp.index >= f.pos) continue;
      std::string_view found = Origin(imp.item->package_name, name);
      if (found.empty() || imp.item->package_name == via) continue;
      if (!via.empty()) return std::string_view{};
      origin = found;
      via = imp.item->package_name;
    }
    if (origin.empty()) return std::nullopt;
    return origin;
  }

  std::optional<std::string_view> SearchFrame(const Frame& f,
                                              std::string_view name,
                                              bool is_call) {
    if (DeclaresBefore(f, name, is_call)) return std::string_view{};
    if (const ImportItem* imp = ExplicitImportOf(f, name, is_call))
      return Origin(imp->package_name, name);
    std::optional<std::string_view> origin = WildcardOrigin(f, name);
    if (origin && !is_call && DeclaresFromHereOn(f, name))
      return std::string_view{};
    return origin;
  }

  std::string_view Bind(std::string_view name, bool is_call) {
    for (auto it = frames_.rbegin(); it != frames_.rend(); ++it) {
      std::optional<std::string_view> found = SearchFrame(*it, name, is_call);
      if (found) return *found;
    }
    return {};
  }

  Expr* Identifier(std::string_view text, SourceLoc loc) {
    auto* id = arena_.Create<Expr>();
    id->kind = ExprKind::kIdentifier;
    id->text = text;
    id->range.start = loc;
    return id;
  }

  void MakeScoped(Expr* e, std::string_view origin) {
    e->lhs = Identifier(origin, e->range.start);
    e->rhs = Identifier(e->text, e->range.start);
    e->kind = ExprKind::kMemberAccess;
    e->is_scope_resolution = true;
    e->text = {};
  }

  void BindIdentifier(Expr* e) {
    if (!e->scope_prefix.empty() || e->enclosing_scope_depth >= 0 ||
        e->is_pattern_binding)
      return;
    std::string_view origin = Bind(e->text, false);
    if (!origin.empty()) MakeScoped(e, origin);
  }

  void BindCall(Expr* e) {
    if (e->callee.empty()) {
      BindExpr(e->lhs);
    } else if (e->lhs != nullptr && e->lhs->kind == ExprKind::kIdentifier &&
               e->lhs->scope_prefix.empty()) {
      std::string_view origin = Bind(e->callee, true);
      if (!origin.empty()) {
        MakeScoped(e->lhs, origin);
        e->callee = {};
      }
    }
    if (CallArgsNameNoValue(e)) return;
    for (Expr* arg : e->args) BindExpr(arg);
  }

  void BindCast(Expr* e) {
    if (e->text.empty()) {
      BindExpr(e->rhs);
    } else if (std::string_view origin = Bind(e->text, false);
               !origin.empty()) {
      e->rhs = Identifier(e->text, e->range.start);
      MakeScoped(e->rhs, origin);
      e->text = {};
    }
    BindExpr(e->lhs);
  }

  void BindUnderBindings(const Expr* binder, Expr* e) {
    frames_.push_back(NamesFrame(MatchesBindingsOf(binder)));
    BindExpr(e);
    frames_.pop_back();
  }

  void BindArgs(Expr* e) {
    if (ArgNamesDesignElement(e)) return;
    for (std::size_t i = 0; i < e->args.size(); ++i) {
      if (!ArgNamesCoverageScope(e, i)) BindExpr(e->args[i]);
    }
  }

  void BindOperands(Expr* e) {
    if (e->kind == ExprKind::kTernary) {
      BindUnderBindings(e->condition, e->true_expr);
      BindExpr(e->false_expr);
    } else {
      BindExpr(e->true_expr);
      BindExpr(e->false_expr);
    }
    if (e->kind == ExprKind::kBinary && e->op == TokenKind::kAmpAmpAmp) {
      BindUnderBindings(e->lhs, e->rhs);
    } else if (e->kind != ExprKind::kTagged) {
      BindExpr(e->rhs);
    }
    if (e->kind != ExprKind::kStreamingConcat) BindExpr(e->lhs);
    for (Expr* sub : {e->condition, e->base, e->index, e->index_end,
                      e->repeat_count, e->stream_range})
      BindExpr(sub);
    BindArgs(e);
    for (Expr* el : e->elements) BindExpr(el);
  }

  void BindExpr(Expr* e) {
    if (e == nullptr) return;
    switch (e->kind) {
      case ExprKind::kIdentifier:
        BindIdentifier(e);
        return;
      case ExprKind::kMemberAccess:
        if (!e->is_scope_resolution) BindExpr(e->lhs);
        return;
      case ExprKind::kCall:
        BindCall(e);
        return;
      case ExprKind::kCast:
        BindCast(e);
        return;
      default:
        BindOperands(e);
        return;
    }
  }

  void BindType(DataType& type) {
    if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty() ||
        type.type_name.empty())
      return;
    std::string_view origin = Bind(type.type_name, false);
    if (!origin.empty()) type.scope_name = origin;
  }

  void BindDeclaredTypes(Stmt* s) {
    if (s->kind == StmtKind::kVarDecl) BindType(s->var_decl_type);
    if (s->kind == StmtKind::kBlockItemDecl && s->decl_item != nullptr &&
        s->decl_item->kind == ModuleItemKind::kTypedef)
      BindType(s->decl_item->typedef_type);
    for (DataType& type : s->for_init_types) BindType(type);
  }

  void BindBareCallStmt(Stmt* s) {
    Expr* name = s->expr;
    if (s->kind != StmtKind::kExprStmt || name == nullptr ||
        name->kind != ExprKind::kIdentifier || !name->scope_prefix.empty())
      return;
    std::string_view origin = Bind(name->text, true);
    if (origin.empty()) return;
    auto* call = arena_.Create<Expr>();
    call->kind = ExprKind::kCall;
    call->range = name->range;
    call->lhs = name;
    MakeScoped(name, origin);
    s->expr = call;
  }

  static void AddDeclared(Frame& f, const Stmt* s, int index) {
    if (s == nullptr) return;
    if (!s->label.empty()) f.names.push_back({s->label, kWholeScope});
    if (s->kind == StmtKind::kBlockItemDecl && s->decl_item != nullptr &&
        s->decl_item->kind == ModuleItemKind::kImportDecl) {
      f.imports.push_back({&s->decl_item->import_item, index});
      return;
    }
    std::unordered_set<std::string_view> declared;
    CollectBlockItemDeclaredNames(s, declared);
    for (std::string_view n : declared) f.names.push_back({n, index});
  }

  void BindList(std::vector<Stmt*>& list) {
    Frame& f = frames_.emplace_back();
    for (std::size_t i = 0; i < list.size(); ++i)
      AddDeclared(f, list[i], static_cast<int>(i));
    for (std::size_t i = 0; i < list.size(); ++i) {
      f.pos = static_cast<int>(i);
      BindStmt(list[i]);
    }
    frames_.pop_back();
  }

  void BindRandsequence(Stmt* s) {
    std::unordered_set<std::string_view> declared;
    CollectRandsequenceDeclaredNames(s, declared);
    frames_.push_back(NamesFrame(declared));
    for (RsProduction& production : s->rs_productions) {
      for (RsRule& rule : production.rules) {
        BindList(rule.weight_code);
        for (RsProd& prod : rule.prods) BindList(prod.code_stmts);
      }
    }
    frames_.pop_back();
  }

  void BindUnderStmtBindings(
      Stmt* sub, const std::unordered_set<std::string_view>& bound) {
    frames_.push_back(NamesFrame(bound));
    BindStmt(sub);
    frames_.pop_back();
  }

  void BindChildren(Stmt* s) {
    if (s->kind == StmtKind::kIf) {
      BindUnderStmtBindings(s->then_branch, MatchesBindingsOf(s->condition));
      BindStmt(s->else_branch);
      return;
    }
    if (!s->case_matches) {
      ForEachChildStmt(s, [this](Stmt* sub) { BindStmt(sub); });
      return;
    }
    for (CaseItem& ci : s->case_items) {
      std::unordered_set<std::string_view> bound;
      for (const Expr* p : ci.patterns)
        ForEachPatternBinding(p, [&](const Expr* b) { bound.insert(b->text); });
      BindUnderStmtBindings(ci.body, bound);
    }
  }

  void BindStmt(Stmt* s) {
    if (s == nullptr) return;
    BindDeclaredTypes(s);
    if (s->kind == StmtKind::kBlock) {
      BindList(s->stmts);
      return;
    }
    if (s->kind == StmtKind::kFork) {
      BindList(s->fork_stmts);
      return;
    }
    std::unordered_set<std::string_view> header;
    for (std::string_view n : ForHeaderDeclaredNames(s)) header.insert(n);
    header.insert(s->foreach_vars.begin(), s->foreach_vars.end());
    frames_.push_back(NamesFrame(header));
    BindBareCallStmt(s);
    ForEachChildExpr(s, [this](Expr* e) { BindExpr(e); });
    if (s->kind == StmtKind::kRandsequence) {
      BindRandsequence(s);
    } else {
      BindChildren(s);
    }
    frames_.pop_back();
  }

  const CompilationUnit& unit_;
  Arena& arena_;
  ProvidedNameCache provided_;
  std::deque<Frame> frames_;
};

}  // namespace

void BindBlockImports(const CompilationUnit& unit, Arena& arena) {
  BlockImportBinder binder(unit, arena);
  for (const std::vector<ModuleDecl*>* scopes :
       {&unit.modules, &unit.interfaces, &unit.programs, &unit.checkers}) {
    for (const ModuleDecl* decl : *scopes) binder.BindItems(decl->items);
  }
  for (const PackageDecl* pkg : unit.packages) binder.BindItems(pkg->items);
  binder.BindItems(unit.cu_items);
  for (ClassDecl* cls : unit.classes) binder.BindClass(cls);
}

}  // namespace delta
