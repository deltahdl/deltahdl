#include "elaborator/data_declared_before_use.h"

#include <algorithm>
#include <format>
#include <functional>
#include <iterator>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/unit_scope_order.h"
#include "parser/ast_assertion_text.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using OuterScopes = std::function<bool(const AssertionRead& use)>;

using Declarations = std::unordered_map<std::string_view, SourceLoc>;

bool DeclaresData(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kVarDecl ||
         item.kind == ModuleItemKind::kNetDecl ||
         item.kind == ModuleItemKind::kParamDecl;
}

Declarations DataDeclarationsOf(const std::vector<ModuleItem*>& items) {
  Declarations found;
  for (const ModuleItem* item : items)
    if (DeclaresData(*item)) found.emplace(item->name, item->loc);
  return found;
}

using EventSignals = std::unordered_set<const Expr*>;

void AddEventSignals(const std::vector<EventExpr>& events, EventSignals& out) {
  for (const EventExpr& ev : events) out.insert(ev.signal);
}

void CollectEventSignals(const Stmt* s, EventSignals& out) {
  if (s == nullptr) return;
  AddEventSignals(s->events, out);
  ForEachChildStmt(s, [&](Stmt* const& sub) { CollectEventSignals(sub, out); });
}

void AddEnumConstants(const DataType& type, SourceLoc loc, Declarations& out) {
  ForEachEnumTypeIn(type, [&](std::string_view, const DataType& enumeration) {
    for (const EnumMember& member : enumeration.enum_members)
      out.emplace(member.name, loc);
  });
}

void AddConstantsAndLets(const ModuleItem& item, SourceLoc loc,
                         Declarations& out) {
  AddEnumConstants(item.data_type, loc, out);
  AddEnumConstants(item.typedef_type, loc, out);
  if (item.kind == ModuleItemKind::kLetDecl) out.emplace(item.name, loc);
}

Declarations ConstantsAndLetsOf(const std::vector<ModuleItem*>& items) {
  Declarations found;
  for (const ModuleItem* item : items)
    AddConstantsAndLets(*item, item->loc, found);
  return found;
}

bool DeclaresSequenceOrProperty(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kSequenceDecl ||
         item.kind == ModuleItemKind::kPropertyDecl;
}

Declarations SequencesAndPropertiesOf(const std::vector<ModuleItem*>& items) {
  Declarations found;
  for (const ModuleItem* item : items)
    if (DeclaresSequenceOrProperty(*item)) found.emplace(item->name, item->loc);
  return found;
}

bool DeclaresType(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kTypedef ||
         item.kind == ModuleItemKind::kClassDecl;
}

Declarations TypesOf(const std::vector<ModuleItem*>& items) {
  Declarations found;
  for (const ModuleItem* item : items)
    if (DeclaresType(*item)) found.emplace(item->name, item->loc);
  return found;
}

Declarations TypesOf(const std::vector<Stmt*>& stmts) {
  Declarations found;
  for (const Stmt* s : stmts)
    if (s->decl_item != nullptr && DeclaresType(*s->decl_item))
      found.emplace(s->decl_item->name, s->range.start);
  return found;
}

Declarations ConstantsAndLetsOf(const std::vector<Stmt*>& stmts) {
  Declarations found;
  for (const Stmt* s : stmts) {
    AddEnumConstants(s->var_decl_type, s->range.start, found);
    if (s->decl_item != nullptr)
      AddConstantsAndLets(*s->decl_item, s->range.start, found);
  }
  return found;
}

void CollectTargetRoots(const Expr* e, std::vector<const Expr*>& out) {
  if (e->kind == ExprKind::kIdentifier) {
    if (e->scope_prefix.empty()) out.push_back(e);
  } else if (e->kind == ExprKind::kSelect) {
    CollectTargetRoots(e->base, out);
  } else if (e->kind == ExprKind::kMemberAccess) {
    CollectTargetRoots(e->lhs, out);
  } else if (e->kind == ExprKind::kConcatenation) {
    for (const Expr* element : e->elements) CollectTargetRoots(element, out);
  }
}

bool NamesATarget(StmtKind kind) {
  switch (kind) {
    case StmtKind::kBlockingAssign:
    case StmtKind::kNonblockingAssign:
    case StmtKind::kAssign:
    case StmtKind::kDeassign:
    case StmtKind::kForce:
    case StmtKind::kRelease:
      return true;
    default:
      return false;
  }
}

void CollectTargets(const Stmt* s,
                    const std::unordered_set<std::string_view>& locals,
                    std::vector<const Expr*>& out) {
  if (s == nullptr) return;
  if (NamesATarget(s->kind)) {
    std::vector<const Expr*> roots;
    CollectTargetRoots(s->lhs, roots);
    for (const Expr* root : roots)
      if (locals.count(root->text) == 0) out.push_back(root);
  }
  ForEachChildStmt(s,
                   [&](Stmt* const& sub) { CollectTargets(sub, locals, out); });
}

void CollectTypeReads(const DataType& type, std::vector<const Expr*>& out) {
  CollectBareIdents(type.written_type_ref, out);
  CollectBareIdents(type.packed_dim_left, out);
  CollectBareIdents(type.packed_dim_right, out);
  for (const auto& [kLeft, kRight] : type.extra_packed_dims) {
    CollectBareIdents(kLeft, out);
    CollectBareIdents(kRight, out);
  }
}

void CollectPropertyReads(const ClassMember& member,
                          std::vector<const Expr*>& out) {
  CollectBareIdents(member.init_expr, out);
  CollectTypeReads(member.data_type, out);
  for (const Expr* dim : member.unpacked_dims) CollectBareIdents(dim, out);
}

void CollectItemReads(const ModuleItem& item, std::vector<const Expr*>& out) {
  if (item.kind == ModuleItemKind::kContAssign)
    CollectBareIdents(item.assign_rhs, out);
  else if (DeclaresData(item))
    CollectBareIdents(item.init_expr, out);
  CollectBareIdents(item.gen_cond, out);
  CollectTypeReads(item.data_type, out);
  CollectBareIdents(item.typedef_type.written_type_ref, out);
  for (const Expr* dim : item.unpacked_dims) CollectBareIdents(dim, out);
  for (const EventExpr& ev : item.sensitivity) {
    CollectBareIdents(ev.signal, out);
    CollectBareIdents(ev.iff_condition, out);
  }
  for (const auto& case_item : item.gen_case_items)
    for (const Expr* pattern : case_item.patterns)
      CollectBareIdents(pattern, out);
}

void CollectLocalDeclarationReads(const Stmt& s,
                                  std::vector<const Expr*>& out) {
  if (s.kind == StmtKind::kBlockItemDecl) CollectItemReads(*s.decl_item, out);
  if (s.kind != StmtKind::kVarDecl) return;
  CollectTypeReads(s.var_decl_type, out);
  CollectBareIdents(s.var_init, out);
  for (const Expr* dim : s.var_unpacked_dims) CollectBareIdents(dim, out);
}

Declarations LocalDeclarationsOf(const std::vector<Stmt*>& stmts,
                                 Declarations around) {
  for (const Stmt* s : stmts) {
    if (s->kind == StmtKind::kVarDecl)
      around.emplace(s->var_name, s->range.start);
  }
  return around;
}

Declarations NamesAStatementBinds(
    const Stmt& s, const std::unordered_set<std::string_view>& bound) {
  Declarations names;
  for (std::string_view name : bound) names.emplace(name, s.range.start);
  for (std::string_view name : ForHeaderDeclaredNames(&s))
    names.emplace(name, s.range.start);
  for (std::string_view name : s.foreach_vars)
    names.emplace(name, s.range.start);
  return names;
}

void CollectBodyUses(const std::vector<Stmt*>& body,
                     std::unordered_set<std::string_view> locals,
                     std::vector<const Expr*>& out) {
  for (const Stmt* s : body) CollectProcLocalNames(s, locals);
  for (const Stmt* s : body) {
    CollectProcRhsIdents(s, locals, out);
    CollectTargets(s, locals, out);
  }
}

bool IsAssertionItem(ModuleItemKind kind) {
  switch (kind) {
    case ModuleItemKind::kAssertProperty:
    case ModuleItemKind::kAssumeProperty:
    case ModuleItemKind::kCoverProperty:
    case ModuleItemKind::kCoverSequence:
    case ModuleItemKind::kRestrictProperty:
      return true;
    default:
      return false;
  }
}

AssertionRead ReadOf(const Expr& use) {
  return {.name = use.text,
          .loc = use.range.start,
          .heads_member_access = false,
          .may_name_type = use.may_name_type,
          .may_name_sequence = false};
}

void CollectAssertionReads(const Stmt* s, std::vector<AssertionRead>& out) {
  if (s == nullptr) return;
  std::vector<const Expr*> reads;
  CollectBareIdents(s->assert_expr, reads);
  CollectBareIdents(s->assert_disable_iff, reads);
  for (const EventExpr& ev : s->assert_clock) {
    CollectBareIdents(ev.signal, reads);
    CollectBareIdents(ev.iff_condition, reads);
  }
  std::vector<AssertionRead> own = s->assertion_reads;
  for (const Expr* read : reads) own.push_back(ReadOf(*read));
  for (AssertionRead& read : own)
    read.may_name_sequence =
        s->is_procedural_concurrent || s->is_concurrent_clocked;
  std::ranges::move(own, std::back_inserter(out));
  ForEachChildStmt(s,
                   [&](Stmt* const& sub) { CollectAssertionReads(sub, out); });
}

std::vector<AssertionRead> AssertionReadsOf(
    const std::vector<Stmt*>& body,
    std::unordered_set<std::string_view> locals = {}) {
  std::vector<AssertionRead> reads;
  for (const Stmt* s : body) {
    CollectProcLocalNames(s, locals);
    CollectAssertionReads(s, reads);
  }
  std::erase_if(reads, [&](const AssertionRead& read) {
    return locals.contains(read.name);
  });
  return reads;
}

std::vector<AssertionRead> SubroutineAssertionReads(
    const ModuleItem& subroutine) {
  std::unordered_set<std::string_view> locals;
  CollectSubroutineLocalNames(&subroutine, locals);
  return AssertionReadsOf(subroutine.func_body_stmts, std::move(locals));
}

std::vector<AssertionRead> AssertionReadsOfItem(
    const ModuleItem& item, const std::vector<Stmt*>& statements) {
  std::vector<AssertionRead> reads;
  if (IsAssertionItem(item.kind)) reads = item.assertion_reads;
  for (AssertionRead& read : reads) read.may_name_sequence = true;
  if (item.kind == ModuleItemKind::kTaskDecl ||
      item.kind == ModuleItemKind::kFunctionDecl) {
    std::ranges::move(SubroutineAssertionReads(item),
                      std::back_inserter(reads));
  }
  std::ranges::move(AssertionReadsOf(statements), std::back_inserter(reads));
  return reads;
}

void CollectSubroutineUses(const ModuleItem& subroutine,
                           std::vector<const Expr*>& out) {
  std::unordered_set<std::string_view> locals;
  CollectSubroutineLocalNames(&subroutine, locals);
  CollectBodyUses(subroutine.func_body_stmts, std::move(locals), out);
}

bool ImportReaches(const CompilationUnit& unit, ProvidedNameCache& provided,
                   const std::vector<ModuleItem*>& items,
                   const AssertionRead& use) {
  return std::ranges::any_of(items, [&](const ModuleItem* item) {
    if (item->kind != ModuleItemKind::kImportDecl ||
        !PrecedesInText(item->loc, use.loc))
      return false;
    const ImportItem& decl = item->import_item;
    if (!decl.is_wildcard) return decl.item_name == use.name;
    return !PackageDeclared(&unit, decl.package_name) ||
           PackageProvidesName(&unit, provided, decl.package_name, use.name);
  });
}

class UseBeforeDeclaration {
 public:
  UseBeforeDeclaration(const CompilationUnit& unit, ProvidedNameCache& provided,
                       const OuterScopes& outer, DiagEngine& diag)
      : unit_(unit), provided_(provided), outer_(outer), diag_(diag) {}

  void Scope(const std::vector<ModuleItem*>& items) {
    scopes_.push_back(DataDeclarationsOf(items));
    constants_and_lets_.push_back(ConstantsAndLetsOf(items));
    sequences_and_properties_.push_back(SequencesAndPropertiesOf(items));
    types_.push_back(TypesOf(items));
    bodies_.push_back(&items);
    for (const ModuleItem* item : items) Item(*item);
    bodies_.pop_back();
    types_.pop_back();
    sequences_and_properties_.pop_back();
    constants_and_lets_.pop_back();
    scopes_.pop_back();
  }

  void Classes(const std::vector<ModuleItem*>& around,
               const std::vector<ClassDecl*>& classes) {
    scopes_.push_back(DataDeclarationsOf(around));
    for (const ClassDecl* cls : classes) ClassBody(*cls);
    scopes_.pop_back();
  }

  void ClassBody(const ClassDecl& cls) {
    Declarations parameters;
    for (const auto& [kName, kDefault] : cls.params)
      parameters.emplace(kName, cls.range.start);
    scopes_.push_back(std::move(parameters));
    Declarations properties;
    std::vector<const Expr*> uses;
    std::vector<const ModuleItem*> methods;
    std::vector<AssertionRead> reads;
    for (const ClassMember* member : cls.members) {
      if (member->kind == ClassMemberKind::kProperty) {
        properties.emplace(member->name, member->loc);
        CollectPropertyReads(*member, uses);
      }
      if (member->kind == ClassMemberKind::kTypedef)
        CollectItemReads(*member->typedef_item, uses);
      if (member->kind == ClassMemberKind::kMethod) {
        CollectSubroutineUses(*member->method, uses);
        std::ranges::move(SubroutineAssertionReads(*member->method),
                          std::back_inserter(reads));
        methods.push_back(member->method);
      }
      if (member->kind == ClassMemberKind::kClassDecl)
        ClassBody(*member->nested_class);
    }
    const ClassDecl* outer = std::exchange(class_, &cls);
    scopes_.push_back(std::move(properties));
    for (const Expr* use : uses) Use(*use);
    for (const AssertionRead& read : reads) Use(read);
    for (const ModuleItem* method : methods) Subroutine(*method);
    scopes_.pop_back();
    scopes_.pop_back();
    class_ = outer;
  }

 private:
  void Item(const ModuleItem& item) {
    std::vector<const Expr*> uses;
    CollectItemReads(item, uses);
    const bool kIsSubroutine = item.kind == ModuleItemKind::kTaskDecl ||
                               item.kind == ModuleItemKind::kFunctionDecl;
    const std::vector<Stmt*> kStatements = StatementsOf(item);
    CollectBodyUses(kStatements, {}, uses);
    if (kIsSubroutine) CollectSubroutineUses(item, uses);
    EventSignals signals;
    AddEventSignals(item.sensitivity, signals);
    for (const Stmt* s : kStatements) CollectEventSignals(s, signals);
    for (const Stmt* s : item.func_body_stmts) CollectEventSignals(s, signals);
    for (const Expr* use : uses) {
      AssertionRead read = ReadOf(*use);
      read.may_name_sequence = signals.contains(use);
      Use(read);
    }
    for (const AssertionRead& read : AssertionReadsOfItem(item, kStatements))
      Use(read);
    for (const Stmt* s : kStatements) Procedure(s, {});
    if (kIsSubroutine) Subroutine(item);
    if (item.kind == ModuleItemKind::kClassDecl) ClassBody(*item.class_decl);
    Scope(item.gen_body);
    if (item.gen_else != nullptr) Item(*item.gen_else);
    for (const auto& case_item : item.gen_case_items) Scope(case_item.body);
  }

  static std::vector<Stmt*> StatementsOf(const ModuleItem& item) {
    if (IsProceduralItemKind(item.kind)) return {item.body};
    if (!IsAssertionItem(item.kind)) return {};
    return {item.body, item.assert_pass_stmt, item.assert_fail_stmt};
  }

  void Subroutine(const ModuleItem& subroutine) {
    Declarations formals;
    formals.emplace(subroutine.name, subroutine.loc);
    for (const FunctionArg& formal : subroutine.func_args)
      formals.emplace(formal.name, subroutine.loc);
    Locals(subroutine.func_body_stmts, std::move(formals));
  }

  void Procedure(const Stmt* s,
                 const std::unordered_set<std::string_view>& bound) {
    if (s == nullptr) return;
    Declarations names = NamesAStatementBinds(*s, bound);
    if (s->kind == StmtKind::kBlock || s->kind == StmtKind::kFork) {
      Locals(s->kind == StmtKind::kFork ? s->fork_stmts : s->stmts,
             std::move(names));
      return;
    }
    scopes_.push_back(std::move(names));
    ForEachChildStmtWithBindings(
        s, [&](const Stmt* sub,
               const std::unordered_set<std::string_view>& sub_bound) {
          Procedure(sub, sub_bound);
        });
    scopes_.pop_back();
  }

  void Locals(const std::vector<Stmt*>& stmts, Declarations around) {
    scopes_.push_back(LocalDeclarationsOf(stmts, std::move(around)));
    constants_and_lets_.push_back(ConstantsAndLetsOf(stmts));
    types_.push_back(TypesOf(stmts));
    for (const Stmt* s : stmts) {
      std::vector<const Expr*> reads;
      CollectLocalDeclarationReads(*s, reads);
      for (const Expr* read : reads) Use(*read);
      Procedure(s, {});
    }
    types_.pop_back();
    constants_and_lets_.pop_back();
    scopes_.pop_back();
  }

  bool MayInherit(const ClassDecl& cls, std::string_view name) const {
    for (const ClassDecl* derived = &cls; !derived->base_class.empty();) {
      const ClassDecl* base = FindBaseClass(derived, &unit_);
      if (base == nullptr) return true;
      if (std::ranges::any_of(base->members, [&](const ClassMember* member) {
            return member->kind == ClassMemberKind::kProperty &&
                   member->name == name;
          }))
        return true;
      derived = base;
    }
    return false;
  }

  void Use(const Expr& use) { Use(ReadOf(use)); }

  void Use(const AssertionRead& use) {
    if (class_ != nullptr && MayInherit(*class_, use.name)) return;
    bool declared = false;
    for (const Declarations& scope : scopes_) {
      auto it = scope.find(use.name);
      if (it == scope.end()) continue;
      if (!PrecedesInText(use.loc, it->second)) return;
      declared = true;
    }
    if (!declared || NamesOtherThanDataAbove(use) || ImportedAbove(use) ||
        outer_(use))
      return;
    diag_.ErrorOnce(
        use.loc, std::format("'{}' is used before its declaration", use.name),
        Subclause("6.5"));
  }

  static bool AnyDeclaresAbove(const std::vector<Declarations>& scopes,
                               const AssertionRead& use) {
    return std::ranges::any_of(scopes, [&](const Declarations& scope) {
      auto it = scope.find(use.name);
      return it != scope.end() && PrecedesInText(it->second, use.loc);
    });
  }

  bool NamesOtherThanDataAbove(const AssertionRead& use) const {
    return AnyDeclaresAbove(constants_and_lets_, use) ||
           (use.may_name_sequence &&
            AnyDeclaresAbove(sequences_and_properties_, use)) ||
           (use.may_name_type && AnyDeclaresAbove(types_, use));
  }

  bool ImportedAbove(const AssertionRead& use) const {
    return std::ranges::any_of(bodies_, [&](const auto* items) {
      return ImportReaches(unit_, provided_, *items, use);
    });
  }

  const CompilationUnit& unit_;
  ProvidedNameCache& provided_;
  const OuterScopes& outer_;
  DiagEngine& diag_;
  std::vector<Declarations> scopes_;
  std::vector<Declarations> constants_and_lets_;
  std::vector<Declarations> sequences_and_properties_;
  std::vector<Declarations> types_;
  std::vector<const std::vector<ModuleItem*>*> bodies_;
  const ClassDecl* class_ = nullptr;
};

}  // namespace

static bool UnitNamesAbove(const CompilationUnit& unit,
                           const AssertionRead& use) {
  return std::ranges::any_of(unit.cu_items, [&](const ModuleItem* item) {
    return item->name == use.name && PrecedesInText(item->loc, use.loc);
  });
}

void ReportDataUsedAboveItsDeclaration(
    const ModuleDecl& decl, const CompilationUnit& unit,
    ProvidedNameCache& provided,
    const std::function<bool(std::string_view)>& enclosing, DiagEngine& diag) {
  const OuterScopes kAroundTheModule = [&](const AssertionRead& use) {
    return std::ranges::any_of(
               decl.ports,
               [&](const PortDecl& p) { return p.Declares(use.name); }) ||
           std::ranges::any_of(
               decl.params,
               [&](const auto& param) { return param.first == use.name; }) ||
           ImportReaches(unit, provided, unit.cu_items, use) ||
           UnitNamesAbove(unit, use) || enclosing(use.name);
  };
  UseBeforeDeclaration(unit, provided, kAroundTheModule, diag)
      .Scope(decl.items);
}

void ReportDataUsedAboveItsDeclaration(const CompilationUnit& unit,
                                       ProvidedNameCache& provided,
                                       DiagEngine& diag) {
  const OuterScopes kNoScope = [](const AssertionRead&) { return false; };
  for (const PackageDecl* pkg : unit.packages)
    UseBeforeDeclaration(unit, provided, kNoScope, diag).Scope(pkg->items);
  const OuterScopes kUnitScope = [&](const AssertionRead& use) {
    return ImportReaches(unit, provided, unit.cu_items, use) ||
           UnitNamesAbove(unit, use);
  };
  UseBeforeDeclaration(unit, provided, kUnitScope, diag).Scope(unit.cu_items);
  UseBeforeDeclaration(unit, provided, kUnitScope, diag)
      .Classes(unit.cu_items, unit.classes);
}

}  // namespace delta
