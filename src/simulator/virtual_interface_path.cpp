#include "simulator/virtual_interface_path.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "elaborator/assertion_walk.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "parser/parser_token_skips.h"
#include "simulator/class_object.h"
#include "simulator/clocking.h"
#include "simulator/component_names.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_function_args_scoped.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/virtual_interface.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"

namespace delta {
namespace {

constexpr std::array kOperands = {
    &Expr::lhs,        &Expr::rhs,  &Expr::condition, &Expr::true_expr,
    &Expr::false_expr, &Expr::base, &Expr::index,     &Expr::index_end};
constexpr std::array kOperandLists = {&Expr::args, &Expr::elements};

using Operand = decltype(kOperands)::value_type;

bool IsAPathStep(const Expr* e) {
  return e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution;
}

bool IsNamed(const Expr* e) {
  return e->kind == ExprKind::kIdentifier && NamesStorageKey(e->text);
}

bool NamesNothing(const Expr* e) {
  return IsNamed(e) && e->text == kStorageKeyMark;
}

bool MaySkip(const Expr* e, Operand operand) {
  if (e->kind == ExprKind::kTernary)
    return operand == &Expr::true_expr || operand == &Expr::false_expr;
  return e->kind == ExprKind::kBinary && operand == &Expr::rhs &&
         (e->op == TokenKind::kAmpAmp || e->op == TokenKind::kPipePipe ||
          e->op == TokenKind::kArrow || e->op == TokenKind::kAmpAmpAmp);
}

bool OnlyTypesItsArguments(const Expr* e) {
  return e->kind == ExprKind::kSystemCall &&
         (e->callee == "$bits" || e->callee == "$typename");
}

bool ReadsArgumentsLater(std::string_view task) {
  return task.starts_with("$strobe") || task.starts_with("$monitor") ||
         task.starts_with("$fstrobe") || task.starts_with("$fmonitor");
}

bool StaysAsWritten(const Expr* e, SimContext& ctx) {
  if (ctx.FindDeferredArgSnapshot(e) != nullptr) return true;
  if (e->kind == ExprKind::kCall)
    return !ctx.FindSequenceInstanceEndpoint(e).empty();
  return e->kind == ExprKind::kSystemCall &&
         (ReadsArgumentsLater(e->callee) ||
          GetGlobalVpiContext().ResolveSystf(std::string(e->callee).c_str()) !=
              nullptr);
}

bool ReadsAMember(const Expr* access, SimContext& ctx) {
  if (const ClassTypeInfo* cls = DeclaredClassOfHandle(access->lhs, ctx))
    return cls->FindProperty(access->rhs->text) != nullptr;
  return StructMemberField(access, ctx) != nullptr ||
         ctx.FindVariable(HierarchicalReferenceName(access)) != nullptr;
}

bool ActsWhenRead(const Expr* e, SimContext& ctx) {
  switch (e->kind) {
    case ExprKind::kCall:
    case ExprKind::kSystemCall:
      return true;
    case ExprKind::kMemberAccess:
      return !ReadsAMember(e, ctx);
    case ExprKind::kIdentifier:
      return e->text != "$" &&
             !NameDenotesVariable(IdentifierLookupKey(e), ctx) &&
             !ClassScopeDeclares(e->text, ctx);
    case ExprKind::kUnary:
    case ExprKind::kPostfixUnary:
      return e->op == TokenKind::kPlusPlus || e->op == TokenKind::kMinusMinus;
    case ExprKind::kBinary:
      return e->op == TokenKind::kEq || IsCompoundAssignOp(e->op);
    default:
      return false;
  }
}

bool BaseActsWhenRead(const Expr* base, SimContext& ctx) {
  while (base->kind != ExprKind::kIdentifier) {
    if (base->kind == ExprKind::kMemberAccess) {
      base = base->lhs;
    } else if (base->kind != ExprKind::kSelect ||
               AnySubExpr(base->index, [&ctx](const Expr* e) {
                 return ActsWhenRead(e, ctx);
               })) {
      return true;
    } else {
      base = base->base;
    }
  }
  return false;
}

bool HoldsStorage(std::string_view name, SimContext& ctx) {
  return ctx.FindVariable(name) != nullptr ||
         ctx.FindArrayInfo(name) != nullptr || ctx.FindQueue(name) != nullptr ||
         ctx.FindAssocArray(name) != nullptr || ctx.FindNet(name) != nullptr;
}

template <typename Statement, typename Fn>
void ForEachExprOf(Statement& stmt, const Fn& fn) {
  if (stmt.kind == StmtKind::kCase) {
    fn(stmt.condition);
    for (auto& item : stmt.case_items) {
      for (auto& pattern : item.patterns) fn(pattern);
    }
    return;
  }
  fn(stmt.lhs);
  if (stmt.kind != StmtKind::kForce && stmt.kind != StmtKind::kAssign)
    fn(stmt.rhs);
  fn(stmt.expr);
  fn(stmt.var_init);
  for (auto& event : stmt.events) fn(event.signal);
  for (auto& event : stmt.wait_order_events) fn(event);
}

bool WaitsBeforeItAssigns(const Stmt& stmt) {
  return stmt.kind == StmtKind::kBlockingAssign &&
         (stmt.delay != nullptr || stmt.cycle_delay != nullptr ||
          !stmt.events.empty());
}

class PathNamer {
 public:
  PathNamer(Naming naming, SimContext& ctx, Arena& arena)
      : naming_(naming),
        ctx_(ctx),
        arena_(arena),
        names_(ctx.Components()),
        copies_(names_.Copies(naming)) {
    if (naming_ == Naming::kAhead) ctx_.GetDiag().PushSuppress();
  }
  ~PathNamer() {
    if (naming_ == Naming::kAhead) ctx_.GetDiag().PopSuppress();
  }
  PathNamer(const PathNamer&) = delete;
  PathNamer& operator=(const PathNamer&) = delete;

  template <typename Node>
  Node* Named(Node* e) {
    const NamedPath kNamed = Walk(e);
    return kNamed.node != nullptr ? kNamed.node : e;
  }

  const Stmt* Named(const Stmt* stmt);
  Expr* WithOperandsNamed(const Expr* e, Operand known = nullptr,
                          Expr* named = nullptr);

 private:
  NamedPath Walk(const Expr* e);
  NamedPath OfMember(const Expr* access);
  NamedPath OfSelect(const Expr* select);
  NamedPath Component(const Expr* access, uint64_t scope);
  NamedPath Reached(const Expr* access, uint64_t scope);
  NamedPath ElementOfScope(Expr* select);
  NamedPath AtNull(const Expr* access);
  NamedPath LeftAsWritten();
  Expr* NamedAhead(Expr* e);
  Expr* OperandNamed(const Expr* e, Operand operand);
  Expr* CopyWith(const Expr* e, const NamedOperands& operands);
  Expr* Name(std::string_view key, const Expr* path);

  Naming naming_;
  SimContext& ctx_;
  Arena& arena_;
  ComponentNames& names_;
  ComponentCopies& copies_;
  size_t left_as_written_ = 0;
  bool reached_null_ = false;
  const Expr* target_ = nullptr;
  NamedPath named_target_;
};

Expr* PathNamer::Name(std::string_view key, const Expr* path) {
  std::string marked(kStorageKeyMark);
  marked += key;
  auto* name = arena_.Create<Expr>();
  name->kind = ExprKind::kIdentifier;
  name->range = path->range;
  name->text = *arena_.Create<std::string>(std::move(marked));
  name->written_name =
      *arena_.Create<std::string>(HierarchicalReferenceName(path));
  names_.NoteCopy(name, path, naming_);
  return name;
}

NamedPath PathNamer::LeftAsWritten() {
  ++left_as_written_;
  return {};
}

NamedPath PathNamer::AtNull(const Expr* access) {
  if (naming_ == Naming::kAhead) return LeftAsWritten();
  reached_null_ = true;
  ReportNullVirtualInterface(access->range.start, ctx_);
  return {.node = Name({}, access), .scope = 0};
}

NamedPath PathNamer::Reached(const Expr* access, uint64_t scope) {
  const std::string kKey =
      VirtualInterfaceComponentName(scope, access->rhs->text, ctx_);
  const ClockingManager* blocks = ctx_.GetClockingManager();
  const bool kIsBlock = blocks != nullptr && blocks->Find(kKey) != nullptr;
  Expr* name = Name(kKey, access);
  if (!kIsBlock && HoldsStorage(name->text, ctx_))
    return {.node = name, .scope = 0};
  if (!kIsBlock && !ctx_.ResolveInstanceScope(name->text).empty())
    return {.node = name, .scope = ctx_.VirtualInterfaceHandle(kKey)};
  auto* member = arena_.Create<Expr>(*access);
  member->lhs = Name(ctx_.VirtualInterfaceScope(scope), access->lhs);
  names_.NoteCopy(member, access, naming_);
  return {.node = member,
          .scope = kIsBlock ? 0 : ctx_.VirtualInterfaceHandle(kKey)};
}

NamedPath PathNamer::Component(const Expr* access, uint64_t scope) {
  auto [it, added] = copies_.reached.try_emplace({access, scope});
  if (added) it->second = Reached(access, scope);
  return it->second;
}

NamedPath PathNamer::OfMember(const Expr* access) {
  const size_t kLeft = left_as_written_;
  const NamedPath kHolder = Walk(access->lhs);
  Expr* holder = kHolder.node != nullptr ? kHolder.node : access->lhs;
  if (NamesNothing(holder)) return kHolder;
  uint64_t scope = kHolder.scope;
  if (scope == 0 && !IsNamed(holder)) {
    if (naming_ == Naming::kAhead &&
        (left_as_written_ != kLeft || BaseActsWhenRead(holder, ctx_))) {
      return LeftAsWritten();
    }
    const VirtualInterfaceBase kBase =
        ResolveVirtualInterfaceBaseExpr(holder, ctx_, arena_);
    if (kBase.is_virtual_interface && kBase.handle == kNullVirtualInterface)
      return AtNull(access);
    scope = kBase.handle;
  }
  if (scope != 0) return Component(access, scope);
  return {.node = WithOperandsNamed(access, &Expr::lhs, holder), .scope = 0};
}

NamedPath PathNamer::ElementOfScope(Expr* select) {
  const std::string kMarked = EvaluatedHierarchicalPath(select, ctx_, arena_);
  const std::string_view kKey = WithoutScopeMark(kMarked);
  const uint64_t kScope = ctx_.VirtualInterfaceHandle(kKey);
  auto [it, added] = copies_.reached.try_emplace({select, kScope});
  if (added) {
    const bool kIsInstance = !ctx_.ResolveInstanceScope(kMarked).empty();
    it->second = {.node = kIsInstance ? Name(kKey, select) : select,
                  .scope = kScope};
  }
  return it->second;
}

NamedPath PathNamer::OfSelect(const Expr* select) {
  const NamedPath kBase = Walk(select->base);
  Expr* base = kBase.node != nullptr ? kBase.node : select->base;
  if (NamesNothing(base)) return kBase;
  Expr* named = WithOperandsNamed(select, &Expr::base, base);
  return kBase.scope != 0 ? ElementOfScope(named)
                          : NamedPath{.node = named, .scope = 0};
}

NamedPath PathNamer::Walk(const Expr* e) {
  if (!names_.LeavesAPathToName(e) || StaysAsWritten(e, ctx_)) return {};
  if (e == target_) return named_target_;
  if (IsAPathStep(e)) return OfMember(e);
  if (e->kind == ExprKind::kSelect && e->base != nullptr) return OfSelect(e);
  Expr* named = WithOperandsNamed(e);
  const bool kCallsNothing = e->kind == ExprKind::kCall && named != nullptr &&
                             named->lhs != nullptr && NamesNothing(named->lhs);
  return {.node = kCallsNothing ? named->lhs : named, .scope = 0};
}

Expr* PathNamer::NamedAhead(Expr* e) {
  return naming_ == Naming::kAhead
             ? Named(e)
             : PathNamer(Naming::kAhead, ctx_, arena_).Named(e);
}

Expr* PathNamer::OperandNamed(const Expr* e, Operand operand) {
  return MaySkip(e, operand) ? NamedAhead(e->*operand) : Named(e->*operand);
}

Expr* PathNamer::WithOperandsNamed(const Expr* e, Operand known, Expr* named) {
  NamedOperands operands;
  operands.reserve(kOperands.size() + e->args.size() + e->elements.size());
  bool changed = false;
  for (Operand operand : kOperands) {
    operands.push_back(operand == known ? named : OperandNamed(e, operand));
    changed = changed || operands.back() != e->*operand;
  }
  const bool kOnlyTyped = OnlyTypesItsArguments(e);
  for (auto list : kOperandLists) {
    for (Expr* item : e->*list) {
      operands.push_back(kOnlyTyped ? NamedAhead(item) : Named(item));
      changed = changed || operands.back() != item;
    }
  }
  return changed ? CopyWith(e, operands) : nullptr;
}

Expr* PathNamer::CopyWith(const Expr* e, const NamedOperands& operands) {
  auto [it, added] = copies_.exprs.try_emplace({e, operands});
  if (!added) return it->second;
  auto* copy = arena_.Create<Expr>(*e);
  size_t at = 0;
  for (Operand operand : kOperands) copy->*operand = operands[at++];
  for (auto list : kOperandLists) {
    for (Expr*& item : copy->*list) item = operands[at++];
  }
  names_.NoteCopy(copy, e, naming_);
  it->second = copy;
  return copy;
}

const Stmt* PathNamer::Named(const Stmt* stmt) {
  if (!WaitsBeforeItAssigns(*stmt)) named_target_ = Walk(stmt->lhs);
  target_ = stmt->lhs;
  NamedOperands operands;
  bool changed = false;
  ForEachExprOf(*stmt, [&](Expr* written) {
    const bool kMaySkip = stmt->kind == StmtKind::kCase && !operands.empty();
    operands.push_back(kMaySkip ? NamedAhead(written) : Named(written));
    changed = changed || operands.back() != written;
  });
  if (reached_null_) return nullptr;
  if (!changed) return stmt;
  auto [it, added] = copies_.stmts.try_emplace({stmt, operands});
  if (!added) return it->second;
  auto* copy = arena_.Create<Stmt>(*stmt);
  size_t at = 0;
  ForEachExprOf(*copy, [&](Expr*& slot) { slot = operands[at++]; });
  it->second = copy;
  return copy;
}

}  // namespace

const Expr* WithComponentsNamed(const Expr* expr, SimContext& ctx,
                                Arena& arena) {
  ComponentNames& names = ctx.Components();
  if (!names.Enabled() || !names.LeavesAPathToName(expr)) return expr;
  return PathNamer(Naming::kStrict, ctx, arena).Named(names.AsWritten(expr));
}

const Expr* WithArgumentsNamed(const Expr* call, Naming naming, SimContext& ctx,
                               Arena& arena) {
  ComponentNames& names = ctx.Components();
  if (!names.Enabled() || !names.LeavesAPathToName(call)) return call;
  const Expr* named = PathNamer(naming, ctx, arena).WithOperandsNamed(call);
  return named != nullptr ? named : call;
}

const Stmt* WithComponentsNamed(const Stmt* stmt, SimContext& ctx,
                                Arena& arena) {
  ComponentNames& names = ctx.Components();
  if (!names.Enabled()) return stmt;
  bool leaves_a_path = false;
  ForEachExprOf(*stmt, [&](const Expr* e) {
    leaves_a_path = leaves_a_path || names.LeavesAPathToName(e);
  });
  return leaves_a_path ? PathNamer(Naming::kStrict, ctx, arena).Named(stmt)
                       : stmt;
}

}  // namespace delta
