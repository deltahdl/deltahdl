#include "parser/expr_substitute.h"

#include <cstddef>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"

namespace delta {

static Expr* SubstituteInOperands(const Expr* e, const ActualsByFormal& actuals,
                                  Arena& arena);

static Expr* SubstituteAroundName(const Expr* e, const ActualsByFormal& actuals,
                                  Arena& arena) {
  return e->kind == ExprKind::kIdentifier
             ? SubstituteInOperands(e, actuals, arena)
             : SubstituteFormals(e, actuals, arena);
}

Expr* SubstituteFormals(const Expr* e, const ActualsByFormal& actuals,
                        Arena& arena) {
  if (e == nullptr) return nullptr;
  if (e->kind == ExprKind::kIdentifier && e->scope_prefix.empty()) {
    auto it = actuals.find(e->text);
    if (it != actuals.end() && it->second != nullptr) return it->second;
  }
  return SubstituteInOperands(e, actuals, arena);
}

static Expr* SubstituteInOperands(const Expr* e, const ActualsByFormal& actuals,
                                  Arena& arena) {
  auto* copy = arena.Create<Expr>(*e);
  const bool kNamesAMember = e->kind == ExprKind::kMemberAccess;
  copy->lhs = kNamesAMember && e->is_scope_resolution
                  ? SubstituteAroundName(e->lhs, actuals, arena)
                  : SubstituteFormals(e->lhs, actuals, arena);
  copy->rhs = kNamesAMember ? SubstituteAroundName(e->rhs, actuals, arena)
                            : SubstituteFormals(e->rhs, actuals, arena);
  copy->condition = SubstituteFormals(e->condition, actuals, arena);
  copy->true_expr = SubstituteFormals(e->true_expr, actuals, arena);
  copy->false_expr = SubstituteFormals(e->false_expr, actuals, arena);
  copy->base = SubstituteFormals(e->base, actuals, arena);
  copy->index = SubstituteFormals(e->index, actuals, arena);
  copy->index_end = SubstituteFormals(e->index_end, actuals, arena);
  copy->with_expr = SubstituteFormals(e->with_expr, actuals, arena);
  copy->stream_range = SubstituteFormals(e->stream_range, actuals, arena);
  copy->repeat_count = SubstituteFormals(e->repeat_count, actuals, arena);
  for (auto& sub : copy->elements) sub = SubstituteFormals(sub, actuals, arena);
  for (auto& sub : copy->args) sub = SubstituteFormals(sub, actuals, arena);
  return copy;
}

ActualsByFormal BindActuals(const std::vector<std::string_view>& formals,
                            const Expr* instance) {
  ActualsByFormal actuals;
  if (instance->kind != ExprKind::kCall) return actuals;
  size_t named = instance->arg_names.size();
  size_t positional = instance->args.size() - named;
  for (size_t i = 0; i < positional && i < formals.size(); ++i) {
    actuals[formals[i]] = instance->args[i];
  }
  for (size_t i = 0; i < named; ++i) {
    actuals[instance->arg_names[i]] = instance->args[positional + i];
  }
  return actuals;
}

ActualsByFormal BindActualsWithDefaults(
    const std::vector<std::string_view>& formals,
    const std::vector<Expr*>& defaults, const Expr* instance) {
  ActualsByFormal actuals = BindActuals(formals, instance);
  for (size_t i = 0; i < formals.size() && i < defaults.size(); ++i) {
    if (defaults[i] == nullptr) continue;
    auto it = actuals.find(formals[i]);
    if (it == actuals.end() || it->second == nullptr) {
      actuals[formals[i]] = defaults[i];
    }
  }
  return actuals;
}

namespace {

bool IsEdgeEvent(const Expr* e) {
  return e->kind == ExprKind::kUnary &&
         (e->op == TokenKind::kKwPosedge || e->op == TokenKind::kKwNegedge ||
          e->op == TokenKind::kKwEdge);
}

bool IsJoint(const Expr* e, TokenKind op) {
  return e->kind == ExprKind::kBinary && e->op == op;
}

Expr* JoinEvents(TokenKind op, Expr* lhs, Expr* rhs, Arena& arena) {
  auto* joint = arena.Create<Expr>();
  joint->kind = ExprKind::kBinary;
  joint->op = op;
  joint->lhs = lhs;
  joint->rhs = rhs;
  joint->range.start = lhs->range.start;
  return joint;
}

struct EdgeSpelling {
  TokenKind op;
  std::string_view text;
};

EdgeSpelling SpellEdge(Edge edge) {
  if (edge == Edge::kPosedge) return {TokenKind::kKwPosedge, "posedge"};
  if (edge == Edge::kNegedge) return {TokenKind::kKwNegedge, "negedge"};
  return {TokenKind::kKwEdge, "edge"};
}

Expr* ConjoinGuards(Expr* own, Expr* other, Arena& arena) {
  if (own == nullptr) return other;
  if (other == nullptr) return own;
  auto* both = arena.Create<Expr>();
  both->kind = ExprKind::kBinary;
  both->op = TokenKind::kAmpAmp;
  both->lhs = own;
  both->rhs = other;
  both->range = own->range;
  return both;
}

void CollectEvents(Expr* e, std::vector<EventExpr>& out) {
  if (IsJoint(e, TokenKind::kKwOr)) {
    CollectEvents(e->lhs, out);
    CollectEvents(e->rhs, out);
    return;
  }
  EventExpr ev;
  if (IsJoint(e, TokenKind::kKwIff)) {
    ev.iff_condition = e->rhs;
    e = e->lhs;
  }
  ev.signal = e;
  if (IsEdgeEvent(e)) {
    ev.edge = e->op == TokenKind::kKwPosedge   ? Edge::kPosedge
              : e->op == TokenKind::kKwNegedge ? Edge::kNegedge
                                               : Edge::kEdge;
    ev.signal = e->lhs;
  }
  out.push_back(ev);
}

}  // namespace

Expr* EventAsActual(const EventExpr& ev, SourceLoc loc, Arena& arena) {
  Expr* event = ev.signal;
  if (ev.edge != Edge::kNone) {
    EdgeSpelling spelling = SpellEdge(ev.edge);
    event = arena.Create<Expr>();
    event->kind = ExprKind::kUnary;
    event->op = spelling.op;
    event->text = spelling.text;
    event->range.start = loc;
    event->lhs = ev.signal;
  }
  if (ev.iff_condition == nullptr) return event;
  return JoinEvents(TokenKind::kKwIff, event, ev.iff_condition, arena);
}

Expr* EitherEventActual(Expr* lhs, Expr* rhs, Arena& arena) {
  return JoinEvents(TokenKind::kKwOr, lhs, rhs, arena);
}

bool IsEventActual(const Expr* actual) {
  return actual != nullptr &&
         (IsEdgeEvent(actual) || IsJoint(actual, TokenKind::kKwIff) ||
          IsJoint(actual, TokenKind::kKwOr));
}

const PropertyExprNode* ActualTree(const Expr* actual) {
  return actual->property_actual != nullptr ? actual->property_actual
                                            : actual->sequence_reading;
}

std::vector<EventExpr> EventsOfActual(Expr* actual) {
  std::vector<EventExpr> events;
  CollectEvents(actual, events);
  return events;
}

void AppendActualEvents(const EventExpr& ev, Expr* actual, Arena& arena,
                        std::vector<EventExpr>& out) {
  for (const EventExpr& event : EventsOfActual(actual)) {
    EventExpr copy = ev;
    copy.edge = event.edge;
    copy.signal = event.signal;
    copy.iff_condition =
        ConjoinGuards(ev.iff_condition, event.iff_condition, arena);
    out.push_back(copy);
  }
}

static std::string PathName(const Expr* path) {
  if (path->kind != ExprKind::kMemberAccess) return std::string(path->text);
  std::string_view joint = path->is_scope_resolution ? "::" : ".";
  return PathName(path->lhs) + std::string(joint) +
         std::string(path->rhs->text);
}

std::string InstanceDeclName(const Expr* instance) {
  if (instance == nullptr) return {};
  if (instance->kind == ExprKind::kCall) {
    if (!instance->callee.empty()) return std::string(instance->callee);
    return PathName(instance->lhs);
  }
  return PathName(instance);
}

Expr* SelfDeterminedActual(Expr* actual, Arena& arena) {
  bool is_operator = actual->kind == ExprKind::kBinary ||
                     actual->kind == ExprKind::kUnary ||
                     actual->kind == ExprKind::kTernary;
  if (!is_operator || actual->property_actual != nullptr ||
      IsEventActual(actual)) {
    return actual;
  }
  auto* bits = arena.Create<Expr>();
  bits->kind = ExprKind::kSystemCall;
  bits->callee = "$bits";
  bits->range = actual->range;
  bits->args.push_back(actual);
  auto* cast = arena.Create<Expr>();
  cast->kind = ExprKind::kCast;
  cast->range = actual->range;
  cast->lhs = actual;
  cast->rhs = bits;
  return cast;
}

Expr* CastUntypedActual(Expr* actual, TokenKind type_kw, Arena& arena) {
  return type_kw == TokenKind::kKwUntyped ? SelfDeterminedActual(actual, arena)
                                          : actual;
}

bool IsSelfDeterminedCast(const Expr* cast) {
  return cast->rhs != nullptr && !cast->rhs->args.empty() &&
         cast->rhs->args[0] == cast->lhs;
}

bool SamePath(const Expr* a, const Expr* b) {
  if (a == nullptr || b == nullptr || a->kind != b->kind) return false;
  if (a->kind == ExprKind::kMemberAccess) {
    return a->is_scope_resolution == b->is_scope_resolution &&
           SamePath(a->lhs, b->lhs) && SamePath(a->rhs, b->rhs);
  }
  if (a->kind == ExprKind::kSelect) {
    return a->index_end == nullptr && b->index_end == nullptr &&
           SamePath(a->base, b->base) && SamePath(a->index, b->index);
  }
  if (a->kind == ExprKind::kIntegerLiteral) return a->int_val == b->int_val;
  return a->text == b->text && a->scope_prefix == b->scope_prefix;
}

}  // namespace delta
