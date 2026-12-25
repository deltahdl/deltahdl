#include "simulator/class_event_property.h"

#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_select_assoc.h"
#include "simulator/eval_semaphore.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/variable.h"

namespace delta {

namespace {

const ClassMember* EventPropertyDecl(const ClassTypeInfo* type,
                                     std::string_view name,
                                     const ClassTypeInfo*& declaring) {
  for (const ClassTypeInfo* t = type; t != nullptr; t = t->parent) {
    for (const ClassMember* member : t->decl->members) {
      if (member->kind != ClassMemberKind::kProperty || member->name != name)
        continue;
      if (member->data_type.kind != DataTypeKind::kEvent ||
          !member->unpacked_dims.empty()) {
        return nullptr;
      }
      declaring = t;
      return member;
    }
  }
  return nullptr;
}

Variable* EventIn(Variable*& slot, Arena& arena) {
  if (slot == nullptr) {
    slot = arena.Create<Variable>();
    slot->value = MakeLogic4VecVal(arena, 1, 0);
    slot->is_event = true;
  }
  return slot;
}

Variable* OnObject(ClassObject* obj, const ClassTypeInfo* type,
                   std::string_view name, Arena& arena) {
  const ClassTypeInfo* declaring = nullptr;
  const ClassMember* member = EventPropertyDecl(type, name, declaring);
  if (member == nullptr) return nullptr;
  if (member->is_static) {
    return EventIn(declaring->static_event_properties[std::string(name)],
                   arena);
  }
  return EventIn(obj->event_properties[obj->SlotName(name, declaring)], arena);
}

Variable* OnClass(const ClassTypeInfo* cls, std::string_view name,
                  Arena& arena) {
  const ClassTypeInfo* declaring = nullptr;
  const ClassMember* member = EventPropertyDecl(cls, name, declaring);
  if (member == nullptr || !member->is_static) return nullptr;
  return EventIn(declaring->static_event_properties[std::string(name)], arena);
}

Variable* OfBareName(std::string_view name, SimContext& ctx, Arena& arena) {
  const ClassTypeInfo* cls = ctx.CurrentMethodClass();
  if (ClassObject* self = ctx.CurrentThis()) {
    if (Variable* ev = OnObject(self, self->LevelRunning(cls), name, arena))
      return ev;
  }
  return cls != nullptr ? OnClass(cls, name, arena) : nullptr;
}

ClassObject* ObjectOfSide(const Expr* side, SimContext& ctx, Arena& arena) {
  if (side->kind != ExprKind::kSelect)
    return HandleSideObject(side, ctx, arena);
  return ctx.GetClassObject(EvalExpr(side, ctx, arena).ToUint64());
}

Variable* OfScopeForm(const Expr* expr, SimContext& ctx, Arena& arena) {
  ClassObject* self = ctx.CurrentThis();
  if (const ClassTypeInfo* level = AncestorLevelNamedBy(self, expr, ctx, arena))
    return OnObject(self, level, expr->rhs->text, arena);
  const ClassTypeInfo* cls =
      ctx.FindClassType(ScopedClassKey(expr->lhs, arena));
  return cls != nullptr ? OnClass(cls, expr->rhs->text, arena) : nullptr;
}

}  // namespace

Variable* ClassEventVariable(const Expr* expr, SimContext& ctx, Arena& arena) {
  if (expr->kind == ExprKind::kIdentifier)
    return OfBareName(expr->text, ctx, arena);
  if (expr->kind != ExprKind::kMemberAccess) return nullptr;
  if (expr->is_scope_resolution) return OfScopeForm(expr, ctx, arena);
  ClassObject* obj = ObjectOfSide(expr->lhs, ctx, arena);
  if (obj == nullptr) return nullptr;
  return OnObject(obj, ClassSearchedThrough(expr, *obj, ctx), expr->rhs->text,
                  arena);
}

static std::optional<std::string> EventIndexText(const AssocArrayObject* keyed,
                                                 const Logic4Vec& index,
                                                 Arena& arena) {
  if (HasUnknownBits(index)) return std::nullopt;
  if (keyed != nullptr) return AssocKeyText(*keyed, index, arena);
  const int64_t kAt = SelectBoundValue(index);
  if (!std::in_range<int32_t>(kAt)) return std::nullopt;
  return std::to_string(static_cast<uint32_t>(kAt));
}

std::string_view NameOfEvent(const Expr* written, SimContext& ctx) {
  return StartsAtAClassMember(written, ctx)
             ? std::string_view{}
             : ScopedOrBareTargetKey(written, ctx.GetArena());
}

static bool SelectsOneElement(const Expr* expr) {
  return expr->kind == ExprKind::kSelect && expr->index_end == nullptr;
}

static std::string_view EventArrayName(const Expr* select, SimContext& ctx) {
  const Expr* root = select;
  while (SelectsOneElement(root)) root = root->base;
  return NameOfEvent(root, ctx);
}

namespace {

struct EventElementPath {
  std::string name;
  const AssocArrayObject* keyed = nullptr;
};

}  // namespace

static std::optional<EventElementPath> EventElementPathOf(
    const Expr* expr, std::string_view array, SimContext& ctx, Arena& arena) {
  if (expr->kind != ExprKind::kSelect) {
    return EventElementPath{.name = std::string(array),
                            .keyed = ctx.FindAssocArray(array)};
  }
  const auto kOuter = EventElementPathOf(expr->base, array, ctx, arena);
  const Logic4Vec kIndex = EvalExpr(expr->index, ctx, arena);
  if (!kOuter) return std::nullopt;
  const AssocArrayObject* keyed = kOuter->keyed;
  if (keyed != nullptr && HasUnknownBits(kIndex))
    WarnUnknownAssocIndex(*keyed, expr, AssocReportName(expr->base), ctx);
  const auto kText = EventIndexText(keyed, kIndex, arena);
  if (!kText) return std::nullopt;
  return EventElementPath{
      .name = std::format("{}[{}]", kOuter->name, *kText),
      .keyed = keyed != nullptr ? keyed->element_assoc : nullptr};
}

static Variable* QueueEventElement(const QueueObject& q, const Expr* select,
                                   SimContext& ctx, Arena& arena) {
  const auto kPos = HeldQueuePosition(select->index, q, ctx, arena);
  return kPos ? ctx.EventOfIdentity(q.elements[*kPos].ToUint64()) : nullptr;
}

static Variable* NewAssocEventElement(std::string key, SimContext& ctx,
                                      Arena& arena) {
  auto* stored =
      arena.Create<std::string>(ctx.ActiveInstancePrefix() + std::move(key));
  Variable* elem = ctx.CreateVariable(*stored, 1);
  elem->is_event = true;
  return elem;
}

static const QueueObject* PropertyEventQueue(const Expr* select,
                                             SimContext& ctx, Arena& arena) {
  if (!SelectsOneElement(select)) return nullptr;
  const QueueObject* q = FindQueueOfBase(select->base, ctx, arena);
  return q != nullptr && q->holds_events ? q : nullptr;
}

static std::optional<Variable*> PropertyArrayEvent(const Expr* select,
                                                   SimContext& ctx,
                                                   Arena& arena) {
  ClassArrayRef ref;
  if (!SelectsOneElement(select) ||
      !ResolveClassArray(select->base, ctx, arena, ref) ||
      !ref.prop->holds_events) {
    return std::nullopt;
  }
  const Logic4Vec kIndex = EvalExpr(select->index, ctx, arena);
  if (HasUnknownBits(kIndex)) return nullptr;
  return ctx.EventOfIdentity(
      ReadClassArrayElement(ref, SelectBoundValue(kIndex), ctx, arena)
          .ToUint64());
}

Variable* EventArrayElement(const Expr* expr, SimContext& ctx, Arena& arena) {
  if (expr->kind != ExprKind::kSelect) return nullptr;
  if (const QueueObject* q = PropertyEventQueue(expr, ctx, arena)) {
    return QueueEventElement(*q, expr, ctx, arena);
  }
  if (const auto kHeld = PropertyArrayEvent(expr, ctx, arena)) return *kHeld;
  const std::string_view kArray = EventArrayName(expr, ctx);
  const Variable* base = ctx.FindVariable(kArray);
  if (base == nullptr || !base->is_event) return nullptr;
  const auto kPath = EventElementPathOf(expr, kArray, ctx, arena);
  if (!kPath) return nullptr;
  if (Variable* elem = ctx.FindVariable(kPath->name)) return elem;
  if (ctx.FindAssocArray(kArray) == nullptr) return nullptr;
  return NewAssocEventElement(kPath->name, ctx, arena);
}

Logic4Vec EventIdentityOf(const Expr* expr, SimContext& ctx, Arena& arena) {
  std::string_view name = expr->kind == ExprKind::kIdentifier ? expr->text : "";
  Variable* event = TriggerTargetEvent(expr, name, ctx);
  uint64_t identity = event != nullptr && event->is_event
                          ? ctx.RegisterEventIdentity(event)
                          : 0;
  return MakeLogic4VecVal(arena, 64, identity);
}

Variable* ContainedEventVariable(const Expr* expr, SimContext& ctx,
                                 Arena& arena) {
  if (Variable* var = StructMemberEvent(expr, ctx)) return var;
  if (Variable* var = ClassEventVariable(expr, ctx, arena)) return var;
  return EventArrayElement(expr, ctx, arena);
}

Variable* TriggerTargetEvent(const Expr* expr, std::string_view name,
                             SimContext& ctx) {
  if (!name.empty()) {
    if (Variable* var = ctx.FindVariable(name)) return var;
  }
  return ContainedEventVariable(expr, ctx, ctx.GetArena());
}

bool EventTriggeredNow(const Variable& event, const SimContext& ctx) {
  return !event.is_null_event &&
         event.triggered_ticks == ctx.CurrentTime().ticks;
}

bool TryClassEventTriggered(const Expr* expr, SimContext& ctx, Arena& arena,
                            Logic4Vec& out) {
  const Expr* access = expr->kind == ExprKind::kCall ? expr->lhs : expr;
  if (access == nullptr || access->kind != ExprKind::kMemberAccess ||
      access->is_scope_resolution || access->rhs->text != "triggered") {
    return false;
  }
  Variable* event = StructMemberEvent(access->lhs, ctx);
  if (event == nullptr) event = ClassEventVariable(access->lhs, ctx, arena);
  if (event == nullptr) return false;
  out = MakeLogic4VecVal(arena, 1, EventTriggeredNow(*event, ctx) ? 1u : 0u);
  return true;
}

}  // namespace delta
