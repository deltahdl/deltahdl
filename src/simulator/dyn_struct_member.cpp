#include "simulator/dyn_struct_member.h"

#include <cstdint>
#include <map>
#include <memory>
#include <tuple>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"
#include "simulator/virtual_interface.h"

namespace delta {

namespace {

std::vector<std::unique_ptr<QueueObject>>& Table() {
  static std::vector<std::unique_ptr<QueueObject>> table(1);
  return table;
}

std::unique_ptr<QueueObject> EmptyOf(const StructFieldInfo& field) {
  auto queue = std::make_unique<QueueObject>();
  queue->elem_width = field.dyn_elem_width;
  queue->is_4state = Is4stateType(field.type_kind);
  queue->is_signed = field.is_signed;
  queue->max_size = field.dyn_max_size;
  return queue;
}

std::vector<std::unique_ptr<AssocArrayObject>>& AssocTable() {
  static std::vector<std::unique_ptr<AssocArrayObject>> table(1);
  return table;
}

std::unique_ptr<AssocArrayObject> EmptyAssocOf(const StructFieldInfo& field,
                                               SimContext& ctx) {
  const Expr* dim = field.unpacked_dims->front();
  const bool kElem4state = Is4stateType(field.type_kind);
  const AssocArraySpec kSpec = AssocIndexSpec(dim, kElem4state, ctx);
  auto aa = std::make_unique<AssocArrayObject>();
  aa->elem_width = field.dyn_elem_width;
  aa->is_string_key = IsStringIndexDim(dim, ctx);
  aa->index_width = kSpec.index_width;
  aa->is_wildcard = kSpec.is_wildcard;
  aa->is_4state = kElem4state;
  aa->is_signed = field.is_signed;
  aa->is_index_signed = kSpec.is_index_signed;
  aa->index_class = kSpec.index_class;
  aa->index_type_name = kSpec.index_type_name;
  return aa;
}

}  // namespace

bool HoldsAssocMember(const StructMember& m, const SimContext& ctx) {
  if (IsAssocArrayMember(m)) return true;
  if (m.unpacked_dims.size() != 1) return false;
  const Expr* dim = m.unpacked_dims[0];
  return dim != nullptr && dim->kind == ExprKind::kIdentifier &&
         ctx.FindTypeWidth(dim->text) != 0;
}

AssocArrayObject* AssocMemberObject(const Logic4Vec& handle) {
  const auto& table = AssocTable();
  uint64_t index = handle.IsKnown() ? handle.ToUint64() : 0;
  return index < table.size() ? table[index].get() : nullptr;
}

AssocArrayObject* AssocMemberEmpty(const StructFieldInfo& field,
                                   SimContext& ctx) {
  return ctx.GetArena().Create<AssocArrayObject>(*EmptyAssocOf(field, ctx));
}

AssocArrayObject* AssocMemberForWrite(Logic4Vec& holder, uint32_t offset,
                                      const StructFieldInfo& field,
                                      SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const AssocArrayObject* held =
      AssocMemberObject(ExtractBitField(arena, holder, offset, field.width));
  auto copy = held != nullptr ? std::make_unique<AssocArrayObject>(*held)
                              : EmptyAssocOf(field, ctx);
  auto& table = AssocTable();
  uint64_t handle = table.size();
  table.push_back(std::move(copy));
  DepositBitField(holder, offset, MakeLogic4VecVal(arena, field.width, handle),
                  field.width);
  return table.back().get();
}

QueueObject* DynMemberQueue(const Logic4Vec& handle) {
  const auto& table = Table();
  uint64_t index = handle.IsKnown() ? handle.ToUint64() : 0;
  return index < table.size() ? table[index].get() : nullptr;
}

std::vector<const QueueObject*> DynMemberQueues() {
  const auto& table = Table();
  std::vector<const QueueObject*> queues;
  queues.reserve(table.size());
  for (const auto& queue : table) {
    if (queue != nullptr) queues.push_back(queue.get());
  }
  return queues;
}

QueueObject* DynMemberEmpty(const StructFieldInfo& field) {
  static std::map<std::tuple<uint32_t, bool, bool, int32_t>,
                  std::unique_ptr<QueueObject>>
      empties;
  auto& slot = empties[{field.dyn_elem_width, Is4stateType(field.type_kind),
                        field.is_signed, field.dyn_max_size}];
  if (slot == nullptr) slot = EmptyOf(field);
  return slot.get();
}

QueueObject* NewDynMember(const StructFieldInfo& field, Logic4Vec& handle,
                          Arena& arena) {
  auto& table = Table();
  handle = MakeLogic4VecVal(arena, field.width, table.size());
  table.push_back(EmptyOf(field));
  return table.back().get();
}

QueueObject* DynMemberForWrite(Logic4Vec& holder, uint32_t offset,
                               const StructFieldInfo& field, Arena& arena) {
  const QueueObject* held =
      DynMemberQueue(ExtractBitField(arena, holder, offset, field.width));
  auto copy =
      held != nullptr ? std::make_unique<QueueObject>(*held) : EmptyOf(field);
  auto& table = Table();
  uint64_t handle = table.size();
  table.push_back(std::move(copy));
  DepositBitField(holder, offset, MakeLogic4VecVal(arena, field.width, handle),
                  field.width);
  return table.back().get();
}

uint64_t NewMemberEvent(SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  auto* event = arena.Create<Variable>();
  event->value = MakeLogic4VecVal(arena, 1, 0);
  event->is_event = true;
  return ctx.RegisterEventIdentity(event);
}

void FillEventMember(Logic4Vec& holder, uint32_t offset,
                     const StructFieldInfo& field, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  for (uint32_t at = 0; at + kEventMemberHandleWidth <= field.width;
       at += kEventMemberHandleWidth) {
    DepositBitField(
        holder, offset + at,
        MakeLogic4VecVal(arena, kEventMemberHandleWidth, NewMemberEvent(ctx)),
        kEventMemberHandleWidth);
  }
}

void InitHandleMember(Logic4Vec& holder, uint32_t offset,
                      const StructFieldInfo& field, SimContext& ctx) {
  if (field.type_kind == DataTypeKind::kEvent) {
    FillEventMember(holder, offset, field, ctx);
  } else if (field.type_kind == DataTypeKind::kVirtualInterface) {
    DepositBitField(
        holder, offset,
        MakeLogic4VecVal(ctx.GetArena(), field.width, kNullVirtualInterface),
        field.width);
  }
}

}  // namespace delta
