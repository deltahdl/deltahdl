#include "simulator/dyn_struct_member.h"

#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <tuple>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/eval_member_path.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"
#include "simulator/virtual_interface.h"

namespace delta {

namespace {

DataTypeKind MemberElementType(const StructFieldInfo& field,
                               const SimContext& ctx) {
  return field.type_kind == DataTypeKind::kNamed
             ? ctx.FindTypeKind(field.type_name)
             : field.type_kind;
}

bool ElementIs4State(const StructFieldInfo& field, DataTypeKind kind,
                     SimContext& ctx) {
  const bool kPackedMembers =
      field.nested != nullptr && IsPackedLayout(*field.nested);
  if (kPackedMembers || kind == DataTypeKind::kEnum)
    return !NonexistentMemberIsZero(field, ctx);
  return Is4stateType(kind);
}

QueueObject EmptyOf(const StructFieldInfo& field, SimContext& ctx) {
  const DataTypeKind kKind = MemberElementType(field, ctx);
  QueueObject queue;
  queue.elem_width = field.dyn_elem_width;
  queue.is_signed = field.is_signed;
  queue.max_size = field.dyn_max_size;
  queue.dynamic_levels = field.dynamic_levels;
  queue.element_kind = StoredKindOf(kKind, field.nested);
  queue.is_4state = queue.element_kind == ElementKind::kIntegral &&
                    ElementIs4State(field, kKind, ctx);
  return queue;
}

AssocArrayObject EmptyAssocOf(const StructFieldInfo& field, SimContext& ctx) {
  const Expr* dim = field.unpacked_dims->front();
  const DataTypeKind kKind = MemberElementType(field, ctx);
  const bool kElem4state = ElementIs4State(field, kKind, ctx);
  const AssocArraySpec kSpec = AssocIndexSpec(dim, kElem4state, ctx);
  AssocArrayObject aa;
  aa.elem_width = field.dyn_elem_width;
  aa.is_string_key = IsStringIndexDim(dim, ctx);
  aa.index_width = kSpec.index_width;
  aa.is_wildcard = kSpec.is_wildcard;
  aa.is_4state = kElem4state;
  aa.is_signed = field.is_signed;
  aa.is_index_signed = kSpec.is_index_signed;
  aa.index_class = kSpec.index_class;
  aa.index_type_name = kSpec.index_type_name;
  RecordAssocElementType(&aa, kKind, field.nested);
  return aa;
}

template <typename T>
T* HeldEntry(const std::vector<T*>& table, const Logic4Vec& handle) {
  uint64_t index = handle.IsKnown() ? handle.ToUint64() : 0;
  return index < table.size() ? table[index] : nullptr;
}

template <typename T>
Logic4Vec Enter(std::vector<T*>& table, T* entry, uint32_t width,
                Arena& arena) {
  Logic4Vec handle = MakeLogic4VecVal(arena, width, table.size());
  table.push_back(entry);
  return handle;
}

}  // namespace

bool HoldsAssocMember(const StructMember& m, const SimContext& ctx) {
  if (IsAssocArrayMember(m)) return true;
  if (m.unpacked_dims.size() != 1) return false;
  const Expr* dim = m.unpacked_dims[0];
  if (dim == nullptr) return false;
  const std::string kName = dim->kind == ExprKind::kIdentifier
                                ? std::string(dim->text)
                                : IndexTypeKey(dim, ctx);
  return !kName.empty() &&
         (ctx.FindTypeWidth(kName) != 0 || ctx.FindClassType(kName) != nullptr);
}

AssocArrayObject* AssocMemberObject(const Logic4Vec& handle,
                                    const SimContext& ctx) {
  return HeldEntry(ctx.AssocMemberTable(), handle);
}

AssocArrayObject* AssocMemberEmpty(const StructFieldInfo& field,
                                   SimContext& ctx) {
  return ctx.GetArena().Create<AssocArrayObject>(EmptyAssocOf(field, ctx));
}

AssocArrayObject* AssocMemberForWrite(Logic4Vec& holder, uint32_t offset,
                                      const StructFieldInfo& field,
                                      SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const AssocArrayObject* held = AssocMemberObject(
      ExtractBitField(arena, holder, offset, field.width), ctx);
  AssocArrayObject* copy =
      held != nullptr
          ? arena.Create<AssocArrayObject>(*held)
          : arena.Create<AssocArrayObject>(EmptyAssocOf(field, ctx));
  DepositBitField(holder, offset,
                  Enter(ctx.AssocMemberTable(), copy, field.width, arena),
                  field.width);
  return copy;
}

QueueObject* DynMemberQueue(const Logic4Vec& handle, const SimContext& ctx) {
  return HeldEntry(ctx.DynMemberTable(), handle);
}

QueueObject* DynMemberEmpty(const StructFieldInfo& field, SimContext& ctx) {
  static std::map<std::tuple<uint32_t, ElementKind, bool, bool, int32_t>,
                  std::unique_ptr<QueueObject>>
      empties;
  const QueueObject kEmpty = EmptyOf(field, ctx);
  auto& slot = empties[{kEmpty.elem_width, kEmpty.element_kind,
                        kEmpty.is_4state, kEmpty.is_signed, kEmpty.max_size}];
  if (slot == nullptr) slot = std::make_unique<QueueObject>(kEmpty);
  return slot.get();
}

QueueObject* NewDynMember(const StructFieldInfo& field, Logic4Vec& handle,
                          SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  auto* queue = arena.Create<QueueObject>(EmptyOf(field, ctx));
  handle = Enter(ctx.DynMemberTable(), queue, field.width, arena);
  return queue;
}

QueueObject* DynMemberForWrite(Logic4Vec& holder, uint32_t offset,
                               const StructFieldInfo& field, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const QueueObject* held =
      DynMemberQueue(ExtractBitField(arena, holder, offset, field.width), ctx);
  QueueObject* copy = held != nullptr
                          ? arena.Create<QueueObject>(*held)
                          : arena.Create<QueueObject>(EmptyOf(field, ctx));
  DepositBitField(holder, offset,
                  Enter(ctx.DynMemberTable(), copy, field.width, arena),
                  field.width);
  return copy;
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
