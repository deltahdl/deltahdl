#include "simulator/stream_members.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_class.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/dyn_struct_member.h"
#include "simulator/element_queue_rows.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_element_queue.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_struct_property.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/struct_string_member.h"

namespace delta {

const StructTypeInfo* UnpackedLayout(const StructTypeInfo* info) {
  return info != nullptr && !info->is_packed && !info->is_soft ? info : nullptr;
}

constexpr std::array kKindsOfNoBitStream = {
    DataTypeKind::kReal,     DataTypeKind::kShortreal,
    DataTypeKind::kRealtime, DataTypeKind::kEvent,
    DataTypeKind::kChandle,  DataTypeKind::kVirtualInterface};

static bool IsOfNoBitStream(DataTypeKind kind, std::string_view type_name,
                            const SimContext& ctx) {
  const DataTypeKind kResolved =
      kind == DataTypeKind::kNamed ? ctx.FindTypeKind(type_name) : kind;
  return std::ranges::find(kKindsOfNoBitStream, kResolved) !=
         kKindsOfNoBitStream.end();
}

static void AppendPieces(const StructTypeInfo& layout, uint32_t base,
                         SimContext& ctx, std::vector<StreamedPiece>& out);

static void AppendFieldPieces(const StructFieldInfo& field, uint32_t base,
                              SimContext& ctx,
                              std::vector<StreamedPiece>& out) {
  const StreamedKind kKind{
      .handles = StructMemberClass(field, ctx) != nullptr,
      .layout = UnpackedLayout(field.nested),
      .skipped = IsOfNoBitStream(field.type_kind, field.type_name, ctx)};
  const bool kStoredApart = field.is_dynamic || field.is_assoc;
  const uint32_t kCount = kStoredApart ? 1 : MemberLeafCount(field, 0);
  const uint32_t kWidth = kCount == 0 ? 0 : field.width / kCount;
  for (uint32_t k = kCount; k-- > 0;) {
    const uint32_t kAt = base + field.bit_offset + (k * kWidth);
    if (kKind.layout != nullptr && !kStoredApart) {
      AppendPieces(*kKind.layout, kAt, ctx, out);
    } else {
      out.push_back(
          {.bit_offset = kAt, .width = kWidth, .field = &field, .kind = kKind});
    }
  }
}

static void AppendPieces(const StructTypeInfo& layout, uint32_t base,
                         SimContext& ctx, std::vector<StreamedPiece>& out) {
  for (const StructFieldInfo& field : layout.fields) {
    AppendFieldPieces(field, base, ctx, out);
    if (layout.is_union) return;
  }
}

std::vector<StreamedPiece> StreamedPieces(const StructTypeInfo& layout,
                                          SimContext& ctx) {
  std::vector<StreamedPiece> pieces;
  AppendPieces(layout, 0, ctx, pieces);
  return pieces;
}

static std::vector<Logic4Vec> StoredPieceValues(const StreamedPiece& piece,
                                                const Logic4Vec& bits,
                                                SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  std::vector<Logic4Vec> values;
  if (piece.field->is_assoc) {
    if (const AssocArrayObject* aa = AssocMemberObject(bits, ctx))
      CollectAssocValues(*aa, arena, values);
  } else if (piece.field->is_dynamic) {
    if (const QueueObject* q = DynMemberQueue(bits, ctx))
      CollectElementQueueLeaves(*q, arena, values);
  } else if (piece.field->type_kind == DataTypeKind::kString) {
    values.push_back(StringMemberText(bits, arena));
  } else {
    values.push_back(bits);
  }
  return values;
}

std::vector<Logic4Vec> PieceValues(const StreamedPiece& piece,
                                   const Logic4Vec& bits, SimContext& ctx) {
  std::vector<Logic4Vec> stored = StoredPieceValues(piece, bits, ctx);
  if (piece.field->type_kind != DataTypeKind::kString) return stored;
  std::vector<Logic4Vec> texts;
  for (const Logic4Vec& value : stored) {
    const std::string kText = Logic4VecToString(value);
    if (!kText.empty())
      texts.push_back(StringToLogic4Vec(ctx.GetArena(), kText));
  }
  return texts;
}

static bool IsDataMember(const ClassTypeInfo& level,
                         const ClassTypeInfo::PropertyInfo& prop) {
  if (prop.is_static) return false;
  const ClassMember* decl = OwnPropertyDecl(&level, prop.name);
  return decl != nullptr && !decl->is_param;
}

std::vector<ObjectMember> DataMembersOf(ClassObject& obj) {
  std::vector<const ClassTypeInfo*> chain;
  for (const auto* t = obj.type; t != nullptr; t = t->parent) {
    if (t->decl != nullptr) chain.push_back(t);
  }
  std::reverse(chain.begin(), chain.end());
  std::vector<ObjectMember> members;
  for (const ClassTypeInfo* level : chain) {
    for (const auto& prop : level->properties) {
      if (IsDataMember(*level, prop))
        members.push_back({.obj = obj, .level = *level, .prop = prop});
    }
  }
  return members;
}

StreamedKind KindOfMember(const ObjectMember& member, SimContext& ctx) {
  const ClassTypeInfo::PropertyInfo& prop = member.prop;
  if (!PropertyClassName(&member.obj, &member.level, prop.name, ctx).empty())
    return {.handles = true, .layout = nullptr, .skipped = false};
  const StructTypeInfo* layout =
      prop.type_name.empty() ? nullptr : ctx.FindStructType(prop.type_name);
  const ClassMember* decl = OwnPropertyDecl(&member.level, prop.name);
  return {.handles = false,
          .layout = UnpackedLayout(layout),
          .skipped = prop.is_real || prop.is_virtual_interface ||
                     (decl != nullptr &&
                      IsOfNoBitStream(decl->data_type.kind,
                                      decl->data_type.type_name, ctx))};
}

template <typename Key>
static void CollectKeyedValues(const std::map<Key, Logic4Vec>& values,
                               const std::map<Key, QueueObject*>& queues,
                               const std::map<Key, AssocArrayObject*>& assocs,
                               Arena& arena, std::vector<Logic4Vec>& out) {
  for (const auto& entry : values) {
    auto queue = queues.find(entry.first);
    auto assoc = assocs.find(entry.first);
    if (queue != queues.end()) {
      CollectElementQueueLeaves(*queue->second, arena, out);
    } else if (assoc != assocs.end()) {
      CollectAssocValues(*assoc->second, arena, out);
    } else {
      out.push_back(entry.second);
    }
  }
}

void CollectAssocValues(const AssocArrayObject& aa, Arena& arena,
                        std::vector<Logic4Vec>& out) {
  if (aa.is_string_key) {
    CollectKeyedValues(aa.str_data, aa.str_element_queues,
                       aa.str_element_assocs, arena, out);
  } else {
    CollectKeyedValues(aa.int_data, aa.int_element_queues,
                       aa.int_element_assocs, arena, out);
  }
}

static void CollectMemberArray(const ObjectMember& member, SimContext& ctx,
                               std::vector<Logic4Vec>& out) {
  Arena& arena = ctx.GetArena();
  const ClassArrayRef kRef =
      ClassArrayOfObject(&member.obj, &member.level, &member.prop);
  if (kRef.prop->element_queue == nullptr) {
    CollectClassArrayLeaves(kRef, ctx, arena, out);
    return;
  }
  for (const QueueObject* q :
       ClassElementQueues(kRef, ClassElementQueueInfo(kRef), arena))
    CollectElementQueueLeaves(*q, arena, out);
}

std::vector<Logic4Vec> MemberValues(const ObjectMember& member,
                                    SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  ClassObject& obj = member.obj;
  const ClassTypeInfo::PropertyInfo& prop = member.prop;
  std::vector<Logic4Vec> values;
  auto queue =
      obj.queue_properties.find(obj.SlotName(prop.name, &member.level));
  if (queue != obj.queue_properties.end()) {
    CollectElementQueueLeaves(*queue->second, arena, values);
  } else if (const AssocArrayObject* aa =
                 ClassAssocProperty(&obj, &member.level, prop.name, ctx)) {
    CollectAssocValues(*aa, arena, values);
  } else if (prop.IsArray() || prop.dim_sizes.size() >= 2) {
    CollectMemberArray(member, ctx, values);
  } else {
    values.push_back(obj.GetPropertyForType(prop.name, &member.level, arena));
  }
  return values;
}

}  // namespace delta
