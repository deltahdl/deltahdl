#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_class.h"
#include "simulator/class_object.h"
#include "simulator/constraint_solver.h"
#include "simulator/dyn_struct_member.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_randomize_internal.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {

namespace {

const StructTypeInfo* PropertyLayout(std::string_view name,
                                     const ClassTypeInfo* level,
                                     SimContext& ctx) {
  for (const auto& p : level->properties) {
    if (p.name != name) continue;
    return p.type_name.empty() ? nullptr : ctx.FindStructType(p.type_name);
  }
  return nullptr;
}

}  // namespace

bool AddRandStructMembers(const ClassMember* m, const ClassTypeInfo* level,
                          SimContext& ctx, std::vector<RandInfo>& out) {
  const StructTypeInfo* layout = PropertyLayout(m->name, level, ctx);
  if (layout == nullptr || layout->is_packed || layout->is_union) return false;
  for (const StructFieldInfo& field : layout->fields) {
    if (!(field.is_rand || field.is_randc) || field.width == 0 ||
        field.elem_count != 0 || field.is_dynamic || field.nested != nullptr) {
      continue;
    }
    RandInfo info;
    info.name = std::string(m->name) + "." + std::string(field.name);
    info.level = level;
    info.var.name = info.name;
    info.var.qualifier =
        field.is_randc ? RandQualifier::kRandc : RandQualifier::kRand;
    info.var.width = field.width;
    info.var.is_signed = field.is_signed;
    info.var.BindDomainToDeclaredRange();
    info.is_static = m->is_static;
    info.struct_base = std::string(m->name);
    info.struct_offset = field.bit_offset;
    out.push_back(std::move(info));
  }
  return true;
}

Logic4Vec& RandStructStore(ClassObject* obj, const RandInfo& ri) {
  auto& store = ri.is_static ? ri.level->static_properties : obj->properties;
  return store.at(ri.struct_base);
}

void HoldStructMember(ClassObject* obj, RandInfo& ri, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const Logic4Vec& whole = RandStructStore(obj, ri);
  if (ri.dyn_field == nullptr) {
    ri.var.value = ri.var.ValueFromBits(
        ExtractBitField(arena, whole, ri.struct_offset, ri.var.width)
            .ToUint64());
    return;
  }
  const QueueObject* held = DynMemberQueue(
      ExtractBitField(arena, whole, ri.struct_offset, ri.dyn_field->width),
      ctx);
  ri.var.value = ri.var.ValueFromBits(
      held->elements.at(static_cast<size_t>(ri.array_index)).ToUint64());
}

void AddRandStructDynamicElements(const ClassMember* m,
                                  const ClassTypeInfo* level,
                                  std::vector<RandInfo>& out,
                                  RandomizeCtx& rc) {
  if (m->is_static) return;
  const StructTypeInfo* layout = PropertyLayout(m->name, level, rc.ctx);
  auto whole = rc.obj->properties.find(std::string(m->name));
  if (layout == nullptr || layout->is_packed || layout->is_union ||
      whole == rc.obj->properties.end()) {
    return;
  }
  for (const StructFieldInfo& field : layout->fields) {
    if (!field.is_dynamic || !(field.is_rand || field.is_randc)) continue;
    const QueueObject* held = DynMemberQueue(
        ExtractBitField(rc.arena, whole->second, field.bit_offset, field.width),
        rc.ctx);
    size_t count = held != nullptr ? held->elements.size() : 0;
    std::string base = std::string(m->name) + "." + std::string(field.name);
    for (size_t i = 0; i < count; ++i) {
      RandInfo info;
      info.name = ClassArrayElementKey(base, static_cast<int64_t>(i));
      info.level = level;
      info.var.name = info.name;
      info.var.qualifier =
          field.is_randc ? RandQualifier::kRandc : RandQualifier::kRand;
      info.var.width = field.dyn_elem_width;
      info.var.is_signed = field.is_signed;
      info.var.BindDomainToDeclaredRange();
      info.array_base = base;
      info.array_index = static_cast<int64_t>(i);
      info.struct_base = std::string(m->name);
      info.struct_offset = field.bit_offset;
      info.dyn_field = &field;
      out.push_back(std::move(info));
    }
  }
}

}  // namespace delta
