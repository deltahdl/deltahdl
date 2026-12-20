#include "simulator/static_property_state.h"

#include <algorithm>
#include <cstddef>
#include <string>
#include <string_view>
#include <unordered_map>

#include "common/types.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {

static bool SameBits(const Logic4Vec& a, const Logic4Vec& b) {
  if (a.width != b.width || a.nwords != b.nwords) return false;
  return std::equal(a.words, a.words + a.nwords, b.words,
                    [](const Logic4Word& x, const Logic4Word& y) {
                      return x.aval == y.aval && x.bval == y.bval;
                    });
}

template <typename Held>
static const Held* FindHeld(
    const std::unordered_map<std::string, Held*>& properties,
    std::string_view member) {
  auto it = properties.find(std::string(member));
  return it == properties.end() ? nullptr : it->second;
}

static bool HoldsFieldsApart(const StructTypeInfo* layout) {
  return layout != nullptr &&
         std::ranges::any_of(layout->fields, [](const StructFieldInfo& field) {
           return field.is_dynamic || field.is_assoc ||
                  field.type_kind == DataTypeKind::kString ||
                  HoldsFieldsApart(field.nested);
         });
}

bool StaticPropertySharesItsContents(const ClassTypeInfo& cls,
                                     std::string_view member, SimContext& ctx) {
  const auto* queue = ClassQueueProperty(nullptr, &cls, member, ctx);
  if (queue != nullptr && (queue->elements_are_queues || queue->holds_events)) {
    return true;
  }
  const auto* assoc = ClassAssocProperty(nullptr, &cls, member, ctx);
  if (assoc != nullptr &&
      (assoc->elements_are_queues || assoc->element_queue_handles)) {
    return true;
  }
  const ClassTypeInfo::PropertyInfo* info = cls.FindProperty(member);
  return info != nullptr &&
         (info->element_queue != nullptr ||
          HoldsFieldsApart(ctx.FindStructType(info->type_name)));
}

bool StaticPropertyKeepsElementsApart(const ClassTypeInfo& cls,
                                      std::string_view member,
                                      SimContext& ctx) {
  const ClassTypeInfo::PropertyInfo* info = cls.FindProperty(member);
  return (info != nullptr && (info->IsArray() || !info->dim_sizes.empty())) ||
         ClassQueueProperty(nullptr, &cls, member, ctx) != nullptr ||
         ClassAssocProperty(nullptr, &cls, member, ctx) != nullptr ||
         StaticPropertySharesItsContents(cls, member, ctx);
}

StaticPropertyState::StaticPropertyState(const ClassTypeInfo& cls,
                                         std::string_view member,
                                         SimContext& ctx)
    : cls_(&cls),
      member_(member),
      is_shared_(StaticPropertySharesItsContents(cls, member, ctx)),
      held_(Read()) {}

StaticPropertyState::Contents StaticPropertyState::Read() const {
  Contents now;
  const std::string kElement = member_ + "[";
  const std::string kSize = ClassArraySizeKey(member_);
  for (const auto& [kName, kValue] : cls_->static_properties) {
    if (kName == member_ || kName == kSize || kName.starts_with(kElement)) {
      now.values[kName].Capture(kValue);
    }
  }
  if (const auto* queue = FindHeld(cls_->static_queue_properties, member_)) {
    for (size_t i = 0; i < queue->elements.size(); ++i) {
      now.values["queue " + std::to_string(i)].Capture(queue->elements[i]);
    }
  }
  if (const auto* assoc = FindHeld(cls_->static_assoc_properties, member_)) {
    now.indexes.reserve(assoc->int_data.size());
    for (const auto& [kIndex, kValue] : assoc->int_data) {
      now.values["index " + std::to_string(now.indexes.size())].Capture(kValue);
      now.indexes.push_back(kIndex);
    }
    for (const auto& [kKey, kValue] : assoc->str_data) {
      now.values["key " + kKey].Capture(kValue);
    }
  }
  return now;
}

bool StaticPropertyState::Moved() const {
  if (is_shared_) return true;
  const Contents kNow = Read();
  return kNow.indexes != held_.indexes ||
         !std::ranges::equal(kNow.values, held_.values,
                             [](const auto& a, const auto& b) {
                               return a.first == b.first &&
                                      SameBits(a.second.Get(), b.second.Get());
                             });
}

}  // namespace delta
