#include "simulator/class_object.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_class.h"
#include "simulator/assoc_element.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

int ClassTypeInfo::FindVTableIndex(std::string_view mname) const {
  for (size_t i = 0; i < vtable.size(); ++i) {
    if (vtable[i].method_name == mname) return static_cast<int>(i);
  }
  return -1;
}

bool ClassTypeInfo::IsA(const ClassTypeInfo* other) const {
  for (const auto* cur = this; cur != nullptr; cur = cur->parent) {
    if (cur == other) return true;
    for (const auto* iface : cur->extended_interfaces) {
      if (iface->IsA(other)) return true;
    }
  }
  return false;
}

const ClassTypeInfo::PropertyInfo* ClassTypeInfo::FindProperty(
    std::string_view name) const {
  for (const auto* t = this; t != nullptr; t = t->parent) {
    for (const auto& prop : t->properties) {
      if (prop.name == name) return &prop;
    }
  }
  return nullptr;
}

const ClassTypeInfo* ClassTypeInfo::StaticPropertyDeclarer(
    std::string_view name) const {
  std::string key(name);
  for (const auto* t = this; t != nullptr; t = t->parent) {
    if (t->static_properties.find(key) != t->static_properties.end()) return t;
  }
  return nullptr;
}

const ClassTypeInfo* ClassTypeInfo::StaticPropertyOwner(
    std::string_view name) const {
  for (const auto* t = this; t != nullptr; t = t->enclosing) {
    const ClassTypeInfo* declarer = t->StaticPropertyDeclarer(name);
    if (declarer != nullptr) return declarer;
  }
  return nullptr;
}

bool ClassTypeInfo::DeclaresMember(const std::string& name) const {
  return static_properties.contains(name) || methods.contains(name) ||
         DeclaresProperty(name);
}

bool ClassTypeInfo::DeclaresProperty(std::string_view name) const {
  return std::ranges::any_of(properties, [name](const PropertyInfo& prop) {
    return prop.name == name;
  });
}

const ClassTypeInfo* ClassTypeInfo::EnumConstantDeclarer(
    std::string_view name) const {
  const std::string kKey(name);
  const ClassTypeInfo* declarer = this;
  while (declarer != nullptr && !declarer->enum_members.contains(kKey))
    declarer = declarer->parent;
  if (declarer == nullptr) return nullptr;
  for (const auto* t = this; t != declarer; t = t->parent) {
    if (t->DeclaresMember(kKey)) return nullptr;
  }
  return declarer;
}

const Logic4Vec* ClassObject::FindPropertyValue(std::string_view name) const {
  std::string key(name);
  if (auto cell = ref_cells.find(key); cell != ref_cells.end())
    return &cell->second.var->value;
  auto it = properties.find(key);
  return it != properties.end() ? &it->second : nullptr;
}

Variable* ClassObject::AcquireRefCell(std::string_view name, Arena& arena) {
  std::string key(name);
  auto it = ref_cells.find(key);
  if (it == ref_cells.end()) {
    auto* var = arena.Create<Variable>();
    var->value = GetProperty(name, arena);
    it = ref_cells.emplace(key, RefCell{var, 0}).first;
  }
  ++it->second.holders;
  return it->second.var;
}

void ClassObject::ReleaseRefCell(std::string_view name) {
  auto it = ref_cells.find(std::string(name));
  if (it == ref_cells.end() || --it->second.holders > 0) return;
  Logic4Vec held = it->second.var->value;
  ref_cells.erase(it);
  SetPropertyForType(name, type, held);
}

Logic4Vec ClassObject::GetProperty(std::string_view name, Arena& arena) const {
  std::string key(name);
  if (const Logic4Vec* held = FindPropertyValue(key)) return *held;
  const ClassTypeInfo* declarer = type->StaticPropertyDeclarer(name);
  if (declarer != nullptr) return declarer->static_properties.find(key)->second;
  Logic4Vec constant = MakeLogic4VecVal(arena, 32, 0);
  TryClassScopeEnumLiteral(name, type, arena, constant);
  return constant;
}

const ClassTypeInfo* ClassObject::LevelOf(const ClassTypeInfo* cls) const {
  if (cls == nullptr) return nullptr;
  for (const auto* t = type; t != nullptr; t = t->parent) {
    if (t == cls || (t->decl != nullptr && t->decl == cls->decl)) return t;
  }
  return nullptr;
}

const ClassTypeInfo* ClassObject::LevelRunning(const ClassTypeInfo* cls) const {
  const ClassTypeInfo* level = LevelOf(cls);
  return level != nullptr ? level : type;
}

const ClassTypeInfo* ClassObject::LevelSearchedFrom(
    const ClassTypeInfo* cls, std::string_view name) const {
  const ClassTypeInfo* level = LevelOf(cls);
  return level != nullptr && level->FindProperty(name) != nullptr ? level
                                                                  : type;
}

std::string ClassObject::SlotName(std::string_view name,
                                  const ClassTypeInfo* from) const {
  const ClassTypeInfo* declarer = LevelOf(from);
  while (declarer != nullptr && !declarer->DeclaresProperty(name))
    declarer = declarer->parent;
  if (declarer == nullptr) return std::string(name);
  for (const auto* t = type; t != nullptr && t != declarer; t = t->parent) {
    if (t->DeclaresProperty(name))
      return "hidden " + std::string(declarer->name) + "::" + std::string(name);
  }
  return std::string(name);
}

static const ClassTypeInfo* LevelDeclaredBy(const ClassObject& obj,
                                            const ClassTypeInfo* declared) {
  const ClassTypeInfo* level = obj.LevelOf(declared);
  return level != nullptr ? level : declared;
}

static Logic4Vec StoredPropertyValue(const Logic4Vec& val) {
  Logic4Vec stored = val;
  stored.fills_width = false;
  return stored;
}

void ClassObject::SetProperty(std::string_view name, const Logic4Vec& raw) {
  Logic4Vec val = StoredPropertyValue(raw);
  std::string key(name);
  const ClassTypeInfo* declarer =
      type != nullptr ? type->StaticPropertyDeclarer(name) : nullptr;
  if (declarer != nullptr) {
    declarer->static_properties[key] = val;
    declarer->NotifyStaticWatchers();
    return;
  }
  properties[key] = val;
  if (auto cell = ref_cells.find(key); cell != ref_cells.end())
    cell->second.var->value = val;
}

ModuleItem* ClassObject::ResolveVirtualMethod(
    std::string_view name, const ClassTypeInfo** owner_out) const {
  int idx = type->FindVTableIndex(name);
  if (idx >= 0) {
    const auto& entry = type->vtable[static_cast<size_t>(idx)];
    if (owner_out) *owner_out = entry.owner;
    return entry.method;
  }
  return nullptr;
}

ModuleItem* ClassObject::ResolveMethodForType(
    std::string_view name, const ClassTypeInfo* from_type,
    const ClassTypeInfo** defining_type_out) const {
  for (const auto* t = from_type; t != nullptr; t = t->parent) {
    auto it = t->methods.find(std::string(name));
    if (it != t->methods.end()) {
      if (defining_type_out) *defining_type_out = t;
      return it->second;
    }
  }
  return nullptr;
}

Logic4Vec ClassObject::GetPropertyForType(std::string_view name,
                                          const ClassTypeInfo* declared_type,
                                          Arena& arena) const {
  const ClassTypeInfo* level = LevelDeclaredBy(*this, declared_type);
  const ClassTypeInfo* constant = level->EnumConstantDeclarer(name);
  if (constant != nullptr) {
    const auto kMember = constant->enum_members.find(std::string(name));
    return ClassEnumLiteral(*constant, kMember->first, kMember->second, arena);
  }
  const std::string kKey(name);
  for (const auto* t = level; t != nullptr; t = t->parent) {
    auto it = properties.find(std::string(t->name) + "::" + kKey);
    if (it == properties.end()) {
      auto shared = t->static_properties.find(kKey);
      if (shared != t->static_properties.end()) return shared->second;
      continue;
    }
    auto cell = ref_cells.find(kKey);
    if (cell != ref_cells.end() && BareNameIsDeclaredBy(name, t))
      return cell->second.var->value;
    return it->second;
  }
  return GetProperty(name, arena);
}

bool ClassObject::BareNameIsDeclaredBy(std::string_view name,
                                       const ClassTypeInfo* owner) const {
  for (const auto* t = type; t != nullptr && t != owner; t = t->parent) {
    std::string scoped = std::string(t->name) + "::" + std::string(name);
    if (properties.find(scoped) != properties.end()) return false;
  }
  return true;
}

void ClassObject::SetPropertyForType(std::string_view name,
                                     const ClassTypeInfo* declared_type,
                                     const Logic4Vec& raw) {
  Logic4Vec val = StoredPropertyValue(raw);
  const std::string kKey(name);
  for (const auto* t = LevelDeclaredBy(*this, declared_type); t != nullptr;
       t = t->parent) {
    auto it = properties.find(std::string(t->name) + "::" + kKey);
    if (it != properties.end()) {
      it->second = val;
      if (BareNameIsDeclaredBy(name, t)) SetProperty(name, val);
      return;
    }
    auto shared = t->static_properties.find(kKey);
    if (shared != t->static_properties.end()) {
      shared->second = val;
      t->NotifyStaticWatchers();
      return;
    }
  }
  SetProperty(name, val);
}

static QueueObject* CopyQueue(const QueueObject* src, Arena& arena);

template <typename Key>
static void CopyElementQueues(const std::map<Key, QueueObject*>& src,
                              std::map<Key, QueueObject*>& dst, Arena& arena) {
  for (const auto& entry : src)
    dst[entry.first] = CopyQueue(entry.second, arena);
}

static AssocArrayObject* CopyAssocArray(const AssocArrayObject* src,
                                        Arena& arena);

template <typename Key>
static void CopyElementAssocs(const std::map<Key, AssocArrayObject*>& src,
                              std::map<Key, AssocArrayObject*>& dst,
                              Arena& arena) {
  for (const auto& entry : src)
    dst[entry.first] = CopyAssocArray(entry.second, arena);
}

static void CopyAssocElementShape(const AssocArrayObject* src,
                                  AssocArrayObject* dst, Arena& arena) {
  dst->elements_are_queues = src->elements_are_queues;
  dst->element_queue_handles = src->element_queue_handles;
  dst->nested_queue_levels = src->nested_queue_levels;
  dst->element_array_size = src->element_array_size;
  dst->element_array_lo = src->element_array_lo;
  dst->element_array_descending = src->element_array_descending;
  dst->element_inner_dims = src->element_inner_dims;
  dst->element_subject = src->element_subject;
  dst->element_assoc = src->element_assoc;
  if (src->default_element_queue != nullptr)
    dst->default_element_queue = CopyQueue(src->default_element_queue, arena);
  if (src->default_element_assoc != nullptr)
    dst->default_element_assoc =
        CopyAssocArray(src->default_element_assoc, arena);
  CopyElementQueues(src->int_element_queues, dst->int_element_queues, arena);
  CopyElementQueues(src->str_element_queues, dst->str_element_queues, arena);
  CopyElementAssocs(src->int_element_assocs, dst->int_element_assocs, arena);
  CopyElementAssocs(src->str_element_assocs, dst->str_element_assocs, arena);
}

static AssocArrayObject* CopyAssocArray(const AssocArrayObject* src,
                                        Arena& arena) {
  auto* dst = arena.Create<AssocArrayObject>();
  ShareAssocElementType(dst, *src);
  dst->index_width = src->index_width;
  dst->is_string_key = src->is_string_key;
  dst->is_wildcard = src->is_wildcard;
  dst->is_index_signed = src->is_index_signed;
  dst->index_class = src->index_class;
  dst->index_type_name = src->index_type_name;
  dst->elem_class = src->elem_class;
  dst->element_shape = src->element_shape;
  dst->has_default = src->has_default;
  if (src->has_default)
    dst->default_value = OwnRhsWords(src->default_value, arena);
  dst->has_elem_init = src->has_elem_init;
  if (src->has_elem_init) dst->elem_init = OwnRhsWords(src->elem_init, arena);
  for (const auto& [kKey, kVal] : src->int_data)
    dst->int_data[kKey] = OwnRhsWords(kVal, arena);
  for (const auto& [kKey, kVal] : src->str_data)
    dst->str_data[kKey] = OwnRhsWords(kVal, arena);
  CopyAssocElementShape(src, dst, arena);
  return dst;
}

static QueueObject* CopyQueue(const QueueObject* src, Arena& arena) {
  auto* dst = arena.Create<QueueObject>();
  dst->elem_width = src->elem_width;
  dst->is_4state = src->is_4state;
  dst->is_signed = src->is_signed;
  dst->max_size = src->max_size;
  dst->holds_class_handles = src->holds_class_handles;
  dst->element_kind = src->element_kind;
  dst->elements.reserve(src->elements.size());
  for (const auto& elem : src->elements)
    dst->elements.push_back(OwnRhsWords(elem, arena));
  dst->AssignFreshIds();
  dst->elements_are_queues = src->elements_are_queues;
  dst->nested_queue_levels = src->nested_queue_levels;
  dst->element_array_size = src->element_array_size;
  dst->element_array_lo = src->element_array_lo;
  dst->element_array_descending = src->element_array_descending;
  dst->element_inner_dims = src->element_inner_dims;
  dst->index_lo = src->index_lo;
  dst->index_descending = src->index_descending;
  for (size_t i = 0; dst->elements_are_queues && i < dst->elements.size();
       ++i) {
    auto it = src->element_queues.find(src->ElementQueueKeyAt(i));
    if (it != src->element_queues.end())
      dst->element_queues[dst->ElementQueueKeyAt(i)] =
          CopyQueue(it->second, arena);
  }
  return dst;
}

ElementKind PropertyElementKind(const ClassTypeInfo::PropertyInfo& prop) {
  if (prop.is_string) return ElementKind::kString;
  return prop.is_real ? ElementKind::kReal : ElementKind::kOther;
}

const ClassTypeInfo::PropertyInfo* ClassObject::BoundProperty(
    const ClassTypeInfo::PropertyInfo* prop) const {
  auto bound = bound_properties.find(prop);
  return bound != bound_properties.end() ? &bound->second : prop;
}

const DataType* ClassObject::BoundPropertyType(
    const ClassTypeInfo::PropertyInfo* prop) const {
  auto bound = bound_property_types.find(prop);
  return bound != bound_property_types.end() ? bound->second : nullptr;
}

ClassObject* ClassObject::ShallowCopy(Arena& arena) const {
  auto* copy = arena.Create<ClassObject>();
  copy->type = type;
  copy->instance = instance;
  for (const auto& [kName, kVal] : properties)
    copy->properties[kName] = OwnRhsWords(kVal, arena);
  for (const auto& [kName, kAa] : assoc_properties)
    copy->assoc_properties[kName] = CopyAssocArray(kAa, arena);
  for (const auto& [kName, kQ] : queue_properties)
    copy->queue_properties[kName] = CopyQueue(kQ, arena);
  copy->semaphore_properties = semaphore_properties;
  copy->event_properties = event_properties;
  copy->mailbox_properties = mailbox_properties;
  copy->property_tags = property_tags;
  copy->type_param_actuals = type_param_actuals;
  copy->bound_properties = bound_properties;
  copy->bound_property_types = bound_property_types;
  copy->rng_seed = rng_seed;
  copy->rng = rng;
  copy->rng_initialized = rng_initialized;
  copy->constraint_active = constraint_active;
  copy->rand_active = rand_active;
  for (const auto& [kMember, kHistory] : randc_history) {
    copy->randc_history[kMember] =
        std::make_shared<std::unordered_set<int64_t>>(*kHistory);
  }
  for (const auto& [kMember, kDomain] : randc_domain) {
    copy->randc_domain[kMember] =
        std::make_shared<std::vector<int64_t>>(*kDomain);
  }
  return copy;
}

ClassTypespecInfo VpiClassTypespecOf(const ClassTypeInfo* type) {
  ClassTypespecInfo ts;
  if (type == nullptr || type->decl == nullptr) return ts;
  ts.name = type->name;
  ts.kind = ClassTypespecKind::kSpecialization;
  ts.class_defn = type;
  const auto kAdd = [&ts, type](std::string_view pname, bool local) {
    ts.params.push_back({pname, local});
    ClassTypespecParamAssign pa;
    pa.name = pname;
    auto held = type->static_properties.find(std::string(pname));
    if (held != type->static_properties.end()) {
      pa.has_bound_value = true;
      pa.bound_value = held->second;
    }
    ts.param_assigns.push_back(pa);
  };
  for (const auto& [kPname, kPexpr] : type->decl->params) {
    kAdd(kPname, type->decl->localparam_port_names.count(kPname) != 0);
  }
  for (const ClassMember* member : type->decl->members) {
    if (member->kind == ClassMemberKind::kProperty && member->is_param) {
      kAdd(member->name, true);
    }
  }
  return ts;
}

std::string_view MemberClassTypeName(const ClassTypeInfo* type,
                                     std::string_view field) {
  for (const auto* t = type; t != nullptr; t = t->parent) {
    if (t->decl == nullptr) continue;
    for (const auto* m : t->decl->members) {
      if (m->kind == ClassMemberKind::kProperty && m->name == field)
        return m->data_type.type_name;
    }
  }
  return {};
}

}  // namespace delta
