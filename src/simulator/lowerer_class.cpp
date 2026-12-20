#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/queue_dim.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_enum_members.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/class_typedef_layout.h"
#include "simulator/declared_class_key.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_element_queue.h"
#include "simulator/eval_class_params.h"
#include "simulator/eval_class_scope_types.h"
#include "simulator/eval_class_sync.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/unit_scope_items.h"

namespace delta {

static ModuleItem* VTableMethodOf(const ClassTypeInfo* info,
                                  const ClassMember* member) {
  if (member->is_pure_virtual) return nullptr;
  auto it = info->methods.find(std::string(member->method->name));
  return it == info->methods.end() ? member->method : it->second;
}

static void AddOrUpdateVTableEntry(ClassTypeInfo* info,
                                   const ClassMember* member) {
  int idx = info->FindVTableIndex(member->method->name);
  auto* method_ptr = VTableMethodOf(info, member);
  if (idx >= 0) {
    info->vtable[static_cast<size_t>(idx)].method = method_ptr;
    info->vtable[static_cast<size_t>(idx)].owner = info;
  } else {
    info->vtable.push_back({member->method->name, method_ptr, info});
  }
}

static bool VTableHasMethodName(const ClassTypeInfo* info,
                                std::string_view method_name) {
  for (const auto& existing : info->vtable) {
    if (existing.method_name == method_name) return true;
  }
  return false;
}

static void MergeInterfaceVTableEntries(ClassTypeInfo* info,
                                        const ClassTypeInfo* iface) {
  for (const auto& entry : iface->vtable) {
    if (!VTableHasMethodName(info, entry.method_name))
      info->vtable.push_back(entry);
  }
}

static void MergeInterfaceVTables(ClassTypeInfo* info) {
  for (const auto* iface : info->extended_interfaces) {
    if (!iface) continue;
    MergeInterfaceVTableEntries(info, iface);
  }
}

static bool MemberContributesToVTable(ClassTypeInfo* info,
                                      const ClassMember* member) {
  bool overrides_inherited_virtual =
      !member->method->is_method_initial &&
      info->FindVTableIndex(member->method->name) >= 0;
  return member->is_virtual || member->is_pure_virtual ||
         member->method->is_method_extends || overrides_inherited_virtual;
}

static void BuildVTable(ClassTypeInfo* info, const ClassDecl* cls) {
  if (info->parent) info->vtable = info->parent->vtable;
  MergeInterfaceVTables(info);
  for (auto* member : cls->members) {
    if (member->kind != ClassMemberKind::kMethod || !member->method) continue;
    if (!MemberContributesToVTable(info, member)) continue;
    AddOrUpdateVTableEntry(info, member);
  }
}

static void ClearStaticArrayElements(ClassTypeInfo* info,
                                     std::string_view name) {
  std::string element_prefix = std::string(name) + "[";
  std::string size_key = ClassArraySizeKey(name);
  std::erase_if(info->static_properties, [&](const auto& entry) {
    return entry.first == size_key || entry.first.starts_with(element_prefix);
  });
}

static void CreateStaticProperties(ClassTypeInfo* info, Arena& arena) {
  for (const auto& p : info->properties) {
    if (!p.is_static) continue;
    info->static_properties[std::string(p.name)] =
        p.is_4state ? MakeAllX(arena, p.width)
                    : MakeLogic4VecVal(arena, p.width, 0);
    if (p.IsArray() || !p.dim_sizes.empty())
      ClearStaticArrayElements(info, p.name);
  }
}

static bool TryInitStaticArrayPattern(ClassTypeInfo* info,
                                      const ClassTypeInfo::PropertyInfo& p,
                                      SimContext& ctx, Arena& arena) {
  if (!IsClassArrayAggregateInit(p.init_expr) ||
      (!p.IsArray() && p.dim_sizes.size() < 2)) {
    return false;
  }
  ClassArrayRef ref;
  ref.prop = &p;
  ref.static_owner = info;
  const bool kMulti = p.dim_sizes.size() >= 2;
  ref.size = kMulti ? p.dim_sizes[0] : p.array_size;
  ref.lo = kMulti ? p.dim_los[0] : (p.is_dynamic ? 0 : p.array_lo);
  return InitClassArrayAggregate(ref, p.init_expr, ctx, arena);
}

static void InitStaticProperty(ClassTypeInfo* info,
                               const ClassTypeInfo::PropertyInfo& p,
                               SimContext& ctx, Arena& arena) {
  if (TryInitStaticSyncProperty(info, p.name, p.init_expr, ctx)) return;
  if (InitClassElementQueues(ClassElementQueueRoot(nullptr, info, p),
                             p.init_expr, ctx, arena) ||
      p.init_expr == nullptr)
    return;
  if (InitStaticClassQueueProperty(info, p.name, p.init_expr, ctx) ||
      InitStaticClassAssocProperty(info, p.name, p.init_expr, ctx))
    return;
  if (TryInitStaticArrayPattern(info, p, ctx, arena)) return;
  if (p.init_expr->kind == ExprKind::kCall && p.init_expr->text == "new") {
    std::string_view cls = PropertyClassName(nullptr, info, p.name, ctx);
    if (!cls.empty()) {
      info->static_properties[std::string(p.name)] =
          EvalClassNew(cls, p.init_expr, ctx, arena, p.init_expr->range.start);
      return;
    }
  }
  info->static_properties[std::string(p.name)] = CoerceToPropertyType(
      info, p.name,
      UnstreamedIntoStructure(p.init_expr, ctx.FindStructType(p.type_name),
                              EvalExpr(p.init_expr, ctx, arena), ctx),
      arena);
}

static void InitStaticProperties(ClassTypeInfo* info, SimContext& ctx,
                                 Arena& arena) {
  ctx.PushMethodClass(info);
  for (const auto& p : info->properties) {
    if (p.is_static) InitStaticProperty(info, p, ctx, arena);
  }
  ctx.PopMethodClass();
  for (const auto* member : info->decl->members) {
    if (member->kind != ClassMemberKind::kClassDecl || !member->nested_class)
      continue;
    std::string key = std::string(info->name) +
                      "::" + std::string(member->nested_class->name);
    if (ClassTypeInfo* nested = ctx.FindClassType(key))
      InitStaticProperties(nested, ctx, arena);
  }
}

static void BindStaticInitValueParams(const ClassTypeInfo* info,
                                      SimContext& ctx) {
  const ClassDecl* decl = info->decl;
  for (size_t i = 0; i < decl->params.size(); ++i) {
    std::string_view pname = decl->params[i].first;
    if (decl->type_param_names.count(pname) != 0 ||
        decl->param_port_unpacked_dims.count(pname) != 0)
      continue;
    auto entry = info->static_properties.find(std::string(pname));
    if (entry == info->static_properties.end()) continue;
    auto* v = ctx.CreateLocalVariable(pname, entry->second.width);
    v->value = entry->second;
    ShapeClassParamLocal(decl, i, v, ctx, ctx.GetArena());
  }
}

void InitSpecializationStaticProperties(ClassTypeInfo* spec, SimContext& ctx,
                                        Arena& arena) {
  if (spec == nullptr || spec->decl == nullptr) return;
  CreateStaticProperties(spec, arena);
  if (!spec->package.empty()) ctx.PushScope(spec->package);
  ctx.PushScope();
  BindStaticInitTypeActuals(spec, ctx);
  BindStaticInitValueParams(spec, ctx);
  InitStaticProperties(spec, ctx, arena);
  ctx.PopScope();
  if (!spec->package.empty()) ctx.PopScope();
}

static bool IsRealKind(DataTypeKind kind) {
  return kind == DataTypeKind::kReal || kind == DataTypeKind::kShortreal ||
         kind == DataTypeKind::kRealtime;
}

static void CarryPrototypeDefaults(const ModuleItem* proto, ModuleItem* body) {
  if (proto->func_args.size() != body->func_args.size()) return;
  for (size_t i = 0; i < body->func_args.size(); ++i) {
    if (body->func_args[i].default_value == nullptr)
      body->func_args[i].default_value = proto->func_args[i].default_value;
  }
}

static void AttachMethodBody(ClassTypeInfo* cls, ModuleItem* body) {
  std::string name(body->name);
  auto existing = cls->methods.find(name);
  if (existing != cls->methods.end()) {
    if (existing->second->is_static_method) body->is_static_method = true;
    CarryPrototypeDefaults(existing->second, body);
  }
  cls->methods[name] = body;
}

static void AttachScopeMethodBodies(
    ClassTypeInfo* info, const ClassDecl* cls,
    const std::vector<ModuleItem*>& scope_items) {
  for (auto* item : scope_items) {
    if (item->kind != ModuleItemKind::kFunctionDecl &&
        item->kind != ModuleItemKind::kTaskDecl)
      continue;
    if (item->method_class != cls->name) continue;
    AttachMethodBody(info, item);
  }
}

struct ClassDeclScope {
  const std::vector<ModuleItem*>& items;
  const ScopeMap& constants;
};

static ScopeMap ClassParamScope(const ClassDecl* cls,
                                const ScopeMap& constants) {
  ScopeMap scope = constants;
  for (const auto& [kPname, kPexpr] : cls->params) {
    if (kPexpr == nullptr || cls->type_param_names.count(kPname) != 0) continue;
    if (auto v = ConstEvalInt(kPexpr, scope)) scope[kPname] = *v;
  }
  for (const auto* member : cls->members) {
    if (member->kind != ClassMemberKind::kProperty || !member->is_param ||
        member->init_expr == nullptr) {
      continue;
    }
    if (auto v = ConstEvalInt(member->init_expr, scope))
      scope[member->name] = *v;
  }
  return scope;
}

static const StructTypeInfo* StructPropertyLayout(const DataType& type,
                                                  std::string_view key,
                                                  SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty() ||
      type.packed_dim_left != nullptr)
    return nullptr;
  return ctx.FindStructType(key);
}

static std::string_view PropertyTypeKey(const DataType& type,
                                        const ClassTypeInfo& info,
                                        const ClassDecl& cls,
                                        const ScopeMap& params,
                                        SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty())
    return type.type_name;
  const ClassDecl* decl = nullptr;
  const ClassTypeInfo* owner =
      ClassTypedefDeclarer(type.type_name, info, cls, decl);
  const DataType* aggregate =
      owner != nullptr ? ClassAggregateTypedef(*decl, type.type_name) : nullptr;
  if (aggregate == nullptr) return type.type_name;
  if (ClassHasValueParams(*decl)) {
    if (owner != &info)
      return ClassTypedefLayoutKey(*owner, type.type_name, ctx);
    return RegisterSpecializationTypedefLayout(
        std::string(info.name) + "#()", info, type.type_name, params, ctx);
  }
  Arena& arena = ctx.GetArena();
  const auto* key = arena.Create<std::string>(
      std::string(owner->name) + "::" + std::string(type.type_name));
  if (ctx.FindStructType(*key) == nullptr)
    RegisterTypeLayout(*key, aggregate, ctx, arena);
  return *key;
}

static const StructTypeInfo* InPlacePackedLayout(const DataType& type,
                                                 std::string_view key,
                                                 SimContext& ctx) {
  const bool kInPlacePacked = (type.kind == DataTypeKind::kStruct ||
                               type.kind == DataTypeKind::kUnion) &&
                              type.is_packed && type.packed_dim_left == nullptr;
  return kInPlacePacked ? ctx.FindStructType(key) : nullptr;
}

static bool LayoutHas4StateMember(const StructTypeInfo& layout) {
  for (const auto& field : layout.fields) {
    if (field.nested != nullptr ? LayoutHas4StateMember(*field.nested)
                                : Is4stateType(field.type_kind))
      return true;
  }
  return false;
}

struct PropertyScope {
  const ClassDecl& cls;
  const ScopeMap& params;
  const TypedefMap& types;
};

static const DataType* TypeRangedByItsValue(const ClassMember& member) {
  return member.is_param && member.unpacked_dims.empty() &&
                 TakesItsRangeFromItsValue(member.data_type)
             ? &member.data_type
             : nullptr;
}

static ClassTypeInfo::PropertyInfo PropertyRecord(const ClassMember* member,
                                                  const DataType& type,
                                                  const PropertyScope& scope,
                                                  std::string_view type_key,
                                                  SimContext& ctx) {
  uint32_t w = OuterParamPartsWidth(type, scope.cls, ctx);
  const StructTypeInfo* in_place =
      w == 0 ? InPlacePackedLayout(type, type_key, ctx) : nullptr;
  if (in_place != nullptr) w = in_place->total_width;
  if (w == 0) w = ClassScopedTypeWidth(type, scope.types, scope.params);
  const StructTypeInfo* layout =
      w == 0 ? StructPropertyLayout(type, type_key, ctx) : nullptr;
  if (w == 0) w = layout ? layout->total_width : DeclaredTypeWidth(type, ctx);
  bool sized = w != 0;
  bool four_state = layout != nullptr ? LayoutHas4StateMember(*layout)
                    : sized ? ClassPropertyIs4State(type, scope.types, ctx)
                            : Is4stateType(type, {});
  return {.name = member->name,
          .width = sized ? w : 32,
          .is_static = member->is_static,
          .init_expr = member->init_expr,
          .is_4state = four_state,
          .width_is_declared = sized,
          .is_real = IsRealKind(type.kind),
          .is_string = type.kind == DataTypeKind::kString,
          .is_signed = sized ? ClassPropertyIsSigned(type, scope.types, ctx)
                             : IsSignedType(type, {}),
          .type_name = type_key,
          .is_virtual_interface = type.kind == DataTypeKind::kVirtualInterface,
          .ranged_by_its_value = TypeRangedByItsValue(*member)};
}

struct PropertyKeyScope {
  const ClassTypeInfo& info;
  const ClassDecl& cls;
  const ScopeMap& params;
};

static std::string_view InPlacePropertyKey(const ClassMember& member,
                                           const DataType& type,
                                           const PropertyKeyScope& scope,
                                           SimContext& ctx) {
  if ((type.kind != DataTypeKind::kStruct &&
       type.kind != DataTypeKind::kUnion) ||
      type.packed_dim_left != nullptr)
    return {};
  if (ClassHasValueParams(scope.cls) && !member.is_param) {
    return RegisterSpecializationInPlaceLayout(
        std::string(scope.info.name) + "#()", scope.info, member, scope.params,
        ctx);
  }
  std::string_view key =
      InPlaceAggregateLayoutKey(scope.cls.name, member.name, type, ctx);
  if (!key.empty()) return key;
  return InlineAggregateLayout(type, ctx)->type_name;
}

static std::string_view NamedPropertyLayoutKey(const DataType& type,
                                               std::string_view key,
                                               SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed || type.packed_dim_left != nullptr)
    return key;
  if (type.scope_name.empty() && ctx.FindStructType(key) != nullptr) return key;
  const StructTypeInfo* layout = NamedLayout(type, ctx);
  return layout != nullptr ? layout->type_name : key;
}

static void AddEnclosingTypes(const ClassTypeInfo* info, TypedefMap& own,
                              TypedefMap& named, const SimContext& ctx) {
  for (const auto& [kName, kType] : EnclosingClassTypes(info, ctx)) {
    if (named.count(kName) != 0) continue;
    own.emplace(kName, kType);
    named.emplace(kName, kType);
  }
}

static void CollectClassMembers(ClassTypeInfo* info, const ClassDecl* cls,
                                const ScopeMap& constants, SimContext& ctx) {
  ScopeMap params = ClassParamScope(cls, constants);
  TypedefMap type_params = TypeParamTypes(cls, {}, ctx);
  TypedefRegistryGuard type_param_guard(&type_params, nullptr);
  TypedefMap named_types = ClassNamedTypes(cls, type_params, ctx);
  AddEnclosingTypes(info, type_params, named_types, ctx);
  for (auto* member : cls->members) {
    if (member->kind == ClassMemberKind::kProperty) {
      const DataType* element =
          ArrayTypedefElement(member->data_type, info, ctx);
      const DataType& type = *TypeOfThisNamed(
          element != nullptr ? element : &member->data_type, info, ctx);
      std::string_view key =
          InPlacePropertyKey(*member, type, {*info, *cls, params}, ctx);
      if (key.empty()) {
        key = NamedPropertyLayoutKey(
            type, PropertyTypeKey(type, *info, *cls, params, ctx), ctx);
      }
      info->properties.push_back(PropertyRecord(
          member, ClassPropertyType(type, cls, type_params),
          {.cls = *cls, .params = params, .types = named_types}, key, ctx));
    } else if (member->kind == ClassMemberKind::kMethod && member->method) {
      std::string name(member->method->name);
      info->methods[name] = member->method;
    }
  }
}

static void FoldMultiDimExtents(const std::vector<Expr*>& dims,
                                const ScopeMap& scope, SimContext& ctx,
                                Arena& arena,
                                ClassTypeInfo::PropertyInfo* prop) {
  std::vector<uint32_t> los;
  std::vector<uint32_t> sizes;
  std::vector<bool> descending;
  for (const Expr* dim : dims) {
    PropertyArrayDim folded = FoldPropertyDimension(dim, scope, ctx, arena);
    if (folded.size == 0) return;
    los.push_back(static_cast<uint32_t>(folded.lo));
    sizes.push_back(folded.size);
    descending.push_back(folded.descending);
  }
  prop->dim_los = std::move(los);
  prop->dim_sizes = std::move(sizes);
  prop->dim_descending = std::move(descending);
}

static ClassTypeInfo::PropertyInfo* OwnProperty(ClassTypeInfo* info,
                                                std::string_view name) {
  for (auto& prop : info->properties) {
    if (prop.name == name) return &prop;
  }
  return nullptr;
}

static bool IsVariableDim(const Expr* dim) {
  return dim == nullptr || IsQueueDim(dim);
}

static bool FoldFixedDims(std::span<Expr* const> dims, const ScopeMap& scope,
                          SimContext& ctx, Arena& arena,
                          std::vector<PropertyArrayDim>& out) {
  for (const Expr* dim : dims) {
    if (IsVariableDim(dim)) return false;
    PropertyArrayDim folded = FoldPropertyDimension(dim, scope, ctx, arena);
    if (folded.size == 0) return false;
    out.push_back(folded);
  }
  return true;
}

template <typename Shaped>
static void ApplyElementDims(Shaped* target,
                             const std::vector<PropertyArrayDim>& trailing,
                             uint32_t levels) {
  target->elements_are_queues = levels > 0 || !trailing.empty();
  target->nested_queue_levels =
      levels > 0
          ? levels - 1
          : static_cast<uint32_t>(trailing.empty() ? 0 : trailing.size() - 1);
  if (trailing.empty()) return;
  target->element_array_size = trailing[0].size;
  target->element_array_lo = trailing[0].lo;
  target->element_array_descending = trailing[0].descending;
  for (size_t i = 1; i < trailing.size(); ++i) {
    target->element_inner_dims.push_back(
        {.size = trailing[i].size,
         .lo = trailing[i].lo,
         .descending = trailing[i].descending});
  }
}

static const QueueObject* ElementQueueTemplate(
    const ClassTypeInfo::PropertyInfo& prop,
    const std::vector<PropertyArrayDim>& trailing, uint32_t levels,
    Arena& arena) {
  auto* q = arena.Create<QueueObject>();
  q->elem_width = prop.width;
  q->is_4state = prop.is_4state;
  q->is_signed = prop.is_signed;
  ApplyElementDims(q, trailing, levels);
  return q;
}

static const AssocArrayObject* InnerAssocTemplate(
    const ClassTypeInfo::PropertyInfo& prop, const Expr* dim, SimContext& ctx,
    Arena& arena) {
  const AssocArraySpec kSpec = AssocIndexSpec(dim, prop.is_4state, ctx);
  auto* inner = arena.Create<AssocArrayObject>();
  inner->elem_width = prop.width;
  inner->is_4state = kSpec.is_4state;
  inner->is_signed = prop.is_signed;
  inner->is_string_key = IsStringIndexDim(dim, ctx);
  inner->is_wildcard = kSpec.is_wildcard;
  inner->is_index_signed = kSpec.is_index_signed;
  inner->index_width = kSpec.index_width;
  inner->index_class = kSpec.index_class;
  inner->index_type_name = kSpec.index_type_name;
  return inner;
}

static void ShapeAssocProperty(ClassTypeInfo::PropertyInfo* prop,
                               const std::vector<Expr*>& dims,
                               const ScopeMap& scope, SimContext& ctx,
                               Arena& arena) {
  prop->is_unpacked_array = true;
  if (dims.size() < 2) return;
  auto* shape = arena.Create<AssocArrayObject>();
  if (IsAssocIndexDim(dims[1], ctx)) {
    shape->element_assoc = InnerAssocTemplate(*prop, dims[1], ctx, arena);
    prop->assoc_shape = shape;
    return;
  }
  const uint32_t kLevels = QueueLevelsFrom(dims, 1);
  std::vector<PropertyArrayDim> trailing;
  if (kLevels == 0 && !FoldFixedDims(std::span<Expr* const>(dims).subspan(1),
                                     scope, ctx, arena, trailing))
    return;
  ApplyElementDims(shape, trailing, kLevels);
  prop->assoc_shape = shape;
}

static void RecordFixedPrefix(ClassTypeInfo::PropertyInfo* prop,
                              const std::vector<PropertyArrayDim>& lead) {
  if (lead.size() == 1) {
    prop->array_size = lead[0].size;
    prop->array_lo = lead[0].lo;
    prop->array_descending = lead[0].descending;
    return;
  }
  for (const PropertyArrayDim& dim : lead) {
    prop->dim_los.push_back(static_cast<uint32_t>(dim.lo));
    prop->dim_sizes.push_back(dim.size);
    prop->dim_descending.push_back(dim.descending);
  }
}

static bool ShapeQueueProperty(ClassTypeInfo::PropertyInfo* prop,
                               const std::vector<Expr*>& dims,
                               const ScopeMap& scope, SimContext& ctx,
                               Arena& arena) {
  const uint32_t kLevels = QueueLevelsFrom(dims, 1);
  std::vector<PropertyArrayDim> trailing;
  if (kLevels == 0 && !FoldFixedDims(std::span<Expr* const>(dims).subspan(1),
                                     scope, ctx, arena, trailing))
    return false;
  prop->queue_shape = ElementQueueTemplate(*prop, trailing, kLevels, arena);
  return true;
}

static bool ShapeElementQueueProperty(ClassTypeInfo::PropertyInfo* prop,
                                      const std::vector<Expr*>& dims,
                                      const ScopeMap& scope, SimContext& ctx,
                                      Arena& arena) {
  size_t first = 0;
  while (first < dims.size() && !IsVariableDim(dims[first])) ++first;
  if (first == dims.size()) return false;
  if (first == 0)
    return dims.size() > 1 && ShapeQueueProperty(prop, dims, scope, ctx, arena);
  std::vector<PropertyArrayDim> lead;
  std::vector<PropertyArrayDim> trailing;
  const uint32_t kLevels = QueueLevelsFrom(dims, first + 1);
  const std::span<Expr* const> kDims(dims);
  if (!FoldFixedDims(kDims.first(first), scope, ctx, arena, lead) ||
      (kLevels == 0 &&
       !FoldFixedDims(kDims.subspan(first + 1), scope, ctx, arena, trailing)))
    return false;
  RecordFixedPrefix(prop, lead);
  prop->element_queue = ElementQueueTemplate(*prop, trailing, kLevels, arena);
  return true;
}

static void ShapeArrayProperty(ClassTypeInfo::PropertyInfo* prop,
                               const std::vector<Expr*>& dims,
                               const ScopeMap& scope, SimContext& ctx,
                               Arena& arena) {
  prop->is_unpacked_array = !dims.empty();
  if (ShapeElementQueueProperty(prop, dims, scope, ctx, arena)) return;
  if (dims.size() > 1) FoldMultiDimExtents(dims, scope, ctx, arena, prop);
  if (dims.size() != 1) return;
  const bool kDynamic = dims[0] == nullptr;
  PropertyArrayDim dim =
      kDynamic ? PropertyArrayDim{}
               : FoldPropertyDimension(dims[0], scope, ctx, arena);
  if (dim.size == 0 && !kDynamic) return;
  prop->array_size = dim.size;
  prop->array_lo = dim.lo;
  prop->array_descending = dim.descending;
  prop->is_dynamic = kDynamic;
}

static void ShapeElementQueueTemplate(const ClassTypeInfo* info,
                                      ClassTypeInfo::PropertyInfo* prop,
                                      const ClassMember* member,
                                      SimContext& ctx, Arena& arena) {
  if (prop->element_queue == nullptr) return;
  auto* shaped = arena.Create<QueueObject>(*prop->element_queue);
  shaped->elem_width = prop->width;
  ctx.PushMethodClass(info);
  ShapePackedElements(&ClassDeclaredType(member->data_type, info, ctx), shaped,
                      ctx, arena);
  ctx.PopMethodClass();
  prop->element_queue = shaped;
}

void ShapeArrayProperties(ClassTypeInfo* info, const ClassDecl* cls,
                          const ScopeMap& scope, SimContext& ctx,
                          Arena& arena) {
  for (const auto* member : cls->members) {
    if (member->kind != ClassMemberKind::kProperty) continue;
    ClassTypeInfo::PropertyInfo* prop = OwnProperty(info, member->name);
    const std::vector<Expr*> kDims = PropertyUnpackedDims(member, info, ctx);
    if (IsAssocPropertyDecl(member, info, ctx)) {
      ShapeAssocProperty(prop, kDims, scope, ctx, arena);
      continue;
    }
    ShapeArrayProperty(prop, kDims, scope, ctx, arena);
    ShapeElementQueueTemplate(info, prop, member, ctx, arena);
  }
}

static void MakeParamArraysStatic(ClassTypeInfo* info, const ClassDecl* cls,
                                  const ScopeMap& constants, SimContext& ctx,
                                  Arena& arena) {
  for (const auto* member : cls->members) {
    if (member->kind != ClassMemberKind::kProperty || !member->is_param)
      continue;
    ClassTypeInfo::PropertyInfo* prop = OwnProperty(info, member->name);
    if (prop->IsArray() || prop->dim_sizes.size() >= 2 ||
        IsQueuePropertyDecl(member, info, ctx) ||
        IsAssocPropertyDecl(member, info, ctx))
      prop->is_static = true;
  }
  ScopeMap scope = ClassParamScope(cls, constants);
  const TypedefMap kNamedTypes =
      ClassNamedTypes(cls, TypeParamTypes(cls, {}, ctx), ctx);
  for (size_t i = 0; i < cls->params.size(); ++i) {
    const auto& [kPname, kPexpr] = cls->params[i];
    auto dims = cls->param_port_unpacked_dims.find(kPname);
    if (dims == cls->param_port_unpacked_dims.end()) continue;
    auto* port = arena.Create<ClassMember>();
    port->kind = ClassMemberKind::kProperty;
    port->name = kPname;
    port->data_type = cls->param_types[i];
    port->init_expr = kPexpr;
    port->unpacked_dims = dims->second;
    port->is_static = true;
    port->is_param = true;
    info->port_param_members.push_back(port);
    info->properties.push_back(PropertyRecord(
        port, port->data_type,
        {.cls = *cls, .params = scope, .types = kNamedTypes},
        PropertyTypeKey(port->data_type, *info, *cls, scope, ctx), ctx));
    ShapeArrayProperty(&info->properties.back(), dims->second, scope, ctx,
                       arena);
  }
}

static void StoreClassParam(ClassTypeInfo* info, std::string_view pname,
                            const Logic4Vec& value) {
  info->static_properties[std::string(pname)] = value;
}

static void BindEnclosingTypeParams(const ClassTypeInfo* info, SimContext& ctx,
                                    Arena& arena) {
  TypedefMap own;
  TypedefMap named = ClassNamedTypes(info->decl, own, ctx);
  for (const auto& [kName, kDefault] : info->decl->params)
    named.emplace(kName, DataType());
  AddEnclosingTypes(info, own, named, ctx);
  for (const auto& [kName, kType] : own)
    ctx.BindScopeTypeActual(kName, arena.Create<DataType>(kType));
}

static void InitClassParams(ClassTypeInfo* info, const ClassDecl* cls,
                            SimContext& ctx, Arena& arena) {
  ctx.PushScope();
  BindEnclosingTypeParams(info, ctx, arena);
  ctx.PushMethodClass(info);
  ClassParamSizer sizer(cls, info->name);
  for (size_t i = 0; i < cls->params.size(); ++i) {
    const auto& [kPname, kPexpr] = cls->params[i];
    if (OwnProperty(info, kPname) == nullptr)
      info->properties.push_back({kPname, 32, false});
    StoreClassParam(info, kPname,
                    kPexpr ? sizer.Value(i, kPexpr, ctx, arena)
                           : MakeLogic4VecVal(arena, 32, 0));
  }
  for (const auto* member : cls->members) {
    if (member->kind != ClassMemberKind::kProperty || !member->is_param)
      continue;
    uint32_t w = EvalTypeWidth(member->data_type, {});
    if (w == 0) w = 32;
    StoreClassParam(info, member->name,
                    member->init_expr
                        ? sizer.Value(member->name, &member->data_type,
                                      member->init_expr, ctx, arena)
                        : MakeLogic4VecVal(arena, w, 0));
  }
  FoldClassBodyParams(ClassParamSizer(cls, info->name),
                      ClassStaticStorage(info), ctx, arena);
  ctx.PopMethodClass();
  ctx.PopScope();
}

static void InheritInterfaceStaticsAndEnums(ClassTypeInfo* info,
                                            const ClassTypeInfo* src) {
  for (const auto& [kKey, kValue] : src->static_properties) {
    if (info->static_properties.find(kKey) == info->static_properties.end())
      info->static_properties[kKey] = kValue;
  }
  for (const auto& [kKey, kValue] : src->enum_members) {
    if (info->enum_members.find(kKey) == info->enum_members.end()) {
      info->enum_members[kKey] = kValue;
      auto shape = src->enum_literal_shapes.find(kKey);
      if (shape != src->enum_literal_shapes.end())
        info->enum_literal_shapes[kKey] = shape->second;
    }
  }
}

static void InheritInterfaceMembers(ClassTypeInfo* info) {
  if (info->parent && info->parent->is_interface)
    InheritInterfaceStaticsAndEnums(info, info->parent);
  for (const auto* iface : info->extended_interfaces)
    InheritInterfaceStaticsAndEnums(info, iface);
}

static ClassTypeInfo* PackageClassType(std::string_view scope,
                                       std::string_view name, SimContext& ctx) {
  if (scope.empty()) return nullptr;
  return ctx.FindClassType(std::string(scope) + "::" + std::string(name));
}

static ClassTypeInfo* InterfaceClassType(const InterfaceRef& ref,
                                         SimContext& ctx) {
  ClassTypeInfo* in_package = PackageClassType(ref.scope, ref.name, ctx);
  return in_package != nullptr ? in_package : ctx.FindClassType(ref.name);
}

static ClassTypeInfo* BaseClassOf(const ClassDecl* cls, SimContext& ctx,
                                  Arena& arena) {
  if (!cls->base_class_scope_type_params.empty()) {
    ClassTypeInfo* outer = ctx.FindClassType(cls->base_class_scope);
    if (outer == nullptr) return nullptr;
    const ClassTypeInfo* spec =
        SpecializationOf(outer, cls->base_class_scope_type_params, ctx, arena);
    return ctx.FindClassType(std::string(spec->name) +
                             "::" + std::string(cls->base_class));
  }
  ClassTypeInfo* in_package =
      PackageClassType(cls->base_class_scope, cls->base_class, ctx);
  if (in_package != nullptr) return in_package;
  if (cls->type_param_names.count(cls->base_class) == 0)
    return ctx.FindClassType(cls->base_class);
  const DataType* def = TypeParamActual(nullptr, cls, cls->base_class);
  if (def == nullptr || def->kind != DataTypeKind::kNamed) return nullptr;
  return ctx.FindClassType(def->type_name);
}

static void PopulateClassType(ClassTypeInfo* info, const ClassDecl* cls,
                              const ClassDeclScope& scope, SimContext& ctx,
                              Arena& arena) {
  if (!cls->base_class.empty()) info->parent = BaseClassOf(cls, ctx, arena);
  info->unit_constants = &scope.constants;
  for (const auto& ref : cls->extends_interfaces) {
    auto* iface = InterfaceClassType(ref, ctx);
    if (iface) info->extended_interfaces.push_back(iface);
  }
  for (const auto& ref : cls->implements_types) {
    auto* iface = InterfaceClassType(ref, ctx);
    if (iface) info->extended_interfaces.push_back(iface);
  }
  CollectClassMembers(info, cls, scope.constants, ctx);
  AttachScopeMethodBodies(info, cls, scope.items);
  ShapeArrayProperties(info, cls, ClassParamScope(cls, scope.constants), ctx,
                       arena);
  MakeParamArraysStatic(info, cls, scope.constants, ctx, arena);
  SizeDefaultTypeParamProperties(info, {},
                                 ClassParamScope(cls, scope.constants), ctx);
  BuildVTable(info, cls);
  CreateStaticProperties(info, arena);
  InitClassParams(info, cls, ctx, arena);
  CollectClassEnumMembers(info, cls, ClassParamScope(cls, scope.constants), ctx,
                          arena);
  if (cls->is_interface) InheritInterfaceMembers(info);
}

static void RecordClassPackage(ClassTypeInfo* info, std::string_view package,
                               SimContext& ctx) {
  if (package.empty()) return;
  info->package = package;
  for (const auto& entry : info->methods) {
    ctx.RegisterSubroutinePackage(entry.second, package);
  }
}

static void AddClassConstant(ScopeMap& scope, const ClassTypeInfo& cls,
                             std::string_view name) {
  const Logic4Vec& value = cls.static_properties.at(std::string(name));
  if (value.is_real || !value.IsKnown()) return;
  scope[name] = SelectBoundValue(value);
}

static const ScopeMap& EnclosingConstants(const ClassTypeInfo& outer,
                                          Arena& arena) {
  auto* scope = arena.Create<ScopeMap>(*outer.unit_constants);
  const ClassDecl* decl = outer.decl;
  for (const auto& [kName, kDefault] : decl->params) {
    if (decl->type_param_names.count(kName) == 0)
      AddClassConstant(*scope, outer, kName);
  }
  for (const ClassMember* member : decl->members) {
    if (member->kind == ClassMemberKind::kProperty && member->is_param)
      AddClassConstant(*scope, outer, member->name);
  }
  return *scope;
}

static void LowerNestedClass(ClassTypeInfo* outer, const ClassDecl* nested,
                             SimContext& ctx, Arena& arena) {
  auto qualified = std::string(outer->name) + "::" + std::string(nested->name);
  auto* info = arena.Create<ClassTypeInfo>();
  info->name = *arena.Create<std::string>(std::move(qualified));
  info->decl = nested;
  info->is_abstract = nested->is_virtual;
  info->is_interface = nested->is_interface;
  info->enclosing = outer;
  info->instance_scope = outer->instance_scope;
  const std::vector<ModuleItem*> kNoItems;
  PopulateClassType(info, nested, {kNoItems, EnclosingConstants(*outer, arena)},
                    ctx, arena);
  RecordClassPackage(info, outer->package, ctx);
  ctx.RegisterClassType(info->name, info);
  BindDeclarationBase(info, ctx, arena);
  LowerNestedClassesUnder(info, ctx, arena);
}

void LowerNestedClassesUnder(ClassTypeInfo* outer, SimContext& ctx,
                             Arena& arena) {
  for (const auto* member : outer->decl->members) {
    if (member->kind == ClassMemberKind::kClassDecl && member->nested_class)
      LowerNestedClass(outer, member->nested_class, ctx, arena);
  }
}

std::string_view Lowerer::DeclaringPackage(const ClassDecl* cls) const {
  if (design_ == nullptr) return {};
  for (const auto* pkg : design_->packages) {
    for (const auto* item : pkg->items) {
      if (item->kind == ModuleItemKind::kClassDecl && item->class_decl == cls)
        return pkg->name;
    }
  }
  return {};
}

void Lowerer::RegisterClassDecl(const ClassDecl* cls,
                                const std::vector<ModuleItem*>& scope_items,
                                bool in_generate_block) {
  auto* info = arena_.Create<ClassTypeInfo>();
  info->name = cls->name;
  info->decl = cls;
  info->instance_scope = *arena_.Create<std::string>(ctx_.ClassInstanceScope());
  info->in_generate_block = in_generate_block;
  info->is_abstract = cls->is_virtual;
  info->is_interface = cls->is_interface;
  static const ScopeMap kNoConstants;
  const ScopeMap& constants =
      design_ != nullptr ? design_->unit_constants : kNoConstants;
  std::string_view scope = DeclaringPackage(cls);
  if (scope.empty()) scope = UnitScopeOfClass(design_, cls, arena_);
  if (!scope.empty()) ctx_.PushScope(scope);
  PopulateClassType(info, cls, {scope_items, constants}, ctx_, arena_);
  if (!scope.empty()) ctx_.PopScope();
  RecordClassPackage(info, scope, ctx_);
  ctx_.RegisterClassType(cls->name, info);
  RegisterClassScopeTypedefAliases(info, ctx_, arena_);
  BindDeclarationBase(info, ctx_, arena_);
  LowerNestedClassesUnder(info, ctx_, arena_);
}

static bool DeclaredInGenerateBlock(const RtlirModule& mod,
                                    const ClassDecl* cls) {
  return std::ranges::any_of(mod.gen_block_classes,
                             [cls](const RtlirGenBlockClass& declared) {
                               return declared.decl == cls;
                             });
}

void Lowerer::RegisterModuleClassDecl(const RtlirModule* mod,
                                      const ClassDecl* cls) {
  RegisterClassDecl(cls, mod->function_decls,
                    DeclaredInGenerateBlock(*mod, cls));
}

void Lowerer::InitClassStaticProperties(const ClassDecl* cls) {
  ClassTypeInfo* info = ctx_.FindClassType(cls->name);
  if (info == nullptr || info->decl != cls) return;
  if (!info->package.empty()) ctx_.PushScope(info->package);
  ctx_.PushScope();
  BindStaticInitTypeActuals(info, ctx_);
  BindStaticInitValueParams(info, ctx_);
  InitStaticProperties(info, ctx_, arena_);
  ctx_.PopScope();
  if (!info->package.empty()) ctx_.PopScope();
}

void Lowerer::LowerClassDecl(const ClassDecl* cls,
                             const std::vector<ModuleItem*>& scope_items) {
  RegisterClassDecl(cls, scope_items, false);
  InitClassStaticProperties(cls);
}

}  // namespace delta
