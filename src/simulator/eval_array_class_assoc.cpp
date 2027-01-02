#include "simulator/eval_array_class_assoc.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/array_value_receiver.h"
#include "simulator/assoc_element.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/declared_class_key.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_assoc.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_callee_declaration.h"
#include "simulator/eval_function_args_scoped.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_semaphore.h"
#include "simulator/eval_struct_property.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

const DataType* TypeParamActual(const ClassObject* obj, const ClassDecl* decl,
                                std::string_view pname) {
  if (obj != nullptr) {
    auto it = obj->type_param_actuals.find(std::string(pname));
    if (it != obj->type_param_actuals.end()) return it->second;
  }
  for (size_t i = 0; i < decl->params.size(); ++i) {
    if (decl->params[i].first == pname) return &decl->param_types[i];
  }
  return nullptr;
}

namespace {

struct PropertyDeclaration {
  const ClassMember* member = nullptr;
  const ClassTypeInfo* declaring = nullptr;
};

PropertyDeclaration FindPropertyDeclaration(const ClassTypeInfo* from,
                                            std::string_view field) {
  for (const auto* t = from; t != nullptr; t = t->parent) {
    if (t->decl == nullptr) continue;
    for (const auto* m : t->decl->members) {
      if (m->kind == ClassMemberKind::kProperty && m->name == field)
        return {m, t};
    }
  }
  return {};
}

}  // namespace

std::string_view TypeParamNamedBy(const ClassDecl* decl,
                                  std::string_view name) {
  if (decl->type_param_names.count(name) != 0) return name;
  for (const auto* m : decl->members) {
    if (m->kind != ClassMemberKind::kTypedef || m->name != name) continue;
    const DataType& t = m->typedef_item->typedef_type;
    bool bare = t.kind == DataTypeKind::kNamed && t.scope_name.empty() &&
                t.packed_dim_left == nullptr && t.type_params.empty() &&
                m->typedef_item->unpacked_dims.empty();
    if (bare && decl->type_param_names.count(t.type_name) != 0)
      return t.type_name;
    return {};
  }
  return {};
}

static std::string_view PackageQualifiedClassKey(std::string_view key,
                                                 std::string_view package,
                                                 SimContext& ctx) {
  if (package.empty() || key.empty()) return key;
  auto* qualified = ctx.GetArena().Create<std::string>(
      std::string(package).append("::").append(key));
  return ctx.FindClassType(*qualified) != nullptr ? *qualified : key;
}

static std::string_view DeclaredPropertyClassKey(const DataType& type,
                                                 const ClassTypeInfo* declaring,
                                                 SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  std::string_view package = declaring->package;
  if (!package.empty()) ctx.PushScope(package);
  std::string_view key = PackageQualifiedClassKey(
      DeclaredClassKeyInScope(type, declaring, ctx, arena), package, ctx);
  if (!key.empty() && !OwnClassActuals(type).empty()) {
    key = SpecializationUnderOwnParams(declaring, ctx.FindClassType(key),
                                       OwnClassActuals(type), ctx, arena)
              ->name;
  }
  if (!package.empty()) ctx.PopScope();
  return key;
}

bool PropertyIsRandom(const ClassTypeInfo* from, std::string_view field) {
  const ClassMember* member = FindPropertyDeclaration(from, field).member;
  return member != nullptr && member->is_rand;
}

std::string_view PropertyClassName(const ClassObject* obj,
                                   const ClassTypeInfo* from,
                                   std::string_view field, SimContext& ctx) {
  PropertyDeclaration decl = FindPropertyDeclaration(from, field);
  if (decl.member == nullptr) return {};
  const DataType& type = decl.member->data_type;
  std::string_view key = DeclaredPropertyClassKey(type, decl.declaring, ctx);
  if (!key.empty()) return key;
  const ClassDecl* cls = decl.declaring->decl;
  if (cls->type_param_names.count(type.type_name) == 0) return {};
  const DataType* bound = TypeParamActual(obj, cls, type.type_name);
  if (bound->kind != DataTypeKind::kNamed) return {};
  return DeclaredPropertyClassKey(*bound, decl.declaring, ctx);
}

bool PropertyIsArray(const ClassTypeInfo* from, std::string_view field,
                     SimContext& ctx) {
  PropertyDeclaration decl = FindPropertyDeclaration(from, field);
  if (decl.member == nullptr) return false;
  return !decl.member->unpacked_dims.empty() ||
         PropertyTypedefItem(decl.member, decl.declaring, ctx) != nullptr;
}

bool IsHandlePath(const Expr* expr) {
  if (expr->kind == ExprKind::kIdentifier) return true;
  if (expr->kind == ExprKind::kCall) return StartsAtHeldCall(expr);
  if (expr->kind == ExprKind::kSelect)
    return expr->index_end == nullptr && IsHandlePath(expr->base);
  if (expr->kind != ExprKind::kMemberAccess) return false;
  return expr->is_scope_resolution || IsHandlePath(expr->lhs);
}

static bool PassesAScopedNameOrAnElement(const Expr* expr) {
  while (expr->kind == ExprKind::kMemberAccess && !expr->is_scope_resolution)
    expr = expr->lhs;
  return expr->kind == ExprKind::kMemberAccess ||
         expr->kind == ExprKind::kSelect;
}

bool NamesAnInstance(const Expr* side, SimContext& ctx) {
  return side->kind == ExprKind::kIdentifier &&
         ctx.FindVariable(side->text) == nullptr &&
         !ClassScopeDeclares(side->text, ctx) &&
         !ctx.ResolveInstanceScope(side->text).empty();
}

bool NamesSuper(const Expr* side) {
  return side->kind == ExprKind::kIdentifier && side->text == "super";
}

bool NamesTheRunningObject(const Expr* side) {
  return NamesSuper(side) ||
         (side->kind == ExprKind::kIdentifier && side->text == "this");
}

const ClassTypeInfo* ClassSearchedThrough(const Expr* access,
                                          const ClassObject& obj,
                                          SimContext& ctx) {
  return NamesSuper(access->lhs)
             ? ClassReachedBySuper(ctx)
             : obj.LevelSearchedFrom(DeclaredClassOfHandle(access->lhs, ctx),
                                     access->rhs->text);
}

ClassObject* HandleSideObject(const Expr* side, SimContext& ctx, Arena& arena) {
  if (!IsHandlePath(side) || NamesAnInstance(side, ctx)) return nullptr;
  const bool kMayHoldAValue = PassesAScopedNameOrAnElement(side) ||
                              StructLayoutOfOperand(side, ctx) != nullptr;
  if (kMayHoldAValue && DeclaredClassOfHandle(side, ctx) == nullptr)
    return nullptr;
  if (NamesTheRunningObject(side)) return ctx.CurrentThis();
  return ctx.GetClassObject(EvalExpr(side, ctx, arena).ToUint64());
}

static bool HoldsAStructure(const Expr* side, SimContext& ctx) {
  const bool kHasLayout = StructLayoutOfOperand(side, ctx) != nullptr ||
                          ContainerElementLayout(side, ctx) != nullptr;
  return kHasLayout && DeclaredClassOfHandle(side, ctx) == nullptr;
}

ClassObject* ObjectHoldingMember(const Expr* side, SimContext& ctx,
                                 Arena& arena) {
  if (NamesTheRunningObject(side)) return ctx.CurrentThis();
  if (NamesAnInstance(side, ctx) || IsUnnamedArray(side, ctx) ||
      HoldsAStructure(side, ctx))
    return nullptr;
  return ctx.GetClassObject(EvalExpr(side, ctx, arena).ToUint64());
}

const ClassTypeInfo* ClassNamedByScope(const Expr* scope, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const ClassTypeInfo* cls = ScopeNamedSpecialization(scope, ctx, arena);
  return cls != nullptr ? cls : ctx.FindClassType(ScopedClassKey(scope, arena));
}

static const ClassTypeInfo* DeclaredClassOfScopedHandle(const Expr* side,
                                                        SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const ClassTypeInfo* cls = ClassNamedByScope(side->lhs, ctx);
  return ctx.FindClassType(
      cls != nullptr
          ? PropertyClassName(nullptr, cls, side->rhs->text, ctx)
          : ctx.GetVariableClassType(ScopedOrBareTargetKey(side, arena)));
}

static const StructFieldInfo* FieldNamedBy(const Expr* side, SimContext& ctx);

static const StructTypeInfo* LayoutHolding(const Expr* side, SimContext& ctx) {
  while (side->kind == ExprKind::kSelect) side = side->base;
  if (side->kind != ExprKind::kMemberAccess || side->is_scope_resolution)
    return nullptr;
  if (const ClassTypeInfo* cls = DeclaredClassOfHandle(side->lhs, ctx)) {
    const ClassTypeInfo::PropertyInfo* prop =
        cls->FindProperty(side->rhs->text);
    return prop != nullptr ? ctx.FindStructType(prop->type_name) : nullptr;
  }
  const StructFieldInfo* field = FieldNamedBy(side, ctx);
  return field != nullptr ? FieldStructLayout(*field, ctx) : nullptr;
}

static const StructFieldInfo* FieldNamedBy(const Expr* side, SimContext& ctx) {
  if (const StructFieldInfo* named = NamedStructMember(side, ctx)) return named;
  if (const StructFieldInfo* returned =
          CallResultField(side, ctx, ctx.GetArena()))
    return returned;
  const StructTypeInfo* holder = LayoutHolding(side->lhs, ctx);
  return holder != nullptr ? FindStructField(holder, side->rhs->text) : nullptr;
}

static const ClassTypeInfo* ClassOfHandleElsewhere(const Expr* side,
                                                   SimContext& ctx) {
  for (const std::string& key :
       ctx.ScopedObjectKeys(ArrayRootKey(side, ctx.GetArena()))) {
    if (const ClassTypeInfo* cls =
            ctx.FindClassType(ctx.GetVariableClassType(key)))
      return cls;
  }
  return nullptr;
}

static const ClassTypeInfo* ClassOfHeldHandle(const Expr* side,
                                              SimContext& ctx) {
  const StructFieldInfo* field = FieldNamedBy(side, ctx);
  return field != nullptr ? StructMemberClass(*field, ctx)
                          : ClassOfHandleElsewhere(side, ctx);
}

static std::string_view ClassRecordedFor(std::string_view name,
                                         SimContext& ctx) {
  if (const std::string_view* local = ctx.FindLocalClassType(name))
    return *local;
  return ClassMemberHides(name, ctx) ? std::string_view{}
                                     : ctx.GetVariableClassType(name);
}

const ClassTypeInfo* DeclaredClassOfHandle(const Expr* side, SimContext& ctx) {
  if (side->kind == ExprKind::kCall) return CallResultClass(side, ctx);
  if (side->kind == ExprKind::kSelect)
    return DeclaredClassOfHandle(side->base, ctx);
  if (side->kind == ExprKind::kMemberAccess) {
    if (side->is_scope_resolution)
      return DeclaredClassOfScopedHandle(side, ctx);
    const ClassTypeInfo* outer = DeclaredClassOfHandle(side->lhs, ctx);
    return outer != nullptr ? ctx.FindClassType(PropertyClassName(
                                  nullptr, outer, side->rhs->text, ctx))
                            : ClassOfHeldHandle(side, ctx);
  }
  if (side->kind != ExprKind::kIdentifier) return nullptr;
  if (side->text == "this") return ctx.CurrentMethodClass();
  if (side->text == "super") return ClassReachedBySuper(ctx);
  std::string_view name = ClassRecordedFor(side->text, ctx);
  if (name.empty() && ctx.CurrentMethodClass() != nullptr &&
      ctx.FrameDeclaring(side->text) == nullptr) {
    name = PropertyClassName(ctx.CurrentThis(), ctx.CurrentMethodClass(),
                             side->text, ctx);
  }
  return name.empty() ? nullptr : ctx.FindClassType(name);
}

std::string InstanceMemberKey(const Expr* access, SimContext& ctx,
                              Arena& arena) {
  if (access->kind == ExprKind::kIdentifier) return std::string(access->text);
  if (access->kind == ExprKind::kSelect) {
    return InstanceMemberKey(access->base, ctx, arena) + "[" +
           std::to_string(LongintValue(EvalExpr(access->index, ctx, arena))) +
           "]";
  }
  if (access->kind != ExprKind::kMemberAccess || access->is_scope_resolution)
    return {};
  std::string prefix = InstanceMemberKey(access->lhs, ctx, arena);
  if (prefix.empty()) return {};
  return prefix + "." + std::string(access->rhs->text);
}

static const ModuleItem* OwnTypedefItem(const ClassTypeInfo* t,
                                        std::string_view name) {
  if (t->decl == nullptr) return nullptr;
  for (const ClassMember* m : t->decl->members) {
    if (m->kind == ClassMemberKind::kTypedef && m->name == name)
      return m->typedef_item;
  }
  return nullptr;
}

TypeScope TypeScopeOf(const ClassTypeInfo* cls) {
  if (cls == nullptr) return {};
  return {.cls = cls, .package = cls->package};
}

static ScopedTypedef ClassScopeTypedef(const ClassTypeInfo* from,
                                       std::string_view name) {
  for (const ClassTypeInfo* scope = from; scope != nullptr;
       scope = scope->enclosing) {
    for (const ClassTypeInfo* t = scope; t != nullptr; t = t->parent) {
      if (const ModuleItem* item = OwnTypedefItem(t, name))
        return {.item = item, .scope = TypeScopeOf(t)};
    }
  }
  return {};
}

const ModuleItem* ClassScopeTypedefItem(const ClassTypeInfo* from,
                                        std::string_view name) {
  return ClassScopeTypedef(from, name).item;
}

static const ClassTypeInfo* ScopeClassOf(const DataType& type,
                                         SimContext& ctx) {
  DataType scope;
  scope.kind = DataTypeKind::kNamed;
  scope.type_name = type.scope_name;
  if (!type.outer_scope_names.empty()) {
    scope.scope_name = type.outer_scope_names.back();
    scope.outer_scope_names.assign(type.outer_scope_names.begin(),
                                   type.outer_scope_names.end() - 1);
  }
  return ctx.FindClassType(TypeChainKey(scope));
}

static ScopedTypedef ImportedTypedef(std::string_view seen,
                                     const SimContext& ctx) {
  const std::string_view kDeclared = ctx.FindImportedTypeName(seen);
  if (kDeclared.empty()) return {};
  return {.item = ctx.FindTypedefItem(kDeclared),
          .scope = {.cls = nullptr,
                    .package = kDeclared.substr(0, kDeclared.rfind("::"))}};
}

ScopedTypedef PackageTypedefSeenFrom(const DataType& type,
                                     std::string_view package,
                                     const SimContext& ctx) {
  if (!type.scope_name.empty()) {
    return {.item = ctx.FindTypedefItem(TypeChainKey(type)),
            .scope = {.cls = nullptr, .package = type.scope_name}};
  }
  if (!package.empty()) {
    const std::string kSeen =
        std::string(package) + "::" + std::string(type.type_name);
    if (const ModuleItem* item = ctx.FindTypedefItem(kSeen))
      return {.item = item, .scope = {.cls = nullptr, .package = package}};
    const ScopedTypedef kImported = ImportedTypedef(kSeen, ctx);
    if (kImported.item != nullptr) return kImported;
  }
  if (const ModuleItem* item = ctx.FindTypedefItem(type.type_name))
    return {.item = item, .scope = {}};
  return ImportedTypedef(type.type_name, ctx);
}

ScopedTypedef TypedefSeenFrom(const DataType& type, const TypeScope& from,
                              SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed) return {};
  if (!type.scope_name.empty()) {
    if (const ClassTypeInfo* cls = ScopeClassOf(type, ctx))
      return ClassScopeTypedef(cls, type.type_name);
  } else if (const ScopedTypedef kInClass =
                 ClassScopeTypedef(from.cls, type.type_name);
             kInClass.item != nullptr) {
    return kInClass;
  }
  return PackageTypedefSeenFrom(type, from.package, ctx);
}

const ModuleItem* TypedefItemSeenFrom(const DataType& type,
                                      const ClassTypeInfo* from,
                                      SimContext& ctx) {
  return TypedefSeenFrom(type, TypeScopeOf(from), ctx).item;
}

static const DataType* SpecializationTypeActual(const ClassTypeInfo* declaring,
                                                std::string_view name) {
  const ClassDecl* decl = declaring->decl;
  if (declaring->param_actuals != nullptr) {
    for (size_t i = 0; i < decl->params.size(); ++i) {
      if (decl->params[i].first != name) continue;
      if (const DataType* actual =
              ActualForParam(*declaring->param_actuals, i, name)) {
        return actual;
      }
    }
  }
  return TypeParamActual(nullptr, decl, name);
}

static bool NamesClassTypeParam(const DataType& type,
                                const ClassTypeInfo* cls) {
  return cls != nullptr && type.kind == DataTypeKind::kNamed &&
         type.scope_name.empty() &&
         cls->decl->type_param_names.count(type.type_name) != 0;
}

ClassTypeActual ClassTypeParamActual(const DataType& type,
                                     const ClassTypeInfo* cls) {
  if (!NamesClassTypeParam(type, cls)) return {};
  const DataType* actual = SpecializationTypeActual(cls, type.type_name);
  return {.type = actual,
          .from_header =
              actual == TypeParamActual(nullptr, cls->decl, type.type_name)};
}

static const DataType* PropertyWrittenType(const ClassMember* member,
                                           const ClassTypeInfo* declaring) {
  const DataType& type = member->data_type;
  if (!NamesClassTypeParam(type, declaring)) return &type;
  return SpecializationTypeActual(declaring, type.type_name);
}

const ModuleItem* PropertyNamedTypedef(const ClassMember* member,
                                       const ClassTypeInfo* declaring,
                                       SimContext& ctx) {
  if (!member->unpacked_dims.empty()) return nullptr;
  return TypedefItemSeenFrom(*PropertyWrittenType(member, declaring), declaring,
                             ctx);
}

const ModuleItem* PropertyTypedefItem(const ClassMember* member,
                                      const ClassTypeInfo* declaring,
                                      SimContext& ctx) {
  const ModuleItem* item = PropertyNamedTypedef(member, declaring, ctx);
  if (item == nullptr || item->unpacked_dims.empty()) return nullptr;
  return item;
}

std::vector<Expr*> PropertyUnpackedDims(const ClassMember* member,
                                        const ClassTypeInfo* declaring,
                                        SimContext& ctx) {
  std::vector<Expr*> dims = member->unpacked_dims;
  for (ScopedTypedef at =
           TypedefSeenFrom(*PropertyWrittenType(member, declaring),
                           TypeScopeOf(declaring), ctx);
       at.item != nullptr;
       at = TypedefSeenFrom(at.item->typedef_type, at.scope, ctx)) {
    dims.insert(dims.end(), at.item->unpacked_dims.begin(),
                at.item->unpacked_dims.end());
  }
  return dims;
}

const DataType* ArrayTypedefElement(const DataType& type,
                                    const ClassTypeInfo* from,
                                    SimContext& ctx) {
  const DataType* element = nullptr;
  for (ScopedTypedef at = TypedefSeenFrom(type, TypeScopeOf(from), ctx);
       at.item != nullptr;
       at = TypedefSeenFrom(at.item->typedef_type, at.scope, ctx)) {
    if (!at.item->unpacked_dims.empty()) element = &at.item->typedef_type;
  }
  return element;
}

const Stmt* DeclShapedByTypedef(const Stmt* stmt, SimContext& ctx,
                                Arena& arena) {
  const DataType& type = stmt->var_decl_type;
  if (type.kind != DataTypeKind::kNamed) return stmt;
  auto& shaped_decls = ctx.ClassTypedefShapedDecls();
  if (!stmt->var_unpacked_dims.empty()) {
    auto reshaped = shaped_decls.find(stmt);
    return reshaped == shaped_decls.end() ? stmt : reshaped->second;
  }
  auto [it, fresh] = shaped_decls.try_emplace(stmt, stmt);
  if (!fresh) return it->second;
  const ClassTypeInfo* from = type.scope_name.empty()
                                  ? ctx.CurrentMethodClass()
                                  : ctx.FindClassType(type.scope_name);
  const ModuleItem* item = TypedefItemSeenFrom(type, from, ctx);
  if (item == nullptr || item->unpacked_dims.empty()) return stmt;
  auto* shaped = arena.Create<Stmt>(*stmt);
  shaped->var_decl_type = item->typedef_type;
  shaped->var_decl_type.is_const = type.is_const;
  shaped->var_unpacked_dims = item->unpacked_dims;
  it->second = shaped;
  return shaped;
}

const ClassMember* OwnPropertyDecl(const ClassTypeInfo* type,
                                   std::string_view name) {
  for (const auto* member : type->decl->members) {
    if (member->kind == ClassMemberKind::kProperty && member->name == name)
      return member;
  }
  for (const auto* member : type->port_param_members) {
    if (member->name == name) return member;
  }
  return nullptr;
}

bool IsHeldByClass(const ClassMember* member) {
  return member->is_static || member->is_param;
}

static bool DimNamesTypeParam(const Expr* dim, const ClassDecl* decl) {
  return dim != nullptr && dim->kind == ExprKind::kIdentifier &&
         decl != nullptr && decl->type_param_names.count(dim->text) != 0;
}

size_t LeadingAssocDims(std::span<const Expr* const> dims,
                        const ClassTypeInfo* declaring, SimContext& ctx) {
  const ClassDecl* decl = declaring == nullptr ? nullptr : declaring->decl;
  ctx.PushMethodClass(declaring == nullptr ? ctx.CurrentMethodClass()
                                           : declaring);
  const auto kOther = std::ranges::find_if_not(dims, [&](const Expr* dim) {
    return IsAssocIndexDim(dim, ctx) || DimNamesTypeParam(dim, decl);
  });
  ctx.PopMethodClass();
  return static_cast<size_t>(kOther - dims.begin());
}

namespace {

bool DeclaresAssocProperty(const ClassMember* member,
                           const ClassTypeInfo* declaring, SimContext& ctx) {
  return LeadingAssocDims(PropertyUnpackedDims(member, declaring, ctx),
                          declaring, ctx) > 0;
}

const ClassMember* FindAssocPropertyDecl(const ClassTypeInfo* type,
                                         std::string_view name, SimContext& ctx,
                                         const ClassTypeInfo*& declaring) {
  for (const auto* t = type; t != nullptr; t = t->parent) {
    if (t->decl == nullptr) continue;
    const ClassMember* member = OwnPropertyDecl(t, name);
    if (member == nullptr) continue;
    if (!DeclaresAssocProperty(member, t, ctx)) return nullptr;
    declaring = t;
    return member;
  }
  return nullptr;
}

DataType ResolveNamedType(const DataType& type) {
  if (type.kind != DataTypeKind::kImplicit || type.type_ref_expr == nullptr ||
      type.type_ref_expr->kind != ExprKind::kIdentifier) {
    return type;
  }
  return TypeNameToDataType(type.type_ref_expr->text);
}

DataType BoundIndexType(std::string_view parameter, const ClassDecl* decl,
                        const ClassObject* obj) {
  DataType index_type =
      ResolveNamedType(*TypeParamActual(obj, decl, parameter));
  if (index_type.kind == DataTypeKind::kImplicit)
    index_type = TypeNameToDataType("int");
  return index_type;
}

void ShapePropertyIndex(AssocArrayObject* aa, const ClassMember* member,
                        const ClassTypeInfo* declaring, const ClassObject* obj,
                        SimContext& ctx) {
  const Expr* dim = PropertyUnpackedDims(member, declaring, ctx)[0];
  const bool kIsBound = DimNamesTypeParam(dim, declaring->decl);
  ctx.PushMethodClass(kIsBound ? ctx.CurrentMethodClass() : declaring);
  const DataType kType = kIsBound
                             ? BoundIndexType(dim->text, declaring->decl, obj)
                             : AssocIndexType(dim, ctx);
  const AssocArraySpec kSpec =
      kIsBound ? AssocIndexSpecOfType(kType, aa->is_4state, ctx)
               : AssocIndexSpec(dim, aa->is_4state, ctx);
  aa->is_string_key = IndexTypeIsString(kType, ctx);
  aa->is_wildcard = kSpec.is_wildcard;
  aa->index_width = kSpec.index_width;
  aa->is_index_signed = kSpec.is_index_signed;
  aa->index_class = kSpec.index_class;
  aa->index_type_name = kSpec.index_type_name;
  ctx.PopMethodClass();
}

void ApplyAssocShape(AssocArrayObject* aa, const AssocArrayObject& shape) {
  aa->elements_are_queues = shape.elements_are_queues;
  aa->element_queue_handles =
      shape.elements_are_queues && !aa->elem_class.empty();
  aa->nested_queue_levels = shape.nested_queue_levels;
  aa->element_dynamic_levels = shape.element_dynamic_levels;
  aa->element_array_size = shape.element_array_size;
  aa->element_array_lo = shape.element_array_lo;
  aa->element_array_descending = shape.element_array_descending;
  aa->element_inner_dims = shape.element_inner_dims;
  aa->element_assoc = shape.element_assoc;
}

void ShapePropertyElements(AssocArrayObject* aa, const ClassMember& member,
                           const DataType& type, const StructTypeInfo* layout,
                           SimContext& ctx) {
  if (DeclaredTypeIsReal(type, ctx))
    aa->elem_width = DeclaredTypeWidth(type, ctx);
  RecordAssocElementType(aa,
                         member.is_param ? AssocConstantKindOf(type, ctx)
                                         : AssocElementKindOf(type, ctx),
                         layout);
  ShapePackedElements(&type, aa, ctx, ctx.GetArena());
  if (aa->element_assoc == nullptr) return;
  auto* inner = ctx.GetArena().Create<AssocArrayObject>(*aa->element_assoc);
  ShareAssocElementType(inner, *aa);
  aa->element_assoc = inner;
}

AssocArrayObject* MakeAssocProperty(const ClassTypeInfo* declaring,
                                    const ClassMember* member,
                                    const ClassObject* obj, SimContext& ctx) {
  const auto* found = declaring->FindProperty(member->name);
  const DataType* bound = nullptr;
  if (obj != nullptr) {
    bound = obj->BoundPropertyType(found);
    found = obj->BoundProperty(found);
  }
  const auto& prop = *found;
  uint32_t elem_width = prop.width;
  auto* aa = ctx.GetArena().Create<AssocArrayObject>();
  aa->elem_width = elem_width;
  aa->is_4state = prop.is_4state;
  aa->is_signed = prop.is_signed;
  ShapePropertyIndex(aa, member, declaring, obj, ctx);
  aa->static_owner = obj == nullptr ? declaring : nullptr;
  aa->elem_class = PropertyClassName(obj, declaring, member->name, ctx);
  if (prop.assoc_shape != nullptr) ApplyAssocShape(aa, *prop.assoc_shape);
  ctx.PushMethodClass(declaring);
  const DataType* written = &member->data_type;
  if (bound != nullptr) {
    written = bound;
    ShapePropertyElements(aa, *member, *bound, DeclaredTypeLayout(*bound, ctx),
                          ctx);
  } else {
    ShapePropertyElements(aa, *member,
                          ClassDeclaredType(member->data_type, declaring, ctx),
                          ctx.FindStructType(prop.type_name), ctx);
  }
  if (aa->element_array_size > 0)
    aa->element_subject = ClassElementSubject(*written, declaring, elem_width,
                                              prop.is_signed, ctx);
  ctx.PopMethodClass();
  return aa;
}

AssocArrayObject* ResolveOn(ClassObject* obj, const ClassTypeInfo* from,
                            std::string_view name, SimContext& ctx,
                            ClassObject** owner) {
  const ClassTypeInfo* declaring = nullptr;
  const ClassMember* member = FindAssocPropertyDecl(from, name, ctx, declaring);
  if (member == nullptr) return nullptr;
  if (IsHeldByClass(member)) {
    auto& slot = declaring->static_assoc_properties[std::string(name)];
    if (slot == nullptr)
      slot = MakeAssocProperty(declaring, member, nullptr, ctx);
    return slot;
  }
  if (obj == nullptr) return nullptr;
  auto& slot = obj->assoc_properties[obj->SlotName(name, declaring)];
  if (slot == nullptr) slot = MakeAssocProperty(declaring, member, obj, ctx);
  if (owner != nullptr) *owner = obj;
  return slot;
}

AssocArrayObject* ScopeResolvedAssocProperty(const Expr* base,
                                             SimContext& ctx) {
  if (auto* aa = ctx.FindAssocArray(PackageQueueKey(base))) return aa;
  std::string_view member;
  const ClassTypeInfo* cls = ScopeResolvedClass(base, ctx, member);
  if (cls == nullptr) return nullptr;
  return ResolveOn(nullptr, cls, member, ctx, nullptr);
}

}  // namespace

bool IsAssocPropertyDecl(const ClassMember* member,
                         const ClassTypeInfo* declaring, SimContext& ctx) {
  return DeclaresAssocProperty(member, declaring, ctx);
}

bool InitStaticClassAssocProperty(const ClassTypeInfo* info,
                                  std::string_view name, const Expr* init,
                                  SimContext& ctx) {
  const ClassTypeInfo* declaring = nullptr;
  const ClassMember* member = FindAssocPropertyDecl(info, name, ctx, declaring);
  if (member == nullptr) return false;
  AssocArrayObject* slot = MakeAssocProperty(info, member, nullptr, ctx);
  info->static_assoc_properties[std::string(name)] = slot;
  InitAssocFromDeclInit(init, slot, ctx, ctx.GetArena());
  return true;
}

AssocArrayObject* ClassAssocProperty(ClassObject* obj,
                                     const ClassTypeInfo* from,
                                     std::string_view name, SimContext& ctx) {
  return ResolveOn(obj, from, name, ctx, nullptr);
}

AssocArrayObject* FindAssocArrayOfName(std::string_view name, SimContext& ctx,
                                       ClassObject** owner) {
  if (owner != nullptr) *owner = nullptr;
  if (auto* aa = ctx.FindAssocArray(name)) return aa;
  ClassObject* self = ctx.CurrentThis();
  const ClassTypeInfo* from = ctx.CurrentMethodClass();
  if (from == nullptr && self != nullptr) from = self->type;
  if (from == nullptr) return nullptr;
  if (ctx.FindLocalVariable(name) != nullptr ||
      ctx.FindQueue(name) != nullptr || ctx.FindArrayInfo(name) != nullptr) {
    return nullptr;
  }
  return ResolveOn(self, from, name, ctx, owner);
}

static AssocArrayObject* CallResultAssoc(const Expr* base, SimContext& ctx,
                                         Arena& arena) {
  std::optional<ReturnedAggregate> returned =
      ArrayOfCallResult(base, ctx, arena);
  if (!returned || returned->assoc == nullptr) return nullptr;
  return arena.Create<AssocArrayObject>(*returned->assoc);
}

static AssocArrayObject* SelectOrCallResultAssoc(const Expr* base,
                                                 SimContext& ctx, Arena& arena,
                                                 ClassObject** owner) {
  if (base->kind == ExprKind::kSelect)
    return ElementAssocOfSelect(base, ctx, arena, false, owner);
  return CallResultAssoc(base, ctx, arena);
}

AssocArrayObject* FindAssocArrayOfBase(const Expr* base, SimContext& ctx,
                                       Arena& arena, ClassObject** owner) {
  if (owner != nullptr) *owner = nullptr;
  if (base->kind == ExprKind::kIdentifier)
    return FindAssocArrayOfName(base->text, ctx, owner);
  if (AssocArrayObject* result =
          SelectOrCallResultAssoc(base, ctx, arena, owner))
    return result;
  if (base->kind != ExprKind::kMemberAccess) return nullptr;
  if (base->is_scope_resolution) return ScopeResolvedAssocProperty(base, ctx);
  if (AssocArrayObject* member =
          ResolveStructAssocMember(base, ctx, arena, false))
    return member;
  ClassObject* obj = HandleSideObject(base->lhs, ctx, arena);
  if (obj != nullptr)
    return ResolveOn(obj, ClassSearchedThrough(base, *obj, ctx),
                     base->rhs->text, ctx, owner);
  if (AssocArrayObject* aa =
          ctx.FindAssocArray(InstanceMemberKey(base, ctx, arena)))
    return aa;
  return ResolveOn(nullptr, DeclaredClassOfHandle(base->lhs, ctx),
                   base->rhs->text, ctx, owner);
}

AssocArrayObject* FindWrittenAssocArrayOfBase(const Expr* base, SimContext& ctx,
                                              Arena& arena,
                                              ClassObject** owner) {
  if (AssocArrayObject* member =
          ResolveStructAssocMember(base, ctx, arena, true)) {
    if (owner != nullptr) *owner = nullptr;
    return member;
  }
  return FindAssocArrayOfBase(base, ctx, arena, owner);
}

void AnnounceAssocChange(const AssocTarget& target, SimContext& ctx) {
  if (target.owner != nullptr) {
    ctx.NotifyClassHandleWatchers(target.owner->handle);
    return;
  }
  if (target.array->static_owner != nullptr) {
    target.array->static_owner->NotifyStaticWatchers();
    return;
  }
  const Expr* base = target.base;
  while (base->kind == ExprKind::kSelect) base = base->base;
  NotifyOwningVar(ctx, base->kind == ExprKind::kIdentifier
                           ? DeclaredKindsKey(base)
                           : HierarchicalReferenceName(base));
}

void ReplaceAssocContents(const AssocTarget& target,
                          const AssocArrayObject& source, SimContext& ctx) {
  target.array->int_data = source.int_data;
  target.array->str_data = source.str_data;
  AnnounceAssocChange(target, ctx);
}

void TypeForeachIterVar(std::string_view iter_name, const Variable* iter_var,
                        const AssocArrayObject* aa, SimContext& ctx) {
  if (aa == nullptr) return;
  if (!aa->index_class.empty())
    ctx.SetVariableClassType(iter_name, aa->index_class);
  if (!aa->index_type_name.empty() &&
      ctx.FindEnumType(aa->index_type_name) != nullptr)
    ctx.SetStorageEnumType(iter_var, aa->index_type_name);
}

}  // namespace delta
