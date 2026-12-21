#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_scope_types.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/evaluation.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/unit_scopes.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_data_structs.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_user.h"

namespace delta {

static uint32_t BoundTypeParamWidth(std::string_view name, SimContext& ctx) {
  const ClassObject* self = ctx.CurrentThis();
  if (self == nullptr) return ScopedTypeParamWidth(name, ctx);
  if (self->type == nullptr || self->type->decl == nullptr) return 0;
  const ClassDecl* decl = self->type->decl;
  std::string_view pname = TypeParamNamedBy(decl, name);
  if (pname.empty()) {
    const DataType* outer = EnclosingTypeActual(ctx.CurrentMethodClass(), name);
    return outer != nullptr ? DeclaredTypeWidth(*outer, ctx) : 0;
  }
  const DataType* actual = TypeParamActual(self, decl, pname);
  return actual != nullptr ? DeclaredTypeWidth(*actual, ctx) : 0;
}

static uint64_t FixedArrayBits(const Expr* arg, SimContext& ctx, Arena& arena) {
  size_t depth = 0;
  while (arg->kind == ExprKind::kSelect && arg->base != nullptr &&
         arg->index_end == nullptr) {
    arg = arg->base;
    ++depth;
  }
  std::string name = ArrayArgPath(arg, ctx, arena);
  if (name.empty()) return 0;
  const ArrayInfo* info = ctx.FindArrayInfo(name);
  if (info == nullptr || info->is_dynamic || info->is_queue ||
      info->elem_type_kind == DataTypeKind::kString) {
    return 0;
  }
  std::vector<uint32_t> dims = info->dim_sizes;
  if (dims.empty()) dims.push_back(info->size);
  if (depth >= dims.size()) return 0;
  uint64_t count = 1;
  for (size_t d = depth; d < dims.size(); ++d) count *= dims[d];
  return count * info->elem_width;
}

static std::string ScopedTypeName(const Expr* arg) {
  if (arg->kind == ExprKind::kIdentifier) return std::string(arg->text);
  if (arg->kind != ExprKind::kMemberAccess || !arg->is_scope_resolution ||
      arg->lhs == nullptr || arg->rhs == nullptr ||
      arg->rhs->kind != ExprKind::kIdentifier)
    return {};
  std::string scope = ScopedTypeName(arg->lhs);
  if (scope.empty()) return {};
  return scope + "::" + std::string(arg->rhs->text);
}

static const ModuleItem* OwnTypedefItem(const ClassDecl& decl,
                                        std::string_view name) {
  for (const ClassMember* m : decl.members) {
    if (m->kind == ClassMemberKind::kTypedef && m->name == name)
      return m->typedef_item;
  }
  return nullptr;
}

static std::string ScopedElementKey(const std::string& key,
                                    const DataType& elem) {
  const size_t kCut = key.rfind("::");
  if (elem.scope_name.empty() && kCut == std::string::npos)
    return std::string(elem.type_name);
  std::string scope = elem.scope_name.empty() ? key.substr(0, kCut)
                                              : std::string(elem.scope_name);
  return scope + "::" + std::string(elem.type_name);
}

struct NamedTypedef {
  std::string key;
  const ModuleItem* item = nullptr;
};

static std::string RunningUnitKey(const std::string& name, SimContext& ctx) {
  return UnitScopes::ScopeName(ctx.Units().UnitOf(ctx.ActiveInstancePrefix())) +
         "::" + name;
}

static NamedTypedef TypedefSeenAs(std::string key, SimContext& ctx) {
  std::string in_unit = RunningUnitKey(key, ctx);
  const ModuleItem* item = ctx.FindTypedefItem(key);
  if (item == nullptr) {
    key = ctx.FindImportedTypeName(key);
    item = ctx.FindTypedefItem(key);
  } else if (item == ctx.FindTypedefItem(in_unit)) {
    key = std::move(in_unit);
  }
  return {.key = std::move(key), .item = item};
}

static std::string ScopeOfKey(const std::string& key) {
  const size_t kCut = key.rfind("::");
  return kCut == std::string::npos ? std::string() : key.substr(0, kCut);
}

template <typename Reading>
static auto ReadWhereDeclared(const NamedTypedef& type, SimContext& ctx,
                              const Reading& read) {
  const std::string kScope = ScopeOfKey(type.key);
  std::vector<Scope> running = ctx.SwapScopeStack({});
  ctx.PushScope(kScope);
  auto value = read();
  ctx.SwapScopeStack(std::move(running));
  return value;
}

static DataType ElementOf(const NamedTypedef& type, SimContext& ctx,
                          Arena& arena) {
  DataType elem = type.item->typedef_type;
  if (elem.kind == DataTypeKind::kNamed && TypeChainKey(elem) == type.key) {
    const NamedTypedef kOuter =
        TypedefSeenAs(RunningUnitKey(type.key, ctx), ctx);
    elem.scope_name = *arena.Create<std::string>(ScopeOfKey(kOuter.key));
  }
  return elem;
}

static bool NamesATypeAlone(const DataType& type) {
  return type.kind == DataTypeKind::kNamed && type.packed_dim_left == nullptr;
}

static NamedTypedef TypedefNamedBy(const NamedTypedef& type, SimContext& ctx,
                                   Arena& arena) {
  const DataType kElem = ElementOf(type, ctx, arena);
  if (!NamesATypeAlone(kElem)) return {};
  return TypedefSeenAs(ScopedElementKey(type.key, kElem), ctx);
}

struct TypedefChain {
  uint64_t count = 1;
  NamedTypedef last;
};

static TypedefChain FollowTypedefs(const std::string& name, SimContext& ctx,
                                   Arena& arena) {
  TypedefChain chain;
  NamedTypedef next = TypedefSeenAs(name, ctx);
  for (size_t hop = 0;
       next.item != nullptr && hop <= ctx.TypeDeclarationCount(); ++hop) {
    chain.last = std::move(next);
    chain.count = ReadWhereDeclared(chain.last, ctx, [&] {
      return UnpackedDimsTimes(chain.count, chain.last.item->unpacked_dims, ctx,
                               arena);
    });
    next = TypedefNamedBy(chain.last, ctx, arena);
  }
  return chain;
}

static uint32_t TypedefElementWidth(const NamedTypedef& type, SimContext& ctx,
                                    Arena& arena) {
  const bool kInPackage =
      !ScopeOfKey(type.key).empty() && !UnitScopes::IsUnitScope(type.key);
  if (kInPackage) return ctx.FindTypeWidth(type.key);
  const DataType kElem = ElementOf(type, ctx, arena);
  const uint32_t kWidth = ReadWhereDeclared(
      type, ctx, [&] { return DeclaredTypeWidth(kElem, ctx); });
  return kWidth > 0 ? kWidth : ctx.FindTypeWidth(type.key);
}

static uint64_t TypedefBits(std::string_view name, SimContext& ctx,
                            Arena& arena) {
  if (uint32_t bits = TypeKeywordBits(name); bits > 0) return bits;
  const TypedefChain kChain = FollowTypedefs(std::string(name), ctx, arena);
  if (kChain.last.item == nullptr) return ctx.FindTypeWidth(name);
  return kChain.count * TypedefElementWidth(kChain.last, ctx, arena);
}

static std::string NameSeenFromClass(const ClassTypeInfo& cls,
                                     std::string_view name) {
  return cls.package.empty()
             ? std::string(name)
             : std::string(cls.package) + "::" + std::string(name);
}

struct ClassTypedefLink {
  const ModuleItem* item = nullptr;
  const ClassTypeInfo* owner = nullptr;
};

static ClassTypedefLink ClassTypedefNamed(std::string_view name,
                                          const ClassTypeInfo* from) {
  for (const ClassTypeInfo* scope = from; scope != nullptr;
       scope = scope->enclosing) {
    for (const ClassTypeInfo* c = scope; c != nullptr; c = c->parent) {
      if (c->decl->type_param_names.count(name) != 0)
        return {.item = nullptr, .owner = c};
      if (const ModuleItem* item = OwnTypedefItem(*c->decl, name))
        return {.item = item, .owner = c};
    }
  }
  return {};
}

static uint64_t RunningClassTypedefBits(std::string_view name, SimContext& ctx,
                                        Arena& arena) {
  ClassTypedefLink link = ClassTypedefNamed(name, ctx.CurrentMethodClass());
  if (link.item == nullptr) return 0;
  const uint64_t kWidth = MethodClassTypedefWidth(name, ctx);
  uint64_t count = 1;
  while (link.item != nullptr) {
    count = UnpackedDimsTimes(count, link.item->unpacked_dims, ctx, arena);
    const DataType& elem = link.item->typedef_type;
    if (!NamesATypeAlone(elem)) break;
    const ClassTypeInfo& declaring = *link.owner;
    link = elem.scope_name.empty()
               ? ClassTypedefNamed(elem.type_name, link.owner)
               : ClassTypedefLink{};
    if (link.item != nullptr || link.owner != nullptr) continue;
    if (elem.scope_name.empty())
      return count * TypedefBits(NameSeenFromClass(declaring, elem.type_name),
                                 ctx, arena);
    count *= FollowTypedefs(TypeChainKey(elem), ctx, arena).count;
  }
  return kWidth * count;
}

static uint64_t BareTypeNameBits(std::string_view name, SimContext& ctx,
                                 Arena& arena) {
  uint64_t tw = RunningClassTypedefBits(name, ctx, arena);
  if (tw == 0) tw = BoundTypeParamWidth(name, ctx);
  if (tw == 0) tw = MethodClassTypedefWidth(name, ctx);
  return tw > 0 ? tw : TypedefBits(name, ctx, arena);
}

static uint64_t BlockTypedefBits(const ModuleItem& item, SimContext& ctx,
                                 Arena& arena) {
  const DataType& elem = item.typedef_type;
  uint64_t bits = 0;
  if (NamesATypeAlone(elem) && elem.scope_name.empty())
    bits = BareTypeNameBits(elem.type_name, ctx, arena);
  if (bits == 0) bits = DeclaredTypeWidth(elem, ctx);
  return UnpackedDimsTimes(bits, item.unpacked_dims, ctx, arena);
}

static uint64_t NamedTypeBits(const Expr* arg, SimContext& ctx, Arena& arena) {
  if (arg->kind == ExprKind::kIdentifier)
    return BareTypeNameBits(arg->text, ctx, arena);
  if (arg->kind != ExprKind::kMemberAccess || !arg->is_scope_resolution)
    return 0;
  if (uint32_t tw = SpecializationTypeParamWidth(arg, ctx, arena); tw > 0)
    return tw;
  return TypedefBits(ScopedTypeName(arg), ctx, arena);
}

static uint64_t ClassArrayBits(const ClassArrayRef& ref) {
  uint64_t count = ref.size;
  const std::vector<uint32_t>& sizes = ref.prop->dim_sizes;
  for (size_t d = ref.dim + 1; d < sizes.size(); ++d) count *= sizes[d];
  return count * ref.prop->width;
}

static uint64_t UnreadClassArrayBits(const Expr* arg, SimContext& ctx) {
  if (arg->kind != ExprKind::kMemberAccess) return 0;
  const ClassTypeInfo* cls = DeclaredClassOfHandle(arg->lhs, ctx);
  if (cls == nullptr) return 0;
  const ClassTypeInfo::PropertyInfo* prop =
      FindClassArrayProperty(cls, arg->rhs->text);
  if (prop == nullptr) return 0;
  return ClassArrayBits(ClassArrayOfObject(nullptr, cls, prop));
}

static std::optional<uint64_t> ClassArrayPropertyBits(const Expr* arg,
                                                      SimContext& ctx,
                                                      Arena& arena) {
  ClassArrayRef ref;
  if (ResolveClassArray(arg, ctx, arena, ref)) return ClassArrayBits(ref);
  if (uint64_t bits = UnreadClassArrayBits(arg, ctx); bits > 0) return bits;
  return std::nullopt;
}

static uint64_t UserSystemFunctionBits(const Expr* arg) {
  if (arg->kind != ExprKind::kSystemCall) return 0;
  VpiContext& vpi = GetGlobalVpiContext();
  const s_vpi_systf_data* data =
      vpi.ResolveSystf(std::string(arg->callee).c_str());
  if (data == nullptr || data->type != vpiSysFunc) return 0;
  const int kBits = vpi.SystfResultSizeBits(*data);
  return static_cast<uint64_t>(kBits > 0 ? kBits : kVpiDefaultSizedFuncBits);
}

Logic4Vec EvalBits(const Expr* expr, SimContext& ctx, Arena& arena) {
  if (expr->args.empty()) return MakeLogic4VecVal(arena, 32, 0);

  const Expr* arg = expr->args[0];
  if (arg->kind == ExprKind::kTypeRef && arg->type_value == nullptr)
    arg = arg->lhs;
  if (arg->type_value != nullptr) {
    return MakeLogic4VecVal(arena, 32,
                            DeclaredTypeWidth(*arg->type_value, ctx));
  }
  const auto& local_types = ctx.BlockTypeNameOperands();
  if (auto local = local_types.find(arg); local != local_types.end()) {
    return MakeLogic4VecVal(arena, 32,
                            BlockTypedefBits(*local->second, ctx, arena));
  }
  if (uint64_t bits = FixedArrayBits(arg, ctx, arena); bits > 0) {
    return MakeLogic4VecVal(arena, 32, bits);
  }
  if (uint64_t tw = NamedTypeBits(arg, ctx, arena); tw > 0) {
    return MakeLogic4VecVal(arena, 32, tw);
  }
  if (arg->kind == ExprKind::kCall) {
    SubroutineTarget target = FindSubroutineTarget(arg, ctx, arena);
    if (target.func != nullptr) {
      return MakeLogic4VecVal(arena, 32,
                              DeclaredTypeWidth(target.func->return_type, ctx));
    }
  }
  if (uint64_t bits = UserSystemFunctionBits(arg); bits > 0) {
    return MakeLogic4VecVal(arena, 32, bits);
  }
  if (std::string name = ArrayArgPath(arg, ctx, arena); !name.empty()) {
    if (auto* q = ctx.FindQueue(name)) {
      uint64_t bits = static_cast<uint64_t>(q->elements.size()) * q->elem_width;
      return MakeLogic4VecVal(arena, 32, bits);
    }
  }
  if (std::optional<uint64_t> bits = ClassArrayPropertyBits(arg, ctx, arena)) {
    return MakeLogic4VecVal(arena, 32, *bits);
  }
  auto val = EvalExpr(arg, ctx, arena);
  return MakeLogic4VecVal(arena, 32, val.width);
}

}  // namespace delta
