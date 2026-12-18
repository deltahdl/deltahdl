#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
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
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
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

static uint64_t ScopedUnpackedCount(const std::string& name, SimContext& ctx,
                                    Arena& arena) {
  uint64_t count = 1;
  std::string key = name;
  const ModuleItem* item = ctx.FindTypedefItem(key);
  while (item != nullptr) {
    count = UnpackedDimsTimes(count, item->unpacked_dims, ctx, arena);
    const DataType& elem = item->typedef_type;
    if (elem.kind != DataTypeKind::kNamed) break;
    key = ScopedElementKey(key, elem);
    item = ctx.FindTypedefItem(key);
  }
  return count;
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
    if (elem.kind != DataTypeKind::kNamed) break;
    link = elem.scope_name.empty()
               ? ClassTypedefNamed(elem.type_name, link.owner)
               : ClassTypedefLink{};
    if (link.item != nullptr || link.owner != nullptr) continue;
    if (elem.scope_name.empty())
      return count * TypedefBits(elem.type_name, ctx, arena);
    count *= ScopedUnpackedCount(TypeChainKey(elem), ctx, arena);
  }
  return kWidth * count;
}

static uint64_t NamedTypeBits(const Expr* arg, SimContext& ctx, Arena& arena) {
  if (arg->kind == ExprKind::kIdentifier) {
    uint64_t tw = RunningClassTypedefBits(arg->text, ctx, arena);
    if (tw == 0) tw = BoundTypeParamWidth(arg->text, ctx);
    if (tw == 0) tw = MethodClassTypedefWidth(arg->text, ctx);
    return tw > 0 ? tw : TypedefBits(arg->text, ctx, arena);
  }
  if (arg->kind != ExprKind::kMemberAccess || !arg->is_scope_resolution)
    return 0;
  if (uint32_t tw = SpecializationTypeParamWidth(arg, ctx, arena); tw > 0)
    return tw;
  std::string name = ScopedTypeName(arg);
  return ctx.FindTypeWidth(name) * ScopedUnpackedCount(name, ctx, arena);
}

static uint64_t ClassArrayBits(const ClassArrayRef& ref) {
  uint64_t count = ref.size;
  const std::vector<uint32_t>& sizes = ref.prop->dim_sizes;
  for (size_t d = ref.dim + 1; d < sizes.size(); ++d) count *= sizes[d];
  return count * ref.prop->width;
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
                            TypedefItemBits(*local->second, ctx, arena));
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
  ClassArrayRef ref;
  if (ResolveClassArray(arg, ctx, arena, ref)) {
    return MakeLogic4VecVal(arena, 32, ClassArrayBits(ref));
  }
  auto val = EvalExpr(arg, ctx, arena);
  return MakeLogic4VecVal(arena, 32, val.width);
}

}  // namespace delta
