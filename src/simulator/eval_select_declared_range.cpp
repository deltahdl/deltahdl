#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_hier.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct DeclaredMember {
  const ClassMember* member = nullptr;
  const ClassTypeInfo* owner = nullptr;
};

struct ClassTypeStep {
  const DataType* type = nullptr;
  const ClassTypeInfo* cls = nullptr;
  bool unpacked = false;
};

}  // namespace

static DeclaredMember FindDeclaredMember(const ClassTypeInfo* type,
                                         std::string_view name) {
  for (const ClassTypeInfo* c = type; c != nullptr; c = c->parent) {
    if (c->decl == nullptr) continue;
    for (const ClassMember* m : c->decl->members) {
      if (m->kind == ClassMemberKind::kProperty && m->name == name)
        return {.member = m, .owner = c};
    }
  }
  return {};
}

static std::optional<PackedRange> DeclaredTypeRange(const DataType& dt,
                                                    uint32_t width,
                                                    SimContext& ctx,
                                                    Arena& arena) {
  if (dt.packed_dim_left == nullptr || dt.packed_dim_right == nullptr ||
      !dt.extra_packed_dims.empty())
    return std::nullopt;
  PackedRange range{
      SelectBoundValue(EvalExpr(dt.packed_dim_left, ctx, arena)),
      SelectBoundValue(EvalExpr(dt.packed_dim_right, ctx, arena))};
  if (range.HighIndex() - range.LowIndex() + 1 != width) return std::nullopt;
  return range;
}

static ClassTypeStep ClassNamedTypeStep(const DataType& type,
                                        const ClassTypeInfo* cls,
                                        SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed) return {};
  ClassTypeActual actual = ClassTypeParamActual(type, cls);
  if (actual.type != nullptr)
    return {.type = actual.type,
            .cls = actual.from_header ? cls : nullptr,
            .unpacked = false};
  const ModuleItem* item = TypedefItemSeenFrom(type, cls, ctx);
  if (item == nullptr) return {};
  return {.type = &item->typedef_type,
          .cls = type.scope_name.empty() ? cls : nullptr,
          .unpacked = !item->unpacked_dims.empty()};
}

static const DataType* FollowClassType(ClassTypeStep at, bool stop_at_unpacked,
                                       SimContext& ctx) {
  const DataType* followed = at.type;
  while (at.type != nullptr && !(stop_at_unpacked && at.unpacked)) {
    followed = at.type;
    if (at.type->packed_dim_left != nullptr) break;
    at = ClassNamedTypeStep(*at.type, at.cls, ctx);
  }
  return followed;
}

const DataType& ClassDeclaredType(const DataType& type,
                                  const ClassTypeInfo* cls, SimContext& ctx) {
  return *FollowClassType({.type = &type, .cls = cls, .unpacked = false}, true,
                          ctx);
}

std::optional<PackedRange> PropertyDeclaredRange(const ClassTypeInfo* type,
                                                 std::string_view field,
                                                 uint32_t width,
                                                 SimContext& ctx,
                                                 Arena& arena) {
  DeclaredMember found = FindDeclaredMember(type, field);
  if (found.member == nullptr) return std::nullopt;
  ctx.PushMethodClass(found.owner);
  std::optional<PackedRange> range = DeclaredTypeRange(
      ClassDeclaredType(found.member->data_type, found.owner, ctx), width, ctx,
      arena);
  ctx.PopMethodClass();
  return range;
}

namespace {

struct ClassNameDecl {
  const DataType* type = nullptr;
  size_t unpacked = 0;
  const ClassTypeInfo* owner = nullptr;
  const ClassMember* member = nullptr;
};

}  // namespace

static ClassNameDecl HeaderParamDeclOf(const ClassTypeInfo* type,
                                       std::string_view name) {
  const ClassDecl& decl = *type->decl;
  for (size_t i = 0; i < decl.params.size(); ++i) {
    if (decl.params[i].first != name) continue;
    auto dims = decl.param_port_unpacked_dims.find(name);
    return {.type = &decl.param_types[i],
            .unpacked = dims == decl.param_port_unpacked_dims.end()
                            ? 0
                            : dims->second.size(),
            .owner = type,
            .member = nullptr};
  }
  return {};
}

static ClassNameDecl ClassNameDeclOf(const ClassTypeInfo* type,
                                     std::string_view name) {
  DeclaredMember found = FindDeclaredMember(type, name);
  if (found.member != nullptr) {
    return {.type = &found.member->data_type,
            .unpacked = found.member->unpacked_dims.size(),
            .owner = found.owner,
            .member = found.member};
  }
  return HeaderParamDeclOf(type, name);
}

const DataType* ClassNameType(const ClassTypeInfo* type,
                              std::string_view name) {
  return ClassNameDeclOf(type, name).type;
}

const DataType* ClassPropertyTypeOfRoot(const Expr* root, SimContext& ctx) {
  FieldTarget target = root->kind == ExprKind::kMemberAccess
                           ? ResolveFieldTarget(root, ctx)
                           : ResolveBarePropertyTarget(root->text, ctx);
  return target.type != nullptr ? ClassNameType(target.type, target.field)
                                : nullptr;
}

static std::vector<std::pair<Expr*, Expr*>> PackedDimsOf(const DataType& dt) {
  std::vector<std::pair<Expr*, Expr*>> dims;
  if (dt.packed_dim_left != nullptr)
    dims.emplace_back(dt.packed_dim_left, dt.packed_dim_right);
  dims.insert(dims.end(), dt.extra_packed_dims.begin(),
              dt.extra_packed_dims.end());
  return dims;
}

static std::vector<std::pair<Expr*, Expr*>> ClassPackedDims(
    const DataType& type, const ClassTypeInfo* cls, SimContext& ctx) {
  std::vector<std::pair<Expr*, Expr*>> dims;
  for (ClassTypeStep at{.type = &type, .cls = cls, .unpacked = false};
       at.type != nullptr; at = ClassNamedTypeStep(*at.type, at.cls, ctx)) {
    std::vector<std::pair<Expr*, Expr*>> own = PackedDimsOf(*at.type);
    dims.insert(dims.end(), own.begin(), own.end());
  }
  return dims;
}

void RecordClassNameRange(const ClassTypeInfo* type, std::string_view name,
                          Variable* v, SimContext& ctx, Arena& arena) {
  ClassNameDecl named = ClassNameDeclOf(type, name);
  ctx.PushMethodClass(named.owner);
  RecordPackedRange(
      FollowClassType(
          {.type = named.type, .cls = named.owner, .unpacked = false}, false,
          ctx),
      v, ctx, arena);
  ctx.PopMethodClass();
}

std::optional<PackedLevel> ClassNameLevel(const ClassTypeInfo* type,
                                          std::string_view name, size_t depth,
                                          uint32_t width, SimContext& ctx) {
  ClassNameDecl named = ClassNameDeclOf(type, name);
  if (named.member != nullptr)
    named.unpacked =
        PropertyUnpackedDims(named.member, named.owner, ctx).size();
  if (named.type == nullptr || depth < named.unpacked) return std::nullopt;
  std::vector<std::pair<Expr*, Expr*>> dims =
      ClassPackedDims(*named.type, named.owner, ctx);
  depth -= named.unpacked;
  if (depth >= dims.size()) return std::nullopt;
  Arena& arena = ctx.GetArena();
  ctx.PushMethodClass(named.owner);
  PackedRange range{SelectBoundValue(EvalExpr(dims[depth].first, ctx, arena)),
                    SelectBoundValue(EvalExpr(dims[depth].second, ctx, arena))};
  ctx.PopMethodClass();
  auto span = static_cast<uint32_t>(range.HighIndex() - range.LowIndex() + 1);
  return PackedLevel{range, width / span};
}

bool ClassNameSelectsSigned(const ClassTypeInfo* type, std::string_view name,
                            size_t depth, SimContext& ctx) {
  ClassNameDecl named = ClassNameDeclOf(type, name);
  if (named.type == nullptr || named.type->kind != DataTypeKind::kNamed)
    return false;
  if (depth + 1 != named.unpacked + PackedDimsOf(*named.type).size())
    return false;
  const ModuleItem* item = TypedefItemSeenFrom(*named.type, type, ctx);
  return DeclaredTypeIsSigned(
      item != nullptr ? item->typedef_type : *named.type, ctx);
}

std::optional<PackedRange> CalledFunctionRange(const Expr* base, uint32_t width,
                                               SimContext& ctx, Arena& arena) {
  if (base->kind != ExprKind::kCall) return std::nullopt;
  const ModuleItem* func = FindSubroutineTarget(base, ctx, arena).func;
  if (func == nullptr) return std::nullopt;
  return DeclaredTypeRange(func->return_type, width, ctx, arena);
}

PackedLevel EvaluatedPackedLevel(const Expr* left, const Expr* right,
                                 uint32_t width, SimContext& ctx,
                                 Arena& arena) {
  PackedRange range{SelectBoundValue(EvalExpr(left, ctx, arena)),
                    SelectBoundValue(EvalExpr(right, ctx, arena))};
  auto span = static_cast<uint32_t>(range.HighIndex() - range.LowIndex() + 1);
  return PackedLevel{range, width / span};
}

std::optional<PackedLevel> CastTypeLevel(const Expr* base, uint32_t width,
                                         SimContext& ctx, Arena& arena) {
  if (base->kind != ExprKind::kCast) return std::nullopt;
  const Expr* ref = base->rhs;
  const DataType* type = ref != nullptr && ref->kind == ExprKind::kTypeRef
                             ? ref->type_value
                             : ctx.FindTypeDeclaration(CastTypeKey(base, ctx));
  if (type == nullptr || type->packed_dim_left == nullptr) return std::nullopt;
  return EvaluatedPackedLevel(type->packed_dim_left, type->packed_dim_right,
                              width, ctx, arena);
}

}  // namespace delta
