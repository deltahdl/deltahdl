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
#include "simulator/eval_callee_declaration.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_hier.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/pattern_type_key.h"
#include "simulator/select_width.h"
#include "simulator/sim_context.h"
#include "simulator/staged_packed_dims.h"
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
  TypeScope scope;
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
                                        const TypeScope& scope,
                                        SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed) return {};
  ClassTypeActual actual = ClassTypeParamActual(type, scope.cls);
  if (actual.type != nullptr)
    return {.type = actual.type,
            .scope = actual.from_header ? scope : TypeScope{},
            .unpacked = false};
  ScopedTypedef found = TypedefSeenFrom(type, scope, ctx);
  if (found.item == nullptr) return {};
  if (!type.scope_name.empty()) found.scope.cls = nullptr;
  return {.type = &found.item->typedef_type,
          .scope = found.scope,
          .unpacked = !found.item->unpacked_dims.empty()};
}

static const DataType* FollowClassType(ClassTypeStep at, bool stop_at_unpacked,
                                       SimContext& ctx) {
  const DataType* followed = at.type;
  while (at.type != nullptr && !(stop_at_unpacked && at.unpacked)) {
    followed = at.type;
    if (at.type->packed_dim_left != nullptr) break;
    at = ClassNamedTypeStep(*at.type, at.scope, ctx);
  }
  return followed;
}

const DataType& ClassDeclaredType(const DataType& type,
                                  const ClassTypeInfo* cls, SimContext& ctx) {
  return *FollowClassType(
      {.type = &type, .scope = TypeScopeOf(cls), .unpacked = false}, true, ctx);
}

const PatternKeySubject* ClassElementSubject(const DataType& written,
                                             const ClassTypeInfo* cls,
                                             uint32_t width, bool is_signed,
                                             SimContext& ctx) {
  const DataType* leaf = &written;
  std::string_view name;
  for (ClassTypeStep at = ClassNamedTypeStep(written, TypeScopeOf(cls), ctx);
       at.type != nullptr && leaf->packed_dim_left == nullptr;
       at = ClassNamedTypeStep(*at.type, at.scope, ctx)) {
    name = leaf->type_name;
    leaf = at.type;
  }
  DataType element = *leaf;
  element.type_name = name;
  return DeclaredElementSubject(element, width, is_signed, ctx, ctx.GetArena());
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
  for (ClassTypeStep at{
           .type = &type, .scope = TypeScopeOf(cls), .unpacked = false};
       at.type != nullptr; at = ClassNamedTypeStep(*at.type, at.scope, ctx)) {
    std::vector<std::pair<Expr*, Expr*>> own = PackedDimsOf(*at.type);
    dims.insert(dims.end(), own.begin(), own.end());
  }
  return dims;
}

void RecordClassNameRange(const ClassTypeInfo* type, std::string_view name,
                          Variable* v, SimContext& ctx, Arena& arena) {
  ClassNameDecl named = ClassNameDeclOf(type, name);
  ctx.PushMethodClass(named.owner);
  RecordPackedRange(FollowClassType({.type = named.type,
                                     .scope = TypeScopeOf(named.owner),
                                     .unpacked = false},
                                    false, ctx),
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

static FieldTarget QueriedPropertyTarget(const Expr* root, SimContext& ctx) {
  if (root->kind == ExprKind::kMemberAccess)
    return ResolveFieldTargetQuietly(root, ctx);
  if (root->kind != ExprKind::kIdentifier ||
      NameDenotesVariable(root->text, ctx))
    return {};
  return ResolveBarePropertyTarget(root->text, ctx);
}

static std::vector<PackedRange> EvaluatedPackedDims(const ClassNameDecl& named,
                                                    SimContext& ctx) {
  const std::vector<std::pair<Expr*, Expr*>> kDims =
      ClassPackedDims(*named.type, named.owner, ctx);
  std::vector<PackedRange> ranges;
  ranges.reserve(kDims.size());
  Arena& arena = ctx.GetArena();
  ctx.PushMethodClass(named.owner);
  for (const auto& [kLeft, kRight] : kDims) {
    ranges.push_back({.left = SelectBoundValue(EvalExpr(kLeft, ctx, arena)),
                      .right = SelectBoundValue(EvalExpr(kRight, ctx, arena))});
  }
  ctx.PopMethodClass();
  return ranges;
}

static uint32_t IntegralTargetWidth(const FieldTarget& target,
                                    const DataType& type, SimContext& ctx) {
  return DeclaredTypeIsReal(type, ctx) ? 0 : PropertyTargetWidth(target);
}

std::optional<SelectedShape> ClassPropertyShape(const Expr* root,
                                                SimContext& ctx) {
  const FieldTarget kTarget = QueriedPropertyTarget(root, ctx);
  if (kTarget.kind != FieldTarget::Kind::kProperty &&
      kTarget.kind != FieldTarget::Kind::kStatic)
    return std::nullopt;
  const ClassNameDecl kNamed =
      ClassNameDeclOf(TargetClassType(kTarget), kTarget.field);
  if (kNamed.member == nullptr) return std::nullopt;
  return SelectedShape{
      .width = IntegralTargetWidth(kTarget, *kNamed.type, ctx),
      .unpacked = PropertyUnpackedDims(kNamed.member, kNamed.owner, ctx).size(),
      .packed = EvaluatedPackedDims(kNamed, ctx),
      .is_string = DeclaredTypeIsString(*kNamed.type, ctx)};
}

std::vector<PackedRange> ClassPropertyQueryDims(const Expr* operand,
                                                SimContext& ctx) {
  size_t depth = 0;
  const Expr* root = operand;
  for (; root->kind == ExprKind::kSelect; root = root->base) {
    if (root->index_end != nullptr) return {};
    ++depth;
  }
  const std::optional<SelectedShape> kShape = ClassPropertyShape(root, ctx);
  if (!kShape) return {};
  const size_t kSkip = depth > kShape->unpacked ? depth - kShape->unpacked : 0;
  if (kSkip >= kShape->packed.size()) return {};
  return {kShape->packed.begin() + static_cast<std::ptrdiff_t>(kSkip),
          kShape->packed.end()};
}

std::vector<PackedRange> CallResultQueryDims(const Expr* operand,
                                             SimContext& ctx, Arena& arena) {
  const Expr* callee =
      operand->kind == ExprKind::kCall ? operand->lhs : nullptr;
  if (callee == nullptr) return {};
  const CalleeDeclaration kDecl = DeclarationOfCallee(callee, ctx, arena);
  if (kDecl.cls != nullptr) {
    return EvaluatedPackedDims({.type = kDecl.result,
                                .unpacked = 0,
                                .owner = kDecl.cls,
                                .member = nullptr},
                               ctx);
  }
  return DeclaredTypePackedDims(*kDecl.result, kDecl.package, ctx, arena);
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
