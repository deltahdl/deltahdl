#include "simulator/tagged_storage.h"

#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "parser/ast_expr.h"
#include "simulator/class_object.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_function_hier.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct StoredPath {
  std::string key;
  std::string name;
  std::string_view path;
  const StructTypeInfo* layout = nullptr;
};

struct ObjectPath {
  const ClassObject* object = nullptr;
  const ClassTypeInfo* level = nullptr;
  std::string_view path;
};

std::string_view TakeStep(std::string_view& path) {
  const size_t kDot = path.find('.');
  const std::string_view kStep = path.substr(0, kDot);
  path = kDot == std::string_view::npos ? std::string_view{}
                                        : path.substr(kDot + 1);
  return kStep;
}

StoredPath PathInVariable(std::string_view base_name,
                          const StructTypeInfo* info,
                          std::string_view field_name, SimContext& ctx) {
  return {.key = TagKeyOfName(base_name, ctx),
          .name = std::string(base_name),
          .path = field_name,
          .layout = info};
}

bool Descend(StoredPath& at) {
  std::string_view rest = at.path;
  const std::string_view kStep = TakeStep(rest);
  const StructFieldInfo* field = FindStructField(at.layout, kStep);
  if (field == nullptr) return false;
  at.key = std::format("{}.{}", at.key, kStep);
  at.name = std::format("{}.{}", at.name, kStep);
  at.path = rest;
  at.layout = field->nested;
  return true;
}

bool ContradictsTag(const StoredPath& at, const SimContext& ctx) {
  if (!at.layout->is_union) return false;
  const std::string_view kTag = ctx.GetVariableTag(at.key);
  return !kTag.empty() &&
         kTag != at.path.substr(0, at.path.find_first_of(".["));
}

ObjectPath PathFromObject(std::string_view name, SimContext& ctx) {
  std::string_view rest = name;
  const std::string_view kHead = TakeStep(rest);
  if (!NameDenotesVariable(kHead, ctx)) {
    const ClassObject* self = ctx.CurrentThis();
    if (self == nullptr) return {};
    const ClassTypeInfo* running = self->LevelRunning(ctx.CurrentMethodClass());
    if (kHead == "this")
      return {.object = self, .level = running, .path = rest};
    if (kHead == "super")
      return {.object = self, .level = running->parent, .path = rest};
    return {.object = self, .level = running, .path = name};
  }
  if (StructLayoutOfName(kHead, ctx) != nullptr) return {};
  const ClassObject* held =
      ctx.GetClassObject(ctx.FindVariable(kHead)->value.ToUint64());
  if (held == nullptr) return {};
  return {.object = held,
          .level = held->LevelRunning(
              ctx.FindClassType(ctx.GetVariableClassType(kHead))),
          .path = rest};
}

ObjectPath PathFromHeldObject(const ObjectPath& at, std::string_view property,
                              SimContext& ctx) {
  const ClassObject* held = ctx.GetClassObject(
      at.object->GetPropertyForType(property, at.level, ctx.GetArena())
          .ToUint64());
  if (held == nullptr) return {};
  return {.object = held,
          .level = held->LevelRunning(
              HeldObjectClass(at.object, at.level, property, held, ctx)),
          .path = at.path};
}

std::optional<StoredPath> PathInProperty(std::string_view name,
                                         SimContext& ctx) {
  ObjectPath at = PathFromObject(name, ctx);
  while (at.object != nullptr && !at.path.empty()) {
    const std::string_view kProperty = TakeStep(at.path);
    const ClassTypeInfo::PropertyInfo* info = at.level->FindProperty(kProperty);
    if (info == nullptr || info->is_unpacked_array) return std::nullopt;
    if (const StructTypeInfo* layout = ctx.FindStructType(info->type_name)) {
      const size_t kBelow = at.path.empty() ? 0 : at.path.size() + 1;
      return StoredPath{
          .key = std::format("@{}.{}", at.object->handle,
                             at.object->SlotName(kProperty, at.level)),
          .name = std::string(name.substr(0, name.size() - kBelow)),
          .path = at.path,
          .layout = layout};
    }
    if (at.path.empty()) return std::nullopt;
    at = PathFromHeldObject(at, kProperty, ctx);
  }
  return std::nullopt;
}

std::optional<UnionTagMismatch> MismatchAlong(StoredPath at, SimContext& ctx) {
  const uint32_t kWidth = at.layout->total_width;
  while (at.layout != nullptr && !at.path.empty()) {
    if (ContradictsTag(at, ctx)) {
      return UnionTagMismatch{.union_name = std::move(at.name),
                              .member = std::string(at.path),
                              .tag = std::string(ctx.GetVariableTag(at.key)),
                              .holder_width = kWidth};
    }
    if (!Descend(at)) break;
  }
  return std::nullopt;
}

void ReportAgainstTag(const UnionTagMismatch& mismatch, std::string_view doing,
                      SourceLoc loc, SimContext& ctx) {
  ctx.GetDiag().Error(
      loc,
      std::format("run-time error: {} member '{}' of tagged union '{}' which "
                  "currently has tag '{}'",
                  doing, mismatch.member, WithoutScopeMark(mismatch.union_name),
                  mismatch.tag),
      Subclause("11.9"));
}

}  // namespace

const StructTypeInfo* PropertyAggregateLayout(std::string_view name,
                                              SimContext& ctx,
                                              std::string& key) {
  std::optional<StoredPath> at = PathInProperty(name, ctx);
  if (!at) return nullptr;
  while (at->layout != nullptr && !at->path.empty()) {
    if (ContradictsTag(*at, ctx) || !Descend(*at)) return nullptr;
  }
  key = std::move(at->key);
  return at->layout;
}

const StructTypeInfo* ResolveMemberLayout(std::string_view base_name,
                                          const StructTypeInfo* info,
                                          std::string_view field_name,
                                          SimContext& ctx) {
  StoredPath at = PathInVariable(base_name, info, field_name, ctx);
  while (!at.path.empty()) {
    if (at.layout == nullptr || !Descend(at)) return nullptr;
  }
  return at.layout;
}

std::optional<UnionTagMismatch> FindUnionTagMismatch(
    std::string_view base_name, const StructTypeInfo* info,
    std::string_view field_name, SimContext& ctx) {
  return MismatchAlong(PathInVariable(base_name, info, field_name, ctx), ctx);
}

std::optional<UnionTagMismatch> FindPropertyTagMismatch(std::string_view name,
                                                        SimContext& ctx) {
  std::optional<StoredPath> at = PathInProperty(name, ctx);
  if (!at) return std::nullopt;
  return MismatchAlong(std::move(*at), ctx);
}

void ReportReadAgainstTag(const UnionTagMismatch& mismatch, SourceLoc loc,
                          SimContext& ctx) {
  ReportAgainstTag(mismatch, "accessing", loc, ctx);
}

void ReportWriteAgainstTag(const UnionTagMismatch& mismatch, SourceLoc loc,
                           SimContext& ctx) {
  ReportAgainstTag(mismatch, "assigning", loc, ctx);
}

static std::optional<UnionTagMismatch> MismatchOfMember(const Expr* member,
                                                        SimContext& ctx,
                                                        Arena& arena) {
  const std::string kName = HeadNamesAnInstance(member, ctx)
                                ? EvaluatedHierarchicalPath(member, ctx, arena)
                                : HierarchicalReferenceName(member);
  const size_t kDot = MemberPathSplit(kName, ctx);
  const std::string_view kBase = std::string_view(kName).substr(0, kDot);
  if (kBase.ends_with(']')) return std::nullopt;
  const StructTypeInfo* layout = NameDenotesVariable(kBase, ctx)
                                     ? StructLayoutOfName(kBase, ctx)
                                     : nullptr;
  return layout != nullptr
             ? FindUnionTagMismatch(
                   kBase, layout, std::string_view(kName).substr(kDot + 1), ctx)
             : FindPropertyTagMismatch(kName, ctx);
}

bool ArrayIsReadAgainstTag(const Expr* member, SimContext& ctx, Arena& arena) {
  if (member->kind != ExprKind::kMemberAccess) return false;
  const StructFieldInfo* field = NamedStructMember(member, ctx);
  if (field == nullptr || !HoldsElements(*field)) return false;
  const std::optional<UnionTagMismatch> kMismatch =
      MismatchOfMember(member, ctx, arena);
  if (!kMismatch) return false;
  ReportReadAgainstTag(*kMismatch, member->range.start, ctx);
  return true;
}

}  // namespace delta
