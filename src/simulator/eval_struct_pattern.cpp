#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/dyn_struct_member.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/operand_type.h"
#include "simulator/pattern_type_key.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/struct_string_member.h"
#include "simulator/subarray_placement.h"
#include "simulator/variable.h"

namespace delta {

static Logic4Vec MemberBits(const Logic4Vec& val, uint32_t width,
                            Arena& arena) {
  return ResizeToWidth(val, width, arena);
}

static Logic4Vec PackedArrayItem(const Expr* item,
                                 std::span<const uint32_t> inner,
                                 uint32_t elem_width, SimContext& ctx,
                                 Arena& arena) {
  if (item->kind == ExprKind::kAssignmentPattern && !inner.empty()) {
    if (auto nested =
            EvalPackedArrayPattern(item, inner, elem_width, ctx, arena))
      return *nested;
  }
  return MemberBits(EvalExpr(item, ctx, arena, elem_width), elem_width, arena);
}

std::optional<Logic4Vec> EvalPackedArrayPattern(const Expr* pattern,
                                                std::span<const uint32_t> spans,
                                                uint32_t width, SimContext& ctx,
                                                Arena& arena) {
  if (spans.empty() || pattern->repeat_count != nullptr ||
      !pattern->pattern_keys.empty())
    return std::nullopt;
  uint32_t count = spans.front();
  if (count == 0 || width % count != 0 || pattern->elements.size() != count)
    return std::nullopt;
  uint32_t elem_width = width / count;
  Logic4Vec result = MakeLogic4Vec(arena, width);
  for (uint32_t i = 0; i < count; ++i) {
    Logic4Vec bits = PackedArrayItem(pattern->elements[i], spans.subspan(1),
                                     elem_width, ctx, arena);
    DepositBitField(result, (count - 1 - i) * elem_width, bits, elem_width);
  }
  return result;
}

static Logic4Vec ElementBits(const StructFieldInfo& f, const Logic4Vec& val,
                             uint32_t width, Arena& arena) {
  if (f.type_kind == DataTypeKind::kString)
    return StringMemberHandle(val, arena);
  const bool kRealMember = IsRealMemberKind(f.type_kind);
  if (!kRealMember && !val.is_real) return MemberBits(val, width, arena);
  Logic4Vec converted = ConvertRealForKnownLhs(val, kRealMember, width, arena);
  converted.is_real = false;
  return converted;
}

static void PlaceFieldValue(Logic4Vec& result, const StructFieldInfo& f,
                            const Logic4Vec& val, Arena& arena,
                            uint32_t base = 0) {
  const bool kOneElement = f.elem_count == 0 && !f.is_dynamic && !f.is_assoc;
  Logic4Vec bits = kOneElement ? ElementBits(f, val, f.width, arena)
                               : MemberBits(val, f.width, arena);
  DepositBitField(result, base + f.bit_offset, bits, f.width);
}

static void PlaceKeyValue(Logic4Vec& result, const StructFieldInfo& f,
                          const Logic4Vec& val, Arena& arena,
                          uint32_t base = 0) {
  if (f.elem_count == 0) {
    PlaceFieldValue(result, f, val, arena, base);
    return;
  }
  uint32_t ew = f.width / f.elem_count;
  Logic4Vec bits = ElementBits(f, val, ew, arena);
  for (uint32_t i = 0; i < f.elem_count; ++i)
    DepositBitField(result, base + f.bit_offset + i * ew, bits, ew);
}

static bool IsMemberNameKey(std::string_view key, const StructTypeInfo* info) {
  for (const auto& f : info->fields) {
    if (f.name == key) return true;
  }
  return false;
}

struct PatternState {
  Logic4Vec& result;
  std::vector<bool>& assigned;
  SimContext& ctx;
  Arena& arena;
};

static Logic4Vec EvalArrayMemberPattern(const Expr* pattern,
                                        const StructFieldInfo& field,
                                        SimContext& ctx, Arena& arena) {
  std::vector<const Expr*> items = SpreadPatternItems(pattern, ctx, arena);
  const size_t kCount = std::min<size_t>(items.size(), field.elem_count);
  uint32_t ew = field.width / field.elem_count;
  bool strings = field.type_kind == DataTypeKind::kString;
  Logic4Vec result = MakeLogic4Vec(arena, field.width);
  for (size_t i = 0; i < kCount; ++i) {
    Logic4Vec val = EvalExpr(items[i], ctx, arena, strings ? 0 : ew);
    DepositBitField(result,
                    static_cast<uint32_t>(field.elem_count - 1 - i) * ew,
                    ElementBits(field, val, ew, arena), ew);
  }
  return result;
}

static Logic4Vec EvalArrayMember(const Expr* elem, const StructFieldInfo& field,
                                 SimContext& ctx, Arena& arena) {
  const Expr* pattern = UnwrapTypedPattern(elem);
  if (pattern->kind == ExprKind::kAssignmentPattern &&
      pattern->pattern_keys.empty() && field.nested == nullptr &&
      field.elem_dims.size() == 1) {
    return EvalArrayMemberPattern(pattern, field, ctx, arena);
  }
  return PackMemberArrayValue({.field = field,
                               .depth = 0,
                               .value = elem,
                               .loc = elem->range.start},
                              ctx, arena)
      .value_or(MakeLogic4VecVal(arena, field.width, 0));
}

Logic4Vec EvalStructMemberValue(const Expr* elem, const StructFieldInfo& field,
                                SimContext& ctx, Arena& arena) {
  if (field.is_dynamic) {
    Logic4Vec handle;
    QueueObject* q = NewDynMember(field, handle, ctx);
    std::vector<Logic4Vec> elems;
    CollectQueueElements(elem, ctx, arena, elems);
    SizeAndOwnQueueElements(*q, elems, arena);
    q->elements = std::move(elems);
    q->AssignFreshIds();
    return handle;
  }
  if (field.is_assoc) {
    const AssocArrayObject& empty = *AssocMemberEmpty(field, ctx);
    return AssocMemberHandle(field, AssocOfItem(empty, elem, ctx, arena), ctx);
  }
  if (field.elem_count > 0) return EvalArrayMember(elem, field, ctx, arena);
  const bool kTakesMemberType =
      elem->kind == ExprKind::kTagged ||
      UnwrapTypedPattern(elem)->kind == ExprKind::kAssignmentPattern;
  return EvalTaggedOrPlain(elem, kTakesMemberType ? field.nested : nullptr, ctx,
                           arena);
}

static void ApplyMemberKeys(const Expr* expr, const StructTypeInfo* info,
                            PatternState& s) {
  for (size_t i = 0; i < expr->pattern_keys.size(); ++i) {
    if (i >= expr->elements.size()) break;
    auto key = expr->pattern_keys[i]->text;
    if (!IsMemberNameKey(key, info)) continue;
    for (size_t fi = 0; fi < info->fields.size(); ++fi) {
      if (info->fields[fi].name != key) continue;
      auto val = EvalStructMemberValue(expr->elements[i], info->fields[fi],
                                       s.ctx, s.arena);
      PlaceFieldValue(s.result, info->fields[fi], val, s.arena);
      s.assigned[fi] = true;
      break;
    }
  }
}

namespace {
struct TypeKeyItem {
  std::string_view name;
  PatternKeyType type;
  const Expr* item;
  std::optional<Logic4Vec> value;
};

struct TypeAndDefaultKeys {
  std::vector<TypeKeyItem> types;
  bool has_default = false;
  const Expr* default_item = nullptr;
  Logic4Vec default_value;
  const StructTypeInfo* default_layout = nullptr;
  SimContext* ctx = nullptr;
};
}  // namespace

static std::string_view StableKeyName(const Expr* key, const SimContext& ctx,
                                      Arena& arena) {
  std::string name = PatternKeyTypeName(key, ctx);
  if (name == key->text) return key->text;
  return *arena.Create<std::string>(std::move(name));
}

static TypeAndDefaultKeys CollectTypeAndDefaultKeys(const Expr* expr,
                                                    SimContext& ctx,
                                                    Arena& arena) {
  TypeAndDefaultKeys keys;
  keys.ctx = &ctx;
  size_t n = std::min(expr->pattern_keys.size(), expr->elements.size());
  for (size_t ri = n; ri > 0; --ri) {
    size_t i = ri - 1;
    std::string_view key = expr->pattern_keys[i]->text;
    if (key == "default") {
      keys.has_default = true;
      keys.default_item = expr->elements[i];
      keys.default_value = EvalExpr(expr->elements[i], ctx, arena);
      keys.default_layout = StructLayoutOfValue(expr->elements[i], ctx);
      continue;
    }
    const std::string_view kName =
        StableKeyName(expr->pattern_keys[i], ctx, arena);
    std::optional<PatternKeyType> type = ResolvePatternKeyType(kName, ctx);
    if (!type) continue;
    const Expr* item = expr->elements[i];
    const bool kLater =
        type->is_array || item->kind == ExprKind::kAssignmentPattern;
    keys.types.push_back(
        {kName, *type, item,
         kLater ? std::nullopt : std::optional(EvalExpr(item, ctx, arena))});
  }
  return keys;
}

static const Expr* DefaultPattern(const Expr* value, Arena& arena) {
  auto* key = arena.Create<Expr>();
  key->kind = ExprKind::kIdentifier;
  key->text = "default";
  auto* pattern = arena.Create<Expr>();
  pattern->kind = ExprKind::kAssignmentPattern;
  pattern->range = value->range;
  pattern->pattern_keys.push_back(key);
  pattern->elements.push_back(const_cast<Expr*>(value));
  return pattern;
}

static void PlaceDefaultOfMissingEntries(Logic4Vec& result,
                                         const StructFieldInfo& f,
                                         uint32_t base,
                                         const TypeAndDefaultKeys& keys,
                                         Arena& arena) {
  AssocArrayObject* array = AssocMemberEmpty(f, *keys.ctx);
  InitAssocFromDeclInit(DefaultPattern(keys.default_item, arena), array,
                        *keys.ctx, arena);
  DepositBitField(result, base + f.bit_offset,
                  AssocMemberHandle(f, array, *keys.ctx), f.width);
}

static const Expr* ItemForArrayType(const StructFieldInfo& f,
                                    const TypeAndDefaultKeys& keys,
                                    Arena& arena) {
  if (f.unpacked_dims == nullptr) return nullptr;
  for (const TypeKeyItem& key : keys.types) {
    if (key.type.is_array &&
        ArrayTypeMatchesField(key.name, f, *keys.ctx, arena))
      return key.item;
  }
  return nullptr;
}

static bool PlaceTypeKey(Logic4Vec& result, const StructFieldInfo& f,
                         uint32_t base, const TypeAndDefaultKeys& keys,
                         Arena& arena) {
  if (const Expr* whole = ItemForArrayType(f, keys, arena)) {
    DepositBitField(result, base + f.bit_offset,
                    EvalStructMemberValue(whole, f, *keys.ctx, arena), f.width);
    return true;
  }
  for (const TypeKeyItem& key : keys.types) {
    if (!PatternKeyMatches(key.type, SubjectOfField(f, *keys.ctx))) continue;
    PlaceKeyValue(result, f,
                  key.value
                      ? *key.value
                      : EvalItemForLayout(key.item, f.nested, *keys.ctx, arena),
                  arena, base);
    return true;
  }
  return false;
}

static void PlaceTypeOrDefault(Logic4Vec& result, const StructFieldInfo& f,
                               uint32_t base, const TypeAndDefaultKeys& keys,
                               Arena& arena) {
  if (PlaceTypeKey(result, f, base, keys, arena)) return;
  if (f.is_dynamic) return;
  if (f.is_assoc) {
    if (keys.has_default)
      PlaceDefaultOfMissingEntries(result, f, base, keys, arena);
    return;
  }
  if (f.nested != nullptr &&
      (keys.default_layout == nullptr ||
       !SameStructType(*f.nested, *keys.default_layout))) {
    for (const auto& sub : f.nested->fields)
      PlaceTypeOrDefault(result, sub, base + f.bit_offset, keys, arena);
    return;
  }
  if (keys.has_default) {
    PlaceKeyValue(result, f, keys.default_value, arena, base);
  }
}

static void ApplyTypeAndDefaultKeys(const Expr* expr,
                                    const StructTypeInfo* info,
                                    PatternState& s) {
  TypeAndDefaultKeys keys = CollectTypeAndDefaultKeys(expr, s.ctx, s.arena);
  for (size_t fi = 0; fi < info->fields.size(); ++fi) {
    if (s.assigned[fi]) continue;
    PlaceTypeOrDefault(s.result, info->fields[fi], 0, keys, s.arena);
  }
}

Logic4Vec EvalStructPattern(const Expr* expr, const StructTypeInfo* info,
                            SimContext& ctx, Arena& arena) {
  auto result = MakeLogic4Vec(arena, info->total_width);
  std::vector<bool> assigned(info->fields.size(), false);
  PatternState state{result, assigned, ctx, arena};
  ApplyMemberKeys(expr, info, state);
  ApplyTypeAndDefaultKeys(expr, info, state);
  return result;
}

void ApplyVariableLayoutDefaults(std::string_view name, Variable* var,
                                 SimContext& ctx, Arena& arena) {
  const StructTypeInfo* layout = ctx.GetVariableStructType(name);
  if (layout != nullptr)
    ApplyLayoutDefaults(var->value, *layout, 0, ctx, arena);
}

struct MemberDefaultFill {
  bool fresh_handles;
  SimContext& ctx;
  Arena& arena;
};

static void ApplyMemberDefaults(Logic4Vec& value, const StructTypeInfo& layout,
                                uint32_t base, const MemberDefaultFill& fill) {
  if (layout.is_union) return;
  for (const auto& f : layout.fields) {
    if (f.default_expr != nullptr) {
      Logic4Vec v =
          EvalStructMemberValue(f.default_expr, f, fill.ctx, fill.arena);
      DepositBitField(value, base + f.bit_offset,
                      MemberBits(v, f.width, fill.arena), f.width);
    } else if (f.nested != nullptr) {
      ApplyMemberDefaults(value, *f.nested, base + f.bit_offset, fill);
    } else if (fill.fresh_handles) {
      InitHandleMember(value, base + f.bit_offset, f, fill.ctx);
    }
  }
}

void ApplyLayoutDefaults(Logic4Vec& value, const StructTypeInfo& layout,
                         uint32_t base, SimContext& ctx, Arena& arena) {
  ApplyMemberDefaults(value, layout, base, {true, ctx, arena});
}

void ApplyLayoutInitializers(Logic4Vec& value, const StructTypeInfo& layout,
                             SimContext& ctx, Arena& arena) {
  ApplyMemberDefaults(value, layout, 0, {false, ctx, arena});
}

Logic4Vec EvalItemForLayout(const Expr* item, const StructTypeInfo* layout,
                            SimContext& ctx, Arena& arena) {
  const Expr* pattern = UnwrapTypedPattern(item);
  if (layout != nullptr && pattern->kind == ExprKind::kAssignmentPattern)
    return EvalStructPatternValue(pattern, layout, ctx, arena);
  return EvalExpr(item, ctx, arena);
}

Logic4Vec EvalDefaultForElement(const Expr* value, const StructTypeInfo* layout,
                                SimContext& ctx, Arena& arena) {
  const StructTypeInfo* own =
      layout != nullptr ? StructLayoutOfValue(value, ctx) : nullptr;
  if (layout == nullptr || (own != nullptr && SameStructType(*own, *layout)))
    return EvalExpr(value, ctx, arena);
  return EvalStructPatternValue(DefaultPattern(value, arena), layout, ctx,
                                arena);
}

Logic4Vec EvalStructPatternValue(const Expr* expr, const StructTypeInfo* info,
                                 SimContext& ctx, Arena& arena) {
  if (!expr->pattern_keys.empty())
    return EvalStructPattern(expr, info, ctx, arena);

  const std::vector<const Expr*> kItems = SpreadPatternItems(expr, ctx, arena);
  if (kItems.size() == info->fields.size()) {
    auto result = MakeLogic4Vec(arena, info->total_width);
    for (size_t i = 0; i < info->fields.size(); ++i) {
      auto val = EvalStructMemberValue(kItems[i], info->fields[i], ctx, arena);
      PlaceFieldValue(result, info->fields[i], val, arena);
    }
    return result;
  }
  return EvalAssignmentPattern(expr, ctx, arena);
}

}  // namespace delta
