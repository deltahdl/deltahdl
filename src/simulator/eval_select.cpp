#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/class_object.h"
#include "simulator/eval_array.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_select_assoc.h"
#include "simulator/eval_semaphore.h"
#include "simulator/eval_struct_property.h"
#include "simulator/evaluation.h"
#include "simulator/evaluation_internal.h"
#include "simulator/operand_type.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/staged_packed_dims.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/sva_engine_sampling.h"
#include "simulator/tagged_storage.h"
#include "simulator/variable.h"
#include "simulator/virtual_interface.h"

namespace delta {

Logic4Vec NonexistentQueueElement(const QueueObject* q, Arena& arena) {
  return q->is_4state ? MakeAllX(arena, q->elem_width)
                      : MakeLogic4VecVal(arena, q->elem_width, 0);
}

void TakeElementType(const QueueObject& q, Logic4Vec& val) {
  if (!q.elements_are_queues) {
    if (q.element_kind == ElementKind::kString) val.is_string = true;
    if (q.element_kind == ElementKind::kReal) val.is_real = true;
  }
  if (val.is_string || val.is_real || q.holds_class_handles) return;
  val.is_signed = q.is_signed;
}

void AppendElementsAsRead(const QueueObject& q, std::vector<Logic4Vec>& out) {
  for (Logic4Vec value : q.elements) {
    TakeElementType(q, value);
    out.push_back(value);
  }
}

int64_t LongintValue(const Logic4Vec& val) {
  return val.is_signed ? SignExtend(val.ToUint64(), val.width)
                       : static_cast<int64_t>(val.ToUint64());
}

static bool HeldInSixtyFourBits(const Logic4Vec& val) {
  const int64_t kLow = LongintValue(val);
  const uint64_t kFill = kLow < 0 ? ~uint64_t{0} : 0;
  for (uint32_t w = 1; w < val.nwords; ++w) {
    const uint32_t kBits = std::min<uint32_t>(64, val.width - (w * 64));
    if (val.words[w].aval != (kFill >> (64 - kBits))) return false;
  }
  return val.is_signed || kLow >= 0;
}

int64_t SelectBoundValue(const Logic4Vec& val) {
  return HeldInSixtyFourBits(val) ? LongintValue(val) : kBeyondEveryBound;
}

Logic4Vec QueueIndexValue(const Expr* index, const QueueObject& q,
                          SimContext& ctx, Arena& arena) {
  ctx.PushScope();
  auto* last = ctx.CreateLocalVariable("$", 32);
  last->value =
      MakeLogic4VecVal(arena, 32, static_cast<uint32_t>(q.elements.size() - 1));
  last->is_signed = true;
  const Logic4Vec kVal = EvalExpr(index, ctx, arena);
  ctx.PopScope();
  return kVal;
}

int64_t QueueElementIndex(const Expr* index, const QueueObject* q,
                          SimContext& ctx, Arena& arena, bool* has_xz) {
  const Logic4Vec kVal = QueueIndexValue(index, *q, ctx, arena);
  *has_xz = HasUnknownBits(kVal);
  return q->PositionOf(SelectBoundValue(kVal));
}

std::optional<size_t> HeldQueuePosition(const Expr* index, const QueueObject& q,
                                        SimContext& ctx, Arena& arena) {
  bool unknown = false;
  const auto kPos =
      static_cast<uint64_t>(QueueElementIndex(index, &q, ctx, arena, &unknown));
  if (unknown || kPos >= q.elements.size()) return std::nullopt;
  return kPos;
}

static bool TryQueueSelect(const Expr* expr, SimContext& ctx, Arena& arena,
                           Logic4Vec& out) {
  if (expr->index_end) return false;
  auto* q = FindQueueOfBase(expr->base, ctx, arena);
  if (!q) return false;

  bool idx_xz = false;
  const auto kIdx = static_cast<uint64_t>(
      QueueElementIndex(expr->index, q, ctx, arena, &idx_xz));
  if (idx_xz) {
    out = NonexistentElementOf(expr, q->is_4state, q->elem_width, ctx, arena);
    TakeElementType(*q, out);
    return true;
  }
  const std::vector<Logic4Vec>* sampled =
      ctx.AssertionSamples().ReadQueueWithinProperty(q, ctx.CurrentTime());
  const std::vector<Logic4Vec>& elements =
      sampled != nullptr ? *sampled : q->elements;
  out =
      (kIdx < elements.size())
          ? elements[kIdx]
          : NonexistentElementOf(expr, q->is_4state, q->elem_width, ctx, arena);
  TakeElementType(*q, out);
  return true;
}

static std::string_view SelectRootKey(const Expr* expr, SimContext& ctx) {
  const Expr* root = expr->base;
  while (root->kind == ExprKind::kSelect) root = root->base;
  return ArrayRootKey(root, ctx.GetArena());
}

static const ArrayInfo* FindRootArrayInfo(const Expr* expr, SimContext& ctx) {
  std::string_view key = SelectRootKey(expr, ctx);
  return key.empty() ? nullptr : ctx.FindArrayInfo(key);
}

static Logic4Vec ElementDefault(bool is_4state, uint32_t elem_width,
                                Arena& arena) {
  return is_4state ? MakeAllX(arena, elem_width)
                   : MakeLogic4VecVal(arena, elem_width, 0);
}

static Logic4Vec NonexistentElement(std::string_view key, bool is_4state,
                                    uint32_t elem_width, SimContext& ctx,
                                    Arena& arena) {
  const StructTypeInfo* layout = StructLayoutOfName(key, ctx);
  if (layout != nullptr && !layout->is_packed)
    return NonexistentAggregateElement(*layout, ctx, arena);
  return ElementDefault(is_4state, elem_width, arena);
}

Logic4Vec NonexistentElementOf(const Expr* select, bool is_4state,
                               uint32_t elem_width, SimContext& ctx,
                               Arena& arena) {
  return NonexistentElement(SelectRootKey(select, ctx), is_4state, elem_width,
                            ctx, arena);
}

static FieldTarget SelectedPropertyTarget(const Expr* root, SimContext& ctx) {
  FieldTarget target;
  if (root->kind == ExprKind::kMemberAccess) {
    target = ResolveFieldTarget(root, ctx);
  } else if (root->kind == ExprKind::kIdentifier &&
             !NameDenotesVariable(root->text, ctx)) {
    target = ResolveBarePropertyTarget(root->text, ctx);
  }
  if (target.kind != FieldTarget::Kind::kProperty || target.obj == nullptr)
    return {};
  return target;
}

static std::optional<bool> SelectedPropertyIs4State(const Expr* root,
                                                    SimContext& ctx) {
  FieldTarget target = SelectedPropertyTarget(root, ctx);
  if (target.kind != FieldTarget::Kind::kProperty) return std::nullopt;
  const ClassTypeInfo* type = target.type ? target.type : target.obj->type;
  const ClassTypeInfo::PropertyInfo* prop =
      type != nullptr ? type->FindProperty(target.field) : nullptr;
  if (prop == nullptr || !prop->width_is_declared) return std::nullopt;
  return prop->is_4state;
}

static bool SelectBaseIs4State(const Expr* expr, SimContext& ctx) {
  const Expr* root = expr->base;
  while (root != nullptr && root->kind == ExprKind::kSelect) root = root->base;
  if (root != nullptr) {
    if (root->kind == ExprKind::kCall) return SimSelf4State(root, ctx);
    if (std::optional<bool> prop = SelectedPropertyIs4State(root, ctx))
      return *prop;
  }
  std::string_view key = SelectRootKey(expr, ctx);
  if (key.empty()) return true;
  if (auto* info = ctx.FindArrayInfo(key)) return info->is_4state;
  if (auto* var = ctx.FindVariable(key)) return var->is_4state;
  return true;
}

static bool TryArrayElementSelect(const Expr* expr, uint64_t idx,
                                  SimContext& ctx, Arena& arena,
                                  Logic4Vec& out) {
  if (!expr->base || expr->index_end) return false;
  std::string_view key = ArrayRootKey(expr->base, arena);
  if (key.empty()) return false;
  auto* info = ctx.FindArrayInfo(key);
  if (!info) return false;
  auto elem_name = std::string(key) + "[" + std::to_string(idx) + "]";
  auto* elem = ctx.FindVariable(elem_name);
  bool elem_is_string = info->elem_type_kind == DataTypeKind::kString;
  if (!elem) {
    if (elem_is_string) {
      out = MakeLogic4VecVal(arena, 8, 0);
      out.is_string = true;
      return true;
    }
    out =
        NonexistentElement(key, info->is_4state, info->elem_width, ctx, arena);
    return true;
  }
  out = elem->value;
  if (const Logic4Vec* sampled =
          ctx.AssertionSamples().ReadWithinProperty(elem, ctx.CurrentTime())) {
    out = *sampled;
  }
  out.is_signed = elem->is_signed;
  if (elem_is_string) out.is_string = true;
  return true;
}

static bool BuildCompoundName(const Expr* expr, SimContext& ctx, Arena& arena,
                              std::string& name, bool* has_xz = nullptr) {
  if (expr->kind == ExprKind::kIdentifier) {
    name = ScopedOrBareTargetKey(expr, arena);
    return true;
  }
  if (expr->is_scope_resolution) {
    name = ScopedOrBareTargetKey(expr, arena);
    return ctx.FindArrayInfo(name) != nullptr;
  }
  if (expr->kind == ExprKind::kMemberAccess) {
    name = ArrayRootKey(expr, arena);
    return ctx.FindArrayInfo(name) != nullptr;
  }
  if (expr->kind != ExprKind::kSelect || expr->index_end) return false;
  if (!BuildCompoundName(expr->base, ctx, arena, name, has_xz)) return false;
  auto idx_val = EvalExpr(expr->index, ctx, arena);

  if (HasUnknownBits(idx_val)) {
    if (has_xz) *has_xz = true;
    return false;
  }
  name += "[" + std::to_string(idx_val.ToUint64()) + "]";
  return true;
}

static bool ChainReadsQueueElement(const Expr* expr, SimContext& ctx,
                                   Arena& arena) {
  for (const Expr* p = expr->base; p->kind == ExprKind::kSelect; p = p->base) {
    if (FindQueueOfBase(p->base, ctx, arena) != nullptr) return true;
  }
  return false;
}

static bool TryCompoundDefaultElem(const Expr* expr, SimContext& ctx,
                                   Arena& arena, Logic4Vec& out) {
  const ArrayInfo* info = FindRootArrayInfo(expr, ctx);
  if (info == nullptr || ChainReadsQueueElement(expr, ctx, arena)) return false;
  out =
      NonexistentElementOf(expr, info->is_4state, info->elem_width, ctx, arena);
  return true;
}

static bool ChainStandsOnElement(const Expr* expr, SimContext& ctx,
                                 Arena& arena) {
  for (const Expr* p = expr->base; p != nullptr && p->kind == ExprKind::kSelect;
       p = p->base) {
    std::string name;
    if (BuildCompoundName(p, ctx, arena, name) && ctx.FindVariable(name))
      return true;
  }
  return false;
}

static bool TryCompoundArraySelect(const Expr* expr, SimContext& ctx,
                                   Arena& arena, Logic4Vec& out) {
  if (!expr->base || expr->base->kind != ExprKind::kSelect) return false;
  if (expr->index_end || SelectsOwnProperty(expr, ctx)) return false;
  std::string compound;
  bool xz = false;
  if (!BuildCompoundName(expr, ctx, arena, compound, &xz)) {
    if (!xz) return false;
    return TryCompoundDefaultElem(expr, ctx, arena, out);
  }
  auto* elem = ctx.FindVariable(compound);
  if (elem) {
    out = elem->value;
    if (const Logic4Vec* sampled = ctx.AssertionSamples().ReadWithinProperty(
            elem, ctx.CurrentTime())) {
      out = *sampled;
    }
    out.is_signed = elem->is_signed;
    out.is_string = elem->is_string;
    return true;
  }
  if (ChainStandsOnElement(expr, ctx, arena)) return false;
  return TryCompoundDefaultElem(expr, ctx, arena, out);
}

std::pair<uint32_t, uint32_t> SelectRange(const Expr* expr, SimContext& ctx,
                                          Arena& arena) {
  auto start =
      static_cast<uint32_t>(EvalExpr(expr->index, ctx, arena).ToUint64());
  auto end_val =
      static_cast<uint32_t>(EvalExpr(expr->index_end, ctx, arena).ToUint64());
  if (expr->is_part_select_plus) return {start, end_val};
  if (expr->is_part_select_minus) return {start - end_val + 1, end_val};
  auto lo = std::min(start, end_val);
  return {lo, std::max(start, end_val) - lo + 1};
}

struct UnpackedSliceRun {
  std::string base;
  uint32_t lo;
  uint32_t count;
  uint32_t elem_width;
  bool is_descending;
  bool is_4state;
};

static bool ResolveUnpackedSliceRun(const Expr* expr, SimContext& ctx,
                                    Arena& arena, UnpackedSliceRun& out) {
  if (!expr || expr->kind != ExprKind::kSelect) return false;
  if (!expr->index_end || !expr->base) return false;
  const ArrayInfo* info = nullptr;
  bool compound = expr->base->kind == ExprKind::kSelect;
  if (expr->base->kind == ExprKind::kIdentifier) {
    out.base = std::string(expr->base->text);
    info = ctx.FindArrayInfo(out.base);
  } else if (compound) {
    if (!BuildCompoundName(expr->base, ctx, arena, out.base)) return false;
    if (ctx.FindVariable(out.base)) return false;
    info = FindRootArrayInfo(expr, ctx);
  }
  if (!info) return false;
  auto [lo, count] = SelectRange(expr, ctx, arena);
  out.lo = lo;
  out.count = count;
  out.elem_width = info->elem_width;
  out.is_descending = info->is_descending;
  out.is_4state = info->is_4state;
  return !compound ||
         ctx.FindVariable(out.base + "[" + std::to_string(lo) + "]") != nullptr;
}

bool CollectUnpackedSliceElements(const Expr* expr, SimContext& ctx,
                                  Arena& arena, std::vector<Logic4Vec>& out) {
  UnpackedSliceRun run;
  if (!ResolveUnpackedSliceRun(expr, ctx, arena, run)) return false;
  for (uint32_t i = 0; i < run.count; ++i) {
    uint32_t idx =
        run.is_descending ? (run.lo + run.count - 1 - i) : (run.lo + i);
    auto n = run.base + "[" + std::to_string(idx) + "]";
    auto* v = ctx.FindVariable(n);
    out.push_back(v ? OwnRhsWords(ValueAsRead(*v), arena)
                    : ElementDefault(run.is_4state, run.elem_width, arena));
  }
  return true;
}

static bool TryArraySliceSelect(const Expr* expr, SimContext& ctx, Arena& arena,
                                Logic4Vec& out) {
  UnpackedSliceRun run;
  if (!ResolveUnpackedSliceRun(expr, ctx, arena, run)) return false;
  uint32_t ew = run.elem_width;
  out = MakeLogic4Vec(arena, run.count * ew);
  for (uint32_t i = 0; i < run.count; ++i) {
    auto n = run.base + "[" + std::to_string(run.lo + i) + "]";
    auto* v = ctx.FindVariable(n);
    Logic4Vec elem = v != nullptr ? ExtractBitField(arena, v->value, 0, ew)
                                  : ElementDefault(run.is_4state, ew, arena);
    DepositBitField(out, i * ew, elem, ew);
  }
  return true;
}

static void MarkOutOfRangeBitsX(Logic4Vec* result, uint32_t base_width,
                                int64_t lo_off, uint32_t width) {
  if (result->nwords == 0) return;
  for (uint32_t b = 0; b < width; ++b) {
    int64_t off = lo_off + b;
    if (off >= 0 && off < static_cast<int64_t>(base_width)) continue;
    result->words[b / 64].aval |= uint64_t{1} << (b % 64);
    result->words[b / 64].bval |= uint64_t{1} << (b % 64);
  }
}

Logic4Vec EvalPartSelect(const Logic4Vec& base_val, int64_t idx,
                         int64_t end_idx, Arena& arena) {
  int64_t lo = std::min(idx, end_idx);
  int64_t hi = std::max(idx, end_idx);
  auto width = static_cast<uint32_t>(hi - lo + 1);
  auto result = MakeLogic4Vec(arena, width);
  int64_t start = std::max<int64_t>(lo, 0);
  if (start <= hi) {
    auto n = static_cast<uint32_t>(hi - start + 1);
    DepositBitField(
        result, static_cast<uint32_t>(start - lo),
        ExtractBitField(arena, base_val, static_cast<uint32_t>(start), n), n);
  }
  MarkOutOfRangeBitsX(&result, base_val.width, lo, width);
  return result;
}

struct SelectBaseObject {
  const Variable* var = nullptr;
  size_t depth = 0;
};

struct ElementHolder {
  bool found = false;
  const Variable* shape = nullptr;
  size_t levels = 0;
};

static size_t ArrayLevelsWithin(const QueueObject& q) {
  return q.elements_are_queues ? q.nested_queue_levels + 1 : 0;
}

static size_t ArrayLevelsWithin(const AssocArrayObject& aa) {
  if (aa.element_assoc != nullptr) return 1;
  return aa.elements_are_queues ? aa.nested_queue_levels + 1 : 0;
}

template <typename Array>
static ElementHolder HolderOf(const Array& array) {
  return {.found = true,
          .shape = array.element_shape,
          .levels = ArrayLevelsWithin(array) + 1};
}

static SelectBaseObject WithinHolder(const ElementHolder& holder,
                                     size_t depth) {
  if (depth < holder.levels) return {};
  return {.var = holder.shape, .depth = depth - holder.levels};
}

static ElementHolder ElementHolderOf(std::string_view name, SimContext& ctx) {
  if (const QueueObject* q = ctx.FindQueue(name)) return HolderOf(*q);
  if (const AssocArrayObject* aa = ctx.FindAssocArray(name))
    return HolderOf(*aa);
  return {};
}

static SelectBaseObject CompoundSelectObject(const Expr* select, size_t depth,
                                             SimContext& ctx, Arena& arena) {
  std::string name;
  if (!BuildCompoundName(select, ctx, arena, name)) return {};
  ElementHolder holder;
  if (depth > 0) holder = ElementHolderOf(name, ctx);
  if (holder.found) return WithinHolder(holder, depth);
  return {.var = ctx.FindVariable(name), .depth = depth};
}

static ElementHolder ElementHolderOfBase(const Expr* base, SimContext& ctx,
                                         Arena& arena) {
  if (const QueueObject* q = FindQueueOfBase(base, ctx, arena))
    return HolderOf(*q);
  if (const AssocArrayObject* aa = FindAssocArrayOfBase(base, ctx, arena))
    return HolderOf(*aa);
  return {};
}

static SelectBaseObject RootBaseObject(const Expr* root, size_t depth,
                                       SimContext& ctx, Arena& arena) {
  const bool kNamed = root->kind == ExprKind::kIdentifier;
  ElementHolder holder;
  if (depth > 0) {
    holder = kNamed ? ElementHolderOf(root->text, ctx)
                    : ElementHolderOfBase(root, ctx, arena);
  }
  if (holder.found) return WithinHolder(holder, depth);
  return {.var = kNamed ? ctx.FindVariable(root->text)
                        : FindMemberAccessVariable(root, ctx, arena),
          .depth = depth};
}

static SelectBaseObject FindSelectBaseObject(const Expr* base, SimContext& ctx,
                                             Arena& arena) {
  size_t depth = 0;
  for (const Expr* p = base;; p = p->base, ++depth) {
    if (p->kind == ExprKind::kIdentifier || p->kind == ExprKind::kMemberAccess)
      return RootBaseObject(p, depth, ctx, arena);
    if (p->kind != ExprKind::kSelect) break;
    if (SelectBaseObject found = CompoundSelectObject(p, depth, ctx, arena);
        found.var != nullptr)
      return found;
  }
  return {};
}

struct SelectRoot {
  const Expr* expr = nullptr;
  size_t depth = 0;
};

static SelectRoot RootOfSelects(const Expr* base) {
  SelectRoot root{base, 0};
  for (; root.expr->kind == ExprKind::kSelect; root.expr = root.expr->base)
    ++root.depth;
  return root;
}

static FieldTarget SelectedClassTarget(SelectRoot root, SimContext& ctx) {
  FieldTarget target;
  if (root.expr->kind == ExprKind::kMemberAccess) {
    target = ResolveFieldTarget(root.expr, ctx);
  } else if (root.expr->kind == ExprKind::kIdentifier) {
    target = ResolveBarePropertyTarget(root.expr->text, ctx);
  }
  if (target.type == nullptr || (target.kind != FieldTarget::Kind::kProperty &&
                                 target.kind != FieldTarget::Kind::kStatic))
    return {};
  return target;
}

static std::optional<PackedLevel> SelectedClassNameLevel(SelectRoot root,
                                                         uint32_t width,
                                                         SimContext& ctx) {
  FieldTarget target = SelectedClassTarget(root, ctx);
  if (target.type == nullptr) return std::nullopt;
  return ClassNameLevel(target.type, target.field, root.depth, width, ctx);
}

static std::optional<PackedLevel> MemberPackedLevel(SelectRoot root,
                                                    SimContext& ctx) {
  const StructFieldInfo* member = ResolveStructMember(root.expr, ctx);
  if (member == nullptr) return std::nullopt;
  size_t unpacked =
      member->unpacked_dims != nullptr ? member->unpacked_dims->size() : 0;
  if (root.depth < unpacked) return std::nullopt;
  return PackedDimsLevel(member->packed_dims, root.depth - unpacked);
}

static std::optional<PackedLevel> SelectBaseLevel(const Expr* base,
                                                  uint32_t width,
                                                  SimContext& ctx,
                                                  Arena& arena) {
  SelectBaseObject obj;
  if (!SelectsOwnProperty(base, ctx))
    obj = FindSelectBaseObject(base, ctx, arena);
  if (obj.var != nullptr) return obj.var->PackedLevelWithin(obj.depth, width);
  if (auto level = CastTypeLevel(base, width, ctx, arena)) return level;
  if (base->kind == ExprKind::kCall) return CallResultLevel(base, width, ctx);
  SelectRoot root = RootOfSelects(base);
  if (auto level = SelectedClassNameLevel(root, width, ctx)) return level;
  return MemberPackedLevel(root, ctx);
}

static PackedRange SelectBaseRange(const Expr* base, uint32_t width,
                                   SimContext& ctx, Arena& arena) {
  auto level = SelectBaseLevel(base, width, ctx, arena);
  return level && level->elem_width == 1 ? level->range
                                         : PackedRange::Implicit(width);
}

PartSelectBits PackedSelectWindow(const Expr* select, uint32_t base_width,
                                  SimContext& ctx, Arena& arena) {
  const Logic4Vec kIdx = EvalExpr(select->index, ctx, arena);
  if (HasUnknownBits(kIdx)) return {};
  PartSelectIndices target{SelectBoundValue(kIdx), SelectBoundValue(kIdx)};
  if (select->index_end != nullptr) {
    target = PartSelectTargetIndices(
        target.first, SelectBoundValue(EvalExpr(select->index_end, ctx, arena)),
        select->is_part_select_plus, select->is_part_select_minus);
  }
  auto level = SelectBaseLevel(select->base, base_width, ctx, arena);
  const uint32_t kElem = level ? level->elem_width : 1;
  PartSelectBits bits = PartSelectStorageBits(
      level ? level->range
            : SelectBaseRange(select->base, base_width, ctx, arena),
      target.first, target.second);
  return {bits.lo * kElem, bits.width * kElem, bits.src_lo * kElem};
}

static uint32_t UnknownBoundPartSelectWidth(const PackedRange& range,
                                            int64_t known_bound,
                                            bool unknown_is_more_significant) {
  int64_t known_off = range.OffsetOf(range.Clamp(known_bound));
  int64_t far_off =
      unknown_is_more_significant ? range.OffsetOf(range.left) : 0;
  return static_cast<uint32_t>(std::max(known_off, far_off) -
                               std::min(known_off, far_off) + 1);
}

static Logic4Vec EvalPackedPartSelect(const Expr* expr, const Logic4Vec& base,
                                      int64_t idx, SimContext& ctx,
                                      Arena& arena) {
  auto end = EvalExpr(expr->index_end, ctx, arena);
  auto range = SelectBaseRange(expr->base, base.width, ctx, arena);
  if (HasUnknownBits(end)) {
    return MakeAllX(arena, UnknownBoundPartSelectWidth(range, idx, false));
  }
  auto target = PartSelectTargetIndices(idx, SelectBoundValue(end),
                                        expr->is_part_select_plus,
                                        expr->is_part_select_minus);
  auto level = SelectBaseLevel(expr->base, base.width, ctx, arena);
  if (level && level->elem_width > 1) {
    int64_t w = level->elem_width;
    int64_t first = level->range.OffsetOf(target.first);
    int64_t second = level->range.OffsetOf(target.second);
    return EvalPartSelect(base, std::min(first, second) * w,
                          std::max(first, second) * w + w - 1, arena);
  }
  return EvalPartSelect(base, range.OffsetOf(target.first),
                        range.OffsetOf(target.second), arena);
}

static uint32_t UnknownIndexPartSelectWidth(const Expr* expr, SimContext& ctx,
                                            Arena& arena) {
  int64_t end_val = SelectBoundValue(EvalExpr(expr->index_end, ctx, arena));
  if (expr->is_part_select_plus || expr->is_part_select_minus) {
    return end_val > 0 ? static_cast<uint32_t>(end_val) : 1;
  }
  auto range = SelectBaseRange(expr->base, 0, ctx, arena);
  return UnknownBoundPartSelectWidth(range, end_val, true);
}

static Logic4Vec EvalUnknownIndexSelect(const Expr* expr, SimContext& ctx,
                                        Arena& arena) {
  Logic4Vec elem;
  if (!expr->index_end && TryCompoundDefaultElem(expr, ctx, arena, elem))
    return elem;
  if (TryClassArrayElementSelect(expr, kBeyondEveryBound, ctx, arena, elem))
    return elem;

  if (expr->index_end) {
    return MakeAllX(arena, UnknownIndexPartSelectWidth(expr, ctx, arena));
  }
  return SelectBaseIs4State(expr, ctx) ? MakeAllX(arena, 1)
                                       : MakeLogic4VecVal(arena, 1, 0);
}

static Logic4Vec EvalStringByteSelect(const Logic4Vec& base_val, uint64_t idx,
                                      Arena& arena) {
  uint32_t nbytes = base_val.width / 8;
  if (idx >= nbytes) return MakeLogic4VecVal(arena, 8, 0);
  uint32_t byte_idx = nbytes - 1 - static_cast<uint32_t>(idx);
  uint32_t word = (byte_idx * 8) / 64;
  uint32_t bit = (byte_idx * 8) % 64;
  uint64_t ch =
      (word < base_val.nwords) ? (base_val.words[word].aval >> bit) & 0xFFU : 0;
  return MakeLogic4VecVal(arena, 8, ch);
}

static bool SelectsSignedElement(const Expr* expr, SimContext& ctx,
                                 Arena& arena) {
  SelectBaseObject obj = FindSelectBaseObject(expr->base, ctx, arena);
  if (obj.var != nullptr) return obj.var->signed_elem_depth == obj.depth;
  return DeclaredOperandType(expr, ctx).type.is_signed;
}

static std::optional<Logic4Vec> TryPackedElementSelect(
    const Expr* expr, int64_t idx, const Logic4Vec& base_val, SimContext& ctx,
    Arena& arena) {
  if (expr->index_end) return std::nullopt;
  auto level = SelectBaseLevel(expr->base, base_val.width, ctx, arena);
  if (!level || level->elem_width <= 1) return std::nullopt;
  uint32_t w = level->elem_width;
  auto range = level->range;
  uint64_t off = range.Contains(idx)
                     ? static_cast<uint64_t>(range.OffsetOf(idx)) * w
                     : base_val.width;
  Logic4Vec elem =
      off < base_val.width
          ? ExtractBitField(arena, base_val, static_cast<uint32_t>(off), w)
      : SelectBaseIs4State(expr, ctx) ? MakeAllX(arena, w)
                                      : MakeLogic4VecVal(arena, w, 0);
  elem.is_signed = SelectsSignedElement(expr, ctx, arena);
  return elem;
}

static Logic4Vec RoundedToSelectFrom(const Logic4Vec& val, int64_t idx,
                                     Arena& arena) {
  if (!val.is_real) return val;
  const int64_t kWidth = std::max<int64_t>(kRoundedRealWidth, idx + 1);
  return ResizeToWidth(RoundedIfReal(val, kRoundedRealWidth, arena),
                       static_cast<uint32_t>(kWidth), arena);
}

static Logic4Vec SelectFromPackedValue(const Expr* expr,
                                       const Logic4Vec& selected,
                                       const Logic4Vec& idx_val,
                                       SimContext& ctx, Arena& arena) {
  uint64_t idx = idx_val.ToUint64();
  if (selected.is_string) return EvalStringByteSelect(selected, idx, arena);
  auto declared_idx = SelectBoundValue(idx_val);
  const Logic4Vec kBaseVal = RoundedToSelectFrom(selected, declared_idx, arena);
  if (expr->index_end)
    return EvalPackedPartSelect(expr, kBaseVal, declared_idx, ctx, arena);
  if (auto elem =
          TryPackedElementSelect(expr, declared_idx, kBaseVal, ctx, arena))
    return *elem;
  auto range = SelectBaseRange(expr->base, kBaseVal.width, ctx, arena);
  Logic4Vec bit =
      range.Contains(declared_idx)
          ? ExtractBitField(arena, kBaseVal,
                            static_cast<uint32_t>(range.OffsetOf(declared_idx)),
                            1)
      : SelectBaseIs4State(expr, ctx) ? MakeAllX(arena, 1)
                                      : MakeLogic4VecVal(arena, 1, 0);
  bit.is_signed = SelectsSignedElement(expr, ctx, arena);
  return bit;
}

static Logic4Vec NonexistentMemberElement(const StructFieldInfo& f,
                                          uint32_t width, SimContext& ctx,
                                          Arena& arena) {
  if (f.nested != nullptr && !f.nested->is_packed)
    return NonexistentAggregateElement(*f.nested, ctx, arena);
  return NonexistentMemberIsZero(f, ctx) ? MakeLogic4VecVal(arena, width, 0)
                                         : MakeAllX(arena, width);
}

static Logic4Vec ArrayMemberElementBits(const StructArrayElementRef& ref,
                                        SimContext& ctx, Arena& arena) {
  if (!ref.in_range)
    return NonexistentMemberElement(*ref.field, ref.width, ctx, arena);
  const Logic4Vec kHolder =
      ref.value != nullptr ? *ref.value : EvalExpr(ref.holder, ctx, arena);
  return ExtractBitField(arena, kHolder, ref.bit_offset, ref.width);
}

static bool TryStructArrayMemberSelect(const Expr* expr, SimContext& ctx,
                                       Arena& arena, Logic4Vec& out) {
  StructArrayElementRef ref;
  if (!ResolveStructArrayElement(expr, ctx, arena, ref)) return false;
  out = ArrayMemberElementBits(ref, ctx, arena);
  if (ref.depth == ref.field->elem_dims.size())
    out = TypedMemberValue(out, ref.field->type_kind, ref.field->is_signed,
                           arena);
  return true;
}

static bool TryPropertyElementOrInstanceSelect(const Expr* expr,
                                               const Logic4Vec& idx_val,
                                               SimContext& ctx, Arena& arena,
                                               Logic4Vec& result) {
  return TryClassArrayElementSelect(expr, SelectBoundValue(idx_val), ctx, arena,
                                    result) ||
         TryInterfaceInstancePathHandle(expr, ctx, arena, result);
}

static Logic4Vec ValueOfSelect(const Expr* expr, SimContext& ctx,
                               Arena& arena) {
  Logic4Vec result;
  if (TryStructArrayMemberSelect(expr, ctx, arena, result)) return result;
  if (expr->index_end == nullptr &&
      NamesOwnArrayProperty(RootOfSelects(expr->base).expr, ctx)) {
    auto idx_val = EvalExpr(expr->index, ctx, arena);
    if (!HasUnknownBits(idx_val) &&
        TryClassArrayElementSelect(expr, SelectBoundValue(idx_val), ctx, arena,
                                   result)) {
      return result;
    }
  }
  if (TryQueueSelect(expr, ctx, arena, result)) return result;
  if (TryAssocSelect(expr, ctx, arena, result)) return result;
  auto idx_val = EvalExpr(expr->index, ctx, arena);
  if (HasUnknownBits(idx_val)) return EvalUnknownIndexSelect(expr, ctx, arena);
  uint64_t idx = idx_val.ToUint64();
  if (TryArrayElementSelect(expr, idx, ctx, arena, result)) return result;
  if (TryCompoundArraySelect(expr, ctx, arena, result)) return result;
  if (TryArraySliceSelect(expr, ctx, arena, result)) return result;
  if (TryPropertyElementOrInstanceSelect(expr, idx_val, ctx, arena, result))
    return result;
  std::optional<ReturnedAggregate> returned;
  auto base_val = EvalWithReturnedAggregate(expr->base, ctx, arena, returned);
  if (returned && expr->index_end == nullptr)
    return ElementOfReturnedSelect(*returned, expr, idx_val, ctx, arena);
  return SelectFromPackedValue(expr, base_val, idx_val, ctx, arena);
}

Logic4Vec EvalSelect(const Expr* expr, SimContext& ctx, Arena& arena) {
  CallResultReceiverScope receiver(expr, ctx, arena);
  const bool kAgainstTag =
      ArrayIsReadAgainstTag(RootOfSelects(expr->base).expr, ctx, arena);
  Logic4Vec value = ValueOfSelect(expr, ctx, arena);
  return kAgainstTag ? MakeAllX(arena, value.width) : value;
}

}  // namespace delta
