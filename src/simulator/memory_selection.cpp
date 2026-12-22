#include "simulator/memory_selection.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/assoc_index.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

namespace {

constexpr int64_t kFarPosition = 0x100'0000'0000;

struct MemoryExtent {
  int64_t low;
  int64_t high;
  uint32_t width;
  bool is_4state;
};

std::optional<MemoryExtent> PropertyExtent(const Expr* array,
                                           const MemoryTask& task) {
  ClassArrayRef ref;
  if (!ResolveClassArray(array, task.ctx, task.arena, ref)) return std::nullopt;
  return MemoryExtent{.low = ref.lo,
                      .high = ref.lo + static_cast<int64_t>(ref.size) - 1,
                      .width = ref.prop->width,
                      .is_4state = ref.prop->is_4state};
}

std::optional<MemoryExtent> QueueExtent(const Expr* array,
                                        const MemoryTask& task) {
  const QueueObject* queue = FindQueueOfBase(array, task.ctx, task.arena);
  if (queue == nullptr) return std::nullopt;
  const auto kSize = static_cast<int64_t>(queue->elements.size());
  return MemoryExtent{.low = queue->index_lo,
                      .high = queue->index_lo + kSize - 1,
                      .width = queue->elem_width,
                      .is_4state = queue->is_4state};
}

std::optional<MemoryExtent> DeclaredExtent(const Expr* array,
                                           const MemoryTask& task) {
  size_t depth = 0;
  const Expr* root = array;
  for (; root->kind == ExprKind::kSelect; root = root->base) ++depth;
  const ArrayInfo* info =
      task.ctx.FindArrayInfo(ArrayRootKey(root, task.arena));
  if (info == nullptr) return std::nullopt;
  const bool kOneDimension = info->dim_sizes.empty();
  if (depth >= (kOneDimension ? 1 : info->dim_sizes.size()))
    return std::nullopt;
  const auto kLow =
      static_cast<int32_t>(kOneDimension ? info->lo : info->dim_los[depth]);
  const int64_t kSize = kOneDimension ? info->size : info->dim_sizes[depth];
  return MemoryExtent{.low = kLow,
                      .high = kLow + kSize - 1,
                      .width = info->elem_width,
                      .is_4state = info->is_4state};
}

std::optional<MemoryExtent> MemberExtent(const Expr* array,
                                         const MemoryTask& task) {
  size_t depth = 0;
  const StructFieldInfo* field = MemberArrayOperand(array, task.ctx, depth);
  if (field == nullptr) return std::nullopt;
  const PackedRange& dimension = field->elem_dims[depth];
  return MemoryExtent{.low = dimension.LowIndex(),
                      .high = dimension.HighIndex(),
                      .width = field->width / MemberLeafCount(*field, 0),
                      .is_4state = !MemberIsTwoState(*field, task.ctx)};
}

std::optional<MemoryExtent> ExtentOf(const Expr* array,
                                     const MemoryTask& task) {
  if (auto property = PropertyExtent(array, task)) return property;
  if (auto queue = QueueExtent(array, task)) return queue;
  if (auto declared = DeclaredExtent(array, task)) return declared;
  return MemberExtent(array, task);
}

struct SliceBounds {
  int64_t low;
  int64_t high;
};

int64_t SlicePosition(const Logic4Vec& value) {
  return std::clamp(SelectBoundValue(value), -kFarPosition, kFarPosition);
}

SliceBounds BoundsOfSlice(const Expr& slice, int64_t last,
                          const MemoryTask& task) {
  task.ctx.PushScope();
  task.ctx.CreateLocalVariable("$", 32)->value =
      AssocIndex(last).ToVec(task.arena, 32, true);
  const Logic4Vec kFirst = EvalExpr(slice.index, task.ctx, task.arena);
  const Logic4Vec kSecond = EvalExpr(slice.index_end, task.ctx, task.arena);
  task.ctx.PopScope();
  if (HasUnknownBits(kFirst) || HasUnknownBits(kSecond))
    return {.low = 0, .high = -1};
  const int64_t kFrom = SlicePosition(kFirst);
  const int64_t kTo = SlicePosition(kSecond);
  if (slice.is_part_select_plus) return {.low = kFrom, .high = kFrom + kTo - 1};
  if (slice.is_part_select_minus)
    return {.low = kFrom - kTo + 1, .high = kFrom};
  return {.low = std::min(kFrom, kTo), .high = std::max(kFrom, kTo)};
}

void ReportName(const MemoryTask& task, const Expr& name,
                std::string_view fault, Subclause clause) {
  task.ctx.GetDiag().Error(name.range.start,
                           std::format("{}: {}", task.name, fault), clause);
}

bool SlicesAHigherDimension(const Expr* array) {
  for (; array->kind == ExprKind::kSelect; array = array->base) {
    if (array->index_end != nullptr) return true;
  }
  return false;
}

const EnumTypeInfo* EnumerationOf(const Expr* array, uint32_t width,
                                  const MemoryTask& task) {
  while (array->kind == ExprKind::kSelect) array = array->base;
  const EnumTypeInfo* type = EnumTypeOfExpr(array, task.ctx, task.arena);
  return type != nullptr && type->width == width ? type : nullptr;
}

NamedMemory AssociativeMemory(const AssocArrayObject& assoc) {
  NamedMemory memory;
  memory.assoc = &assoc;
  memory.is_wildcard = assoc.is_wildcard;
  memory.is_index_signed = assoc.is_index_signed;
  memory.index_width = assoc.index_width;
  memory.width = assoc.elem_width;
  memory.is_4state = assoc.is_4state;
  return memory;
}

NamedMemory IndexedMemory(const Expr& name, const MemoryExtent& extent,
                          const MemoryTask& task) {
  NamedMemory memory;
  int64_t low = extent.low;
  int64_t high = extent.high;
  memory.is_slice = name.index_end != nullptr;
  if (memory.is_slice) {
    const SliceBounds kSlice = BoundsOfSlice(name, extent.high, task);
    low = std::max(low, kSlice.low);
    high = std::min(high, kSlice.high);
  }
  memory.low = low;
  memory.high = high;
  memory.width = extent.width;
  memory.is_4state = extent.is_4state;
  return memory;
}

bool HasIntegralIndex(const AssocArrayObject& assoc) {
  return !assoc.is_string_key && assoc.index_class.empty();
}

std::optional<NamedMemory> ResolveMemoryName(const MemoryTask& task,
                                             Expr* name) {
  Expr* array = name->index_end != nullptr ? name->base : name;
  if (SlicesAHigherDimension(array)) {
    ReportName(task, *name,
               "a higher-order dimension must be indexed, not sliced",
               task.clause);
    return std::nullopt;
  }
  NamedMemory memory;
  if (const AssocArrayObject* assoc =
          FindAssocArrayOfBase(array, task.ctx, task.arena)) {
    if (!HasIntegralIndex(*assoc)) {
      ReportName(task, *name,
                 "associative array index must be of an integral type",
                 task.index_clause);
      return std::nullopt;
    }
    memory = AssociativeMemory(*assoc);
  } else {
    const std::optional<MemoryExtent> kExtent = ExtentOf(array, task);
    if (!kExtent.has_value()) {
      ReportName(task, *name,
                 array->kind == ExprKind::kSelect
                     ? "memory_name resolves to a single element, not an array"
                     : "memory_name is not an unpacked array",
                 task.clause);
      return std::nullopt;
    }
    memory = IndexedMemory(*name, *kExtent, task);
  }
  memory.array = array;
  memory.enumeration = EnumerationOf(array, memory.width, task);
  return memory;
}

std::optional<AssocIndex> AddressGiven(const Expr* argument,
                                       const NamedMemory& memory,
                                       const MemoryTask& task) {
  if (argument == nullptr) return std::nullopt;
  return memory.AddressOfArgument(EvalExpr(argument, task.ctx, task.arena));
}

bool LiesOutside(const std::optional<AssocIndex>& address,
                 const NamedMemory& memory, Arena& arena) {
  return address.has_value() && !memory.Holds(*address, arena);
}

}  // namespace

MemoryTask MemoryTaskOf(const Expr& call, SimContext& ctx, Arena& arena) {
  const bool kDumps = call.callee.starts_with("$writemem");
  return {.ctx = ctx,
          .arena = arena,
          .name = call.callee,
          .loc = call.range.start,
          .is_hex = call.callee.ends_with('h'),
          .clause = kDumps ? Subclause("21.5") : Subclause("21.4"),
          .index_clause = kDumps ? Subclause("21.5.3") : Subclause("21.4.1")};
}

MemoryRequest MemoryRequestOf(const Expr& call, size_t memory_at) {
  const auto kArgument = [&call](size_t at) {
    return at < call.args.size() ? call.args[at] : nullptr;
  };
  return {.memory = call.args[memory_at],
          .start = kArgument(memory_at + 1),
          .finish = kArgument(memory_at + 2)};
}

Logic4Vec NamedMemory::IndexAt(const AssocIndex& address, Arena& arena) const {
  return is_wildcard ? address.ToSignedVec(arena)
                     : address.ToVec(arena, index_width, is_index_signed);
}

bool NamedMemory::Holds(const AssocIndex& address, Arena& arena) const {
  if (assoc == nullptr) return !(address < low) && !(high < address);
  return AssocIndex::Of(IndexAt(address, arena), is_wildcard, index_width,
                        is_index_signed) == address;
}

AssocIndex NamedMemory::AddressOfArgument(const Logic4Vec& value) const {
  if (assoc == nullptr)
    return AssocIndex::Of(value, false, value.width, value.is_signed);
  return AssocIndex::Of(value, is_wildcard, index_width, is_index_signed);
}

AssocIndex NamedMemory::AddressInText(const Logic4Vec& value) const {
  AssocIndex written = AssocIndex::Of(value, true, value.width, false);
  if (assoc == nullptr ||
      AssocIndex::Of(value, is_wildcard, index_width, false) != written)
    return written;
  return AssocIndex::Of(value, is_wildcard, index_width, is_index_signed);
}

bool MemoryRange::Before(const AssocIndex& address) const {
  if (!start.has_value()) return false;
  return down ? *start < address : address < *start;
}

bool MemoryRange::Past(const AssocIndex& address) const {
  if (!finish.has_value()) return false;
  return down ? address < *finish : *finish < address;
}

std::optional<MemorySelection> SelectMemory(const MemoryTask& task,
                                            const MemoryRequest& request) {
  const std::optional<NamedMemory> kMemory =
      ResolveMemoryName(task, request.memory);
  if (!kMemory.has_value()) return std::nullopt;
  MemoryRange range;
  range.start = AddressGiven(request.start, *kMemory, task);
  range.finish = AddressGiven(request.finish, *kMemory, task);
  range.down = range.start.has_value() && range.finish.has_value() &&
               *range.finish < *range.start;
  if (kMemory->is_slice && (LiesOutside(range.start, *kMemory, task.arena) ||
                            LiesOutside(range.finish, *kMemory, task.arena))) {
    task.ctx.GetDiag().Error(
        task.loc,
        std::format("{}: start/finish address outside the slice bounds",
                    task.name),
        Subclause("21.4"));
    return std::nullopt;
  }
  return MemorySelection{.memory = *kMemory, .range = range};
}

Logic4Vec TransferMemory(const Expr& call, SimContext& ctx, Arena& arena,
                         const MemoryTransfer& transfer) {
  const MemoryTask kTask = MemoryTaskOf(call, ctx, arena);
  const LhsIndexPin kPin(call.args[1], ctx, arena);
  const std::optional<MemorySelection> kSelection =
      SelectMemory(kTask, MemoryRequestOf(call, 1));
  if (kSelection.has_value()) transfer(kTask, *kSelection, *call.args[0]);
  return MakeLogic4VecVal(arena, 1, 0);
}

MemoryWords::MemoryWords(const MemoryTask& task, const NamedMemory& memory)
    : task_(task), memory_(memory) {
  AddLevel(memory.array);
  if (memory.assoc != nullptr) return;
  Point(0, memory.IndexAt(memory.low, task.arena));
  for (auto inner = ExtentOf(levels_.back().select, task); inner.has_value();
       inner = ExtentOf(levels_.back().select, task)) {
    AddLevel(levels_.back().select);
    PointWithin(levels_.size() - 1, inner->low);
  }
}

MemoryWords::~MemoryWords() {
  for (const Level& level : levels_)
    task_.ctx.ClearDeferredArgSnapshot(level.index);
}

void MemoryWords::AddLevel(Expr* array) {
  auto* index = task_.arena.Create<Expr>();
  index->kind = ExprKind::kIntegerLiteral;
  index->range = array->range;
  auto* select = task_.arena.Create<Expr>();
  select->kind = ExprKind::kSelect;
  select->range = array->range;
  select->base = array;
  select->index = index;
  levels_.push_back({.select = select, .index = index});
}

void MemoryWords::Point(size_t level, const Logic4Vec& index) {
  Expr* written = levels_[level].index;
  written->int_val = index.ToUint64();
  task_.ctx.SetDeferredArgSnapshot(written, index);
}

void MemoryWords::PointWithin(size_t level, int64_t index) {
  Point(level, AssocIndex(index).ToVec(task_.arena, 32, true));
}

bool MemoryWords::Visit(const AssocIndex& address, const WordVisitor& visit) {
  Point(0, memory_.IndexAt(address, task_.arena));
  return VisitWithin(1, visit);
}

bool MemoryWords::VisitWithin(size_t level, const WordVisitor& visit) {
  const Expr* outer = levels_[level - 1].select;
  if (level == levels_.size()) return visit(outer);
  constexpr MemoryExtent kOneWord{
      .low = 0, .high = 0, .width = 0, .is_4state = false};
  const MemoryExtent kInner = ExtentOf(outer, task_).value_or(kOneWord);
  for (int64_t index = kInner.low; index <= kInner.high; ++index) {
    PointWithin(level, index);
    if (!VisitWithin(level + 1, visit)) return false;
  }
  return true;
}

}  // namespace delta
