#include "simulator/element_queue_select.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/assoc_element.h"
#include "simulator/assoc_index.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_array_element_queue.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_class_element_queue.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct RowSearch {
  SimContext& ctx;
  Arena& arena;
  bool allocate;
  std::vector<MissingElementQueue>& missing;
  ClassObject*& owner;
};

QueueObject* NoteMissing(const RowSearch& search,
                         const MissingElementQueue& row) {
  search.missing.push_back(row);
  return row.queue;
}

template <typename Key>
struct KeyedEntries {
  std::map<Key, Logic4Vec>& data;
  std::map<Key, QueueObject*>& queues;
};

template <typename Key>
QueueObject* AssocElementQueue(AssocArrayObject* aa, KeyedEntries<Key> entries,
                               const Key& key, bool allocate, Arena& arena) {
  if (entries.data.count(key) == 0) {
    QueueObject* fresh = DefaultElementQueue(*aa, arena);
    if (!allocate) return fresh;
    entries.data.emplace(key, AssocAllocValue(aa, arena));
    entries.queues[key] = fresh;
    return fresh;
  }
  QueueObject*& q = entries.queues[key];
  if (q == nullptr) q = EmptyElementQueue(*aa, arena);
  return q;
}

void WarnAssocElementMiss(const AssocArrayObject* aa, std::string_view what,
                          const Expr* sel, SimContext& ctx) {
  if (aa->has_default) return;
  std::string name;
  BuildLhsName(sel->base, name);
  ctx.GetDiag().Warning(sel->index->range.start,
                        "associative array '" +
                            std::string(WithoutScopeMark(name)) +
                            "': " + std::string(what),
                        Subclause("7.8.6"));
}

constexpr std::string_view kNoEntry = "read of non-existent index";

QueueObject* OfAssocElement(AssocArrayObject* aa, const Expr* sel,
                            const RowSearch& search) {
  const Logic4Vec kIdx = EvalExpr(sel->index, search.ctx, search.arena);
  if (aa->is_string_key) {
    const std::string kKey = AssocStringKey(kIdx);
    if (!search.allocate && aa->str_data.count(kKey) == 0)
      WarnAssocElementMiss(aa, kNoEntry, sel, search.ctx);
    return AssocElementQueue(
        aa, KeyedEntries<std::string>{aa->str_data, aa->str_element_queues},
        kKey, search.allocate, search.arena);
  }
  if (HasUnknownBits(kIdx)) {
    if (!search.allocate)
      WarnAssocElementMiss(aa, "index contains x/z", sel, search.ctx);
    return NoteMissing(search, {.holder = nullptr,
                                .queue = DefaultElementQueue(*aa, search.arena),
                                .at = {.index = sel->index,
                                       .kind = IndexedKind::kAssoc,
                                       .unknown = true},
                                .appends = false});
  }
  const AssocIndex kKey =
      AssocIntKey(kIdx, aa->is_wildcard, aa->index_width, aa->is_index_signed);
  if (!search.allocate && aa->int_data.count(kKey) == 0)
    WarnAssocElementMiss(aa, kNoEntry, sel, search.ctx);
  return AssocElementQueue(
      aa, KeyedEntries<AssocIndex>{aa->int_data, aa->int_element_queues}, kKey,
      search.allocate, search.arena);
}

QueueObject* OfQueueElement(QueueObject* outer, const Expr* sel,
                            const RowSearch& search) {
  SimContext& ctx = search.ctx;
  const size_t kSize = outer->elements.size();
  bool unknown = false;
  const auto kPos = static_cast<uint64_t>(
      QueueElementIndex(sel->index, outer, ctx, search.arena, &unknown));
  if (!unknown && kPos < kSize)
    return ElementQueueAtPos(outer, kPos, search.arena);
  return NoteMissing(
      search, {.holder = outer,
               .queue = DefaultElementQueue(*outer, search.arena),
               .at = {.index = sel->index,
                      .kind = IndexedKindOf(*outer),
                      .unknown = unknown},
               .appends = !unknown && kPos == kSize && outer->GrowsByWrite()});
}

std::string FixedRootKey(const Expr* root) {
  if (root->kind == ExprKind::kIdentifier) return std::string(root->text);
  return PackageQueueKey(root);
}

QueueObject* OfFixedElement(const Expr* sel, const RowSearch& search) {
  std::string suffix;
  bool unknown = false;
  const Expr* at = sel;
  for (; at->kind == ExprKind::kSelect; at = at->base) {
    const Logic4Vec kIdx = EvalExpr(at->index, search.ctx, search.arena);
    unknown = unknown || HasUnknownBits(kIdx);
    suffix.insert(0, "[" + std::to_string(kIdx.ToUint64()) + "]");
  }
  const std::string kRoot = FixedRootKey(at);
  QueueObject* held = unknown ? nullptr : search.ctx.FindQueue(kRoot + suffix);
  if (held != nullptr) return held;
  const QueueObject* first = search.ctx.FindQueue(
      kRoot + ArrayElementSuffixAt(*search.ctx.FindArrayInfo(kRoot), 0));
  return NoteMissing(search, {.holder = nullptr,
                              .queue = EmptyQueueLike(*first, search.arena),
                              .at = {.index = sel->index,
                                     .kind = IndexedKind::kArray,
                                     .unknown = unknown},
                              .appends = false});
}

QueueObject* OfClassElement(const Expr* sel, const ClassArrayRef& ref,
                            const RowSearch& search) {
  const Logic4Vec kIdx = EvalExpr(sel->index, search.ctx, search.arena);
  const bool kUnknown = HasUnknownBits(kIdx);
  QueueObject* held =
      kUnknown ? nullptr
               : ClassElementQueue(ref, static_cast<int64_t>(kIdx.ToUint64()),
                                   search.arena);
  if (held != nullptr) return held;
  return NoteMissing(
      search,
      {.holder = nullptr,
       .queue = search.arena.Create<QueueObject>(*ref.prop->element_queue),
       .at = {.index = sel->index,
              .kind = IndexedKind::kArray,
              .unknown = kUnknown},
       .appends = false});
}

bool SelectsFixedElementQueue(const Expr* sel, SimContext& ctx) {
  size_t depth = 0;
  const Expr* root = sel;
  for (; root->kind == ExprKind::kSelect; root = root->base) ++depth;
  const std::string kRoot = FixedRootKey(root);
  if (kRoot.empty()) return false;
  const ArrayInfo* info = ctx.FindArrayInfo(kRoot);
  return info != nullptr && info->elements_are_queues &&
         depth == std::max<size_t>(info->dim_sizes.size(), 1);
}

QueueObject* RowOf(const Expr* sel, const RowSearch& search);

QueueObject* OuterQueueOf(const Expr* base, const RowSearch& search) {
  if (base->kind == ExprKind::kSelect) return RowOf(base, search);
  return search.allocate
             ? FindWrittenQueueOfBase(base, search.ctx, search.arena,
                                      &search.owner)
             : FindQueueOfBase(base, search.ctx, search.arena, &search.owner);
}

QueueObject* RowOf(const Expr* sel, const RowSearch& search) {
  if (sel->kind != ExprKind::kSelect || sel->index_end != nullptr)
    return nullptr;
  ClassObject* holder = nullptr;
  if (AssocArrayObject* aa =
          FindAssocArrayOfBase(sel->base, search.ctx, search.arena, &holder);
      aa != nullptr && aa->elements_are_queues) {
    search.owner = holder;
    return OfAssocElement(aa, sel, search);
  }
  if (SelectsFixedElementQueue(sel, search.ctx))
    return OfFixedElement(sel, search);
  ClassArrayRef ref;
  if (ClassArrayOfElementQueues(sel->base, search.ctx, search.arena, ref)) {
    search.owner = ref.obj;
    return OfClassElement(sel, ref, search);
  }
  QueueObject* outer = OuterQueueOf(sel->base, search);
  if (outer == nullptr || !outer->elements_are_queues) return nullptr;
  return OfQueueElement(outer, sel, search);
}

}  // namespace

IndexedKind IndexedKindOf(const QueueObject& queue) {
  return queue.GrowsByWrite() ? IndexedKind::kQueue : IndexedKind::kArray;
}

QueueObject* WrittenElementQueue(const Expr* sel, SimContext& ctx, Arena& arena,
                                 std::vector<MissingElementQueue>& missing,
                                 ClassObject*& owner) {
  return RowOf(sel, {.ctx = ctx,
                     .arena = arena,
                     .allocate = true,
                     .missing = missing,
                     .owner = owner});
}

QueueObject* ElementQueueOfSelect(const Expr* sel, SimContext& ctx,
                                  Arena& arena, bool allocate,
                                  ClassObject** owner) {
  std::vector<MissingElementQueue> missing;
  ClassObject* holder = nullptr;
  QueueObject* queue = RowOf(sel, {.ctx = ctx,
                                   .arena = arena,
                                   .allocate = allocate,
                                   .missing = missing,
                                   .owner = holder});
  if (owner != nullptr) *owner = queue != nullptr ? holder : nullptr;
  return queue;
}

const QueueObject* AssocElementQueueAt(const AssocArrayObject& aa,
                                       const Logic4Vec& key, Arena& arena) {
  const QueueObject* q = nullptr;
  if (aa.is_string_key) {
    auto it = aa.str_element_queues.find(AssocStringKey(key));
    if (it != aa.str_element_queues.end()) q = it->second;
  } else {
    auto it = aa.int_element_queues.find(
        AssocIntKey(key, aa.is_wildcard, aa.index_width, aa.is_index_signed));
    if (it != aa.int_element_queues.end()) q = it->second;
  }
  return q != nullptr ? q : EmptyElementQueue(aa, arena);
}

bool SelectsElementQueue(const Expr* sel, SimContext& ctx, Arena& arena) {
  if (sel == nullptr || sel->kind != ExprKind::kSelect ||
      sel->base == nullptr || sel->index == nullptr ||
      sel->index_end != nullptr) {
    return false;
  }
  if (const AssocArrayObject* aa = FindAssocArrayOfBase(sel->base, ctx, arena))
    return aa->elements_are_queues;
  ClassArrayRef ref;
  if (SelectsFixedElementQueue(sel, ctx) ||
      ClassArrayOfElementQueues(sel->base, ctx, arena, ref))
    return true;
  if (sel->base->kind == ExprKind::kIdentifier &&
      ctx.FindArrayInfo(sel->base->text) != nullptr)
    return false;
  const QueueObject* outer = FindQueueOfBase(sel->base, ctx, arena);
  return outer != nullptr && outer->elements_are_queues;
}

}  // namespace delta
