#include "simulator/eval_array_element_assoc.h"

#include <map>
#include <string>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/assoc_element.h"
#include "simulator/assoc_index.h"
#include "simulator/element_queue_select.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context_types.h"
#include "simulator/written_queue.h"

namespace delta {

namespace {

template <typename Key>
struct KeyedAssocs {
  std::map<Key, Logic4Vec>& data;
  std::map<Key, AssocArrayObject*>& assocs;
};

const AssocArrayObject& FreshInner(const AssocArrayObject& outer) {
  return outer.default_element_assoc != nullptr ? *outer.default_element_assoc
                                                : *outer.element_assoc;
}

template <typename Key>
AssocArrayObject* ElementAssoc(AssocArrayObject* outer,
                               KeyedAssocs<Key> entries, const Key& key,
                               bool allocate, Arena& arena) {
  if (entries.data.count(key) == 0) {
    if (!allocate) return arena.Create<AssocArrayObject>(FreshInner(*outer));
    entries.data.emplace(key, AssocAllocValue(outer, arena));
    entries.assocs.erase(key);
  }
  AssocArrayObject*& inner = entries.assocs[key];
  if (inner == nullptr)
    inner = arena.Create<AssocArrayObject>(FreshInner(*outer));
  return inner;
}

}  // namespace

AssocArrayObject* ElementAssocAt(AssocArrayObject* outer, const Logic4Vec& idx,
                                 bool allocate, Arena& arena) {
  if (outer->is_string_key) {
    return ElementAssoc(
        outer,
        KeyedAssocs<std::string>{outer->str_data, outer->str_element_assocs},
        AssocStringKey(idx), allocate, arena);
  }
  if (HasUnknownBits(idx))
    return arena.Create<AssocArrayObject>(FreshInner(*outer));
  AssocIndex key = AssocIntKey(idx, outer->is_wildcard, outer->index_width,
                               outer->is_index_signed);
  return ElementAssoc(
      outer,
      KeyedAssocs<AssocIndex>{outer->int_data, outer->int_element_assocs}, key,
      allocate, arena);
}

AssocArrayObject* ElementAssocOfSelect(const Expr* sel, SimContext& ctx,
                                       Arena& arena, bool allocate,
                                       ClassObject** owner) {
  if (sel->kind != ExprKind::kSelect || sel->index_end != nullptr)
    return nullptr;
  AssocArrayObject* outer = FindAssocArrayOfBase(sel->base, ctx, arena, owner);
  if (outer == nullptr || outer->element_assoc == nullptr) return nullptr;
  const Logic4Vec kIdx = EvalExpr(sel->index, ctx, arena);
  if (allocate && HasUnknownBits(kIdx)) {
    WarnWriteIgnored(
        {.index = sel->index, .kind = IndexedKind::kAssoc, .unknown = true},
        ctx);
  }
  return ElementAssocAt(outer, kIdx, allocate, arena);
}

}  // namespace delta
