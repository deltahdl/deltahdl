#pragma once

#include <cstddef>
#include <string_view>
#include <vector>

#include "simulator/eval_class_array.h"

namespace delta {

struct ArrayInfo;
struct AssocArrayObject;
struct ClassObject;
struct Expr;
struct Logic4Vec;
struct QueueObject;
struct Stmt;
class SimContext;
class Arena;

QueueObject* ElementQueueOfSelect(const Expr* sel, SimContext& ctx,
                                  Arena& arena, bool allocate,
                                  ClassObject** owner = nullptr);

const QueueObject* AssocElementQueueAt(const AssocArrayObject& aa,
                                       const Logic4Vec& key, Arena& arena);

bool SelectsElementQueue(const Expr* sel, SimContext& ctx, Arena& arena);

QueueObject* ElementQueueFromItem(const QueueObject* outer, const Expr* item,
                                  SimContext& ctx, Arena& arena);

QueueObject* AssocElementQueueFromItem(const AssocArrayObject& aa,
                                       const Expr* item, SimContext& ctx,
                                       Arena& arena);

const QueueObject* ElementQueueOrDefault(const QueueObject& outer, size_t pos,
                                         Arena& arena);

void CopyElementQueues(const QueueObject& src, QueueObject* dst, Arena& arena);

QueueObject* CopyOfQueue(const QueueObject& q, Arena& arena);

void ReplaceQueueContents(QueueObject* dst, const QueueObject& src,
                          Arena& arena);

void BindElementQueueIterator(const QueueObject& outer, size_t pos,
                              std::string_view iter_name, SimContext& ctx,
                              Arena& arena);

bool FillQueueOfQueues(QueueObject* q, const Expr* source, SimContext& ctx,
                       Arena& arena);

bool CollectRowsOfQueues(const Expr* source, SimContext& ctx, Arena& arena,
                         std::vector<Logic4Vec>& out);

bool FillElementArrayByKey(QueueObject* q, const Expr* pattern, SimContext& ctx,
                           Arena& arena);

std::vector<QueueObject*> ConcatElementQueues(const QueueObject& leaf,
                                              const Expr* rhs, SimContext& ctx,
                                              Arena& arena);

bool TryElementQueueSubarrayAssign(const Stmt* stmt, SimContext& ctx,
                                   Arena& arena);

bool TryElementQueueArrayAssign(const Stmt* stmt, SimContext& ctx,
                                Arena& arena);

bool InitClassElementQueues(const ClassArrayRef& ref, const Expr* init,
                            SimContext& ctx, Arena& arena);

QueueObject* ElementQueueAtPos(QueueObject* outer, size_t pos, Arena& arena);

QueueObject* DefaultElementQueue(const QueueObject& outer, Arena& arena);

QueueObject* DefaultElementQueue(const AssocArrayObject& aa, Arena& arena);

QueueObject* EmptyElementQueue(const AssocArrayObject& aa, Arena& arena);

std::vector<const QueueObject*> RowsOfAssoc(const AssocArrayObject& aa);

QueueObject* EmptyQueueLike(const QueueObject& sibling, Arena& arena);

bool TryCopyElementQueueToArray(const Stmt* stmt, const ArrayInfo& dst,
                                SimContext& ctx, Arena& arena);

bool NarrowToSlice(const Expr* sel, SimContext& ctx, Arena& arena,
                   ArrayInfo& info);

}  // namespace delta
