#pragma once

#include <cstdint>
#include <string>
#include <vector>

#include "simulator/class_object.h"
#include "simulator/eval_class_array.h"
#include "simulator/sim_context_types.h"

namespace delta {

struct Expr;
struct QueueObject;
class SimContext;
class Arena;

QueueObject* ClassElementQueueNamed(const ClassArrayRef& ref,
                                    const std::string& key, Arena& arena);

ClassArrayRef ClassElementQueueRoot(ClassObject* obj,
                                    const ClassTypeInfo* static_owner,
                                    const ClassTypeInfo::PropertyInfo& prop);

QueueObject* ClassElementQueue(const ClassArrayRef& ref, int64_t index,
                               Arena& arena);

QueueObject* ClassPropertyElementQueue(const Expr* sel, SimContext& ctx,
                                       Arena& arena);

bool ClassElementQueueArray(const Expr* e, SimContext& ctx, Arena& arena,
                            ClassArrayRef& out);

std::string ClassElementQueuePrefix(const ClassArrayRef& ref);

ArrayInfo ClassElementQueueInfo(const ClassArrayRef& ref);

std::vector<QueueObject*> ClassElementQueues(const ClassArrayRef& ref,
                                             const ArrayInfo& info,
                                             Arena& arena);

}  // namespace delta
