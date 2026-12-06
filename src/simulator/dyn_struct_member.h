#pragma once

#include <cstdint>
#include <vector>

#include "common/types.h"

namespace delta {

class Arena;
class SimContext;
struct AssocArrayObject;
struct QueueObject;
struct StructFieldInfo;
struct StructMember;

QueueObject* DynMemberQueue(const Logic4Vec& handle);
std::vector<const QueueObject*> DynMemberQueues();

QueueObject* DynMemberEmpty(const StructFieldInfo& field);

QueueObject* NewDynMember(const StructFieldInfo& field, Logic4Vec& handle,
                          Arena& arena);

QueueObject* DynMemberForWrite(Logic4Vec& holder, uint32_t offset,
                               const StructFieldInfo& field, Arena& arena);

bool HoldsAssocMember(const StructMember& m, const SimContext& ctx);

AssocArrayObject* AssocMemberObject(const Logic4Vec& handle);

AssocArrayObject* AssocMemberEmpty(const StructFieldInfo& field,
                                   SimContext& ctx);

AssocArrayObject* AssocMemberForWrite(Logic4Vec& holder, uint32_t offset,
                                      const StructFieldInfo& field,
                                      SimContext& ctx);

uint64_t NewMemberEvent(SimContext& ctx);

void FillEventMember(Logic4Vec& holder, uint32_t offset,
                     const StructFieldInfo& field, SimContext& ctx);

void InitHandleMember(Logic4Vec& holder, uint32_t offset,
                      const StructFieldInfo& field, SimContext& ctx);

}  // namespace delta
