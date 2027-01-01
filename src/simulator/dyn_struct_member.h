#pragma once

#include <cstdint>

#include "common/types.h"

namespace delta {

class SimContext;
struct AssocArrayObject;
struct QueueObject;
struct StructFieldInfo;
struct StructMember;

QueueObject* DynMemberQueue(const Logic4Vec& handle, const SimContext& ctx);

QueueObject* DynMemberEmpty(const StructFieldInfo& field, SimContext& ctx);

QueueObject* NewDynMember(const StructFieldInfo& field, Logic4Vec& handle,
                          SimContext& ctx);

QueueObject* DynMemberForWrite(Logic4Vec& holder, uint32_t offset,
                               const StructFieldInfo& field, SimContext& ctx);

bool HoldsAssocMember(const StructMember& m, const SimContext& ctx);

AssocArrayObject* AssocMemberObject(const Logic4Vec& handle,
                                    const SimContext& ctx);

AssocArrayObject* AssocMemberEmpty(const StructFieldInfo& field,
                                   SimContext& ctx);

Logic4Vec AssocMemberHandle(const StructFieldInfo& field,
                            AssocArrayObject* array, SimContext& ctx);

AssocArrayObject* AssocMemberForWrite(Logic4Vec& holder, uint32_t offset,
                                      const StructFieldInfo& field,
                                      SimContext& ctx);

uint64_t NewMemberEvent(SimContext& ctx);

void FillEventMember(Logic4Vec& holder, uint32_t offset,
                     const StructFieldInfo& field, SimContext& ctx);

void InitHandleMember(Logic4Vec& holder, uint32_t offset,
                      const StructFieldInfo& field, SimContext& ctx);

}  // namespace delta
