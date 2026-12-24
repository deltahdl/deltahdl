#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "parser/ast_type.h"

namespace delta {

class Arena;
struct ArrayInfo;
struct AssocArrayObject;
struct ClassObject;
struct ClassTypeInfo;
struct Expr;
struct Logic4Vec;
struct QueueObject;
class SimContext;
struct StructFieldInfo;
struct StructTypeInfo;
struct Variable;

struct StructArrayElementRef {
  Logic4Vec* value = nullptr;
  Variable* var = nullptr;
  const ClassTypeInfo* owner = nullptr;
  const Expr* holder = nullptr;
  uint32_t holder_width = 0;
  const StructFieldInfo* field = nullptr;
  uint32_t bit_offset = 0;
  uint32_t width = 0;
  size_t depth = 0;
  bool in_range = false;
};

const Expr* MemberChainRoot(const Expr* access, std::string& path);

bool ResolveStructArrayElement(const Expr* select, SimContext& ctx,
                               Arena& arena, StructArrayElementRef& out);

const StructFieldInfo* ResolveStructArrayMember(const Expr* access,
                                                SimContext& ctx);

uint32_t StringMemberLength(const Expr* access, SimContext& ctx);

const StructFieldInfo* MemberArrayOperand(const Expr* e, SimContext& ctx,
                                          size_t& depth);

uint32_t MemberLeafCount(const StructFieldInfo& field, size_t depth);

ArrayInfo MemberArrayShape(const StructFieldInfo& field, size_t depth);

struct MemberArrayPart {
  const StructFieldInfo& field;
  size_t depth;
};

void SplitMemberArray(const MemberArrayPart& part, const Logic4Vec& bits,
                      Arena& arena, std::vector<Logic4Vec>& out);

bool CollectMemberArrayLeaves(const Expr* e, SimContext& ctx, Arena& arena,
                              std::vector<Logic4Vec>& out);

const StructTypeInfo* ContainerElementLayout(const Expr* base, SimContext& ctx);

const StructTypeInfo* MemberStructLayout(const Expr* access, SimContext& ctx);

bool TryContainerElementMember(const Expr* expr, SimContext& ctx, Arena& arena,
                               Logic4Vec& out);

Logic4Vec NonexistentAggregateElement(const StructTypeInfo& layout,
                                      SimContext& ctx, Arena& arena);

struct PackedMemberBits {
  std::string_view prop;
  uint32_t offset = 0;
  uint32_t width = 0;
};

const ClassTypeInfo* HeldObjectClass(const ClassObject* holder,
                                     const ClassTypeInfo* from,
                                     std::string_view name,
                                     const ClassObject* held, SimContext& ctx);

Logic4Vec ReadThroughHandle(const ClassObject& obj, const Expr* access,
                            SimContext& ctx, Arena& arena);

bool PropertyPackedMemberBits(const Expr* access, const ClassObject* obj,
                              SimContext& ctx, PackedMemberBits& out);

const StructTypeInfo* StructLayoutOfOperand(const Expr* e, SimContext& ctx);

QueueObject* ResolveStructDynMember(const Expr* access, SimContext& ctx,
                                    Arena& arena, bool write);

AssocArrayObject* ResolveStructAssocMember(const Expr* access, SimContext& ctx,
                                           Arena& arena, bool write);

const StructFieldInfo* ResolveStructMember(const Expr* access, SimContext& ctx);

const StructFieldInfo* StructMemberField(const Expr* access, SimContext& ctx);

const StructTypeInfo* FieldStructLayout(const StructFieldInfo& member,
                                        SimContext& ctx);

const StructFieldInfo* NamedStructMember(const Expr* access, SimContext& ctx);

bool HoldsMemberOfKind(const StructFieldInfo* field, DataTypeKind kind);

Variable* StructMemberEvent(const Expr* access, SimContext& ctx);

DataTypeKind MemberTypeKind(const StructFieldInfo& f, const SimContext& ctx);

bool MemberIsTwoState(const StructFieldInfo& f, SimContext& ctx);

bool NonexistentMemberIsZero(const StructFieldInfo& f, SimContext& ctx);

const StructTypeInfo* TaggedMemberLayout(const StructTypeInfo& sinfo,
                                         std::string_view member);

struct StaticPropertyRef {
  const ClassTypeInfo* owner = nullptr;
  Logic4Vec* slot = nullptr;
  std::string_view name;
};

bool ResolveStaticPropertyBase(const Expr* base, SimContext& ctx, Arena& arena,
                               StaticPropertyRef& out);

ClassObject* StaticPropertyObject(const StaticPropertyRef& ref, SimContext& ctx,
                                  std::string_view* declared_key);

const StructTypeInfo* StaticPropertyStructLayout(const StaticPropertyRef& ref,
                                                 SimContext& ctx);

bool ResolveStaticHandlePath(const Expr* access, SimContext& ctx, Arena& arena,
                             StaticPropertyRef& ref, std::string& path);

const ClassTypeInfo* NullHandleStaticDeclarer(const Expr* access,
                                              SimContext& ctx, Arena& arena);

bool TryReadDeclaredStatic(const Expr* access, SimContext& ctx, Logic4Vec& out);

bool TryNullHandleStaticMember(const Expr* expr, SimContext& ctx, Arena& arena,
                               Logic4Vec& out);

bool TryStaticHandleMember(const Expr* expr, SimContext& ctx, Arena& arena,
                           Logic4Vec& out);

bool TryStaticStructMember(const Expr* expr, SimContext& ctx, Arena& arena,
                           Logic4Vec& out);

}  // namespace delta
