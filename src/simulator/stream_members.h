#pragma once

#include <cstdint>
#include <vector>

#include "common/types.h"
#include "simulator/class_object.h"

namespace delta {

struct AssocArrayObject;
struct StructFieldInfo;
struct StructTypeInfo;
class Arena;
class SimContext;

struct StreamedKind {
  bool handles = false;
  const StructTypeInfo* layout = nullptr;
  bool skipped = false;
};

struct ObjectMember {
  ClassObject& obj;
  const ClassTypeInfo& level;
  const ClassTypeInfo::PropertyInfo& prop;
};

struct StreamedPiece {
  uint32_t bit_offset = 0;
  uint32_t width = 0;
  const StructFieldInfo* field = nullptr;
  StreamedKind kind = {};
};

const StructTypeInfo* UnpackedLayout(const StructTypeInfo* info);

std::vector<StreamedPiece> StreamedPieces(const StructTypeInfo& layout,
                                          SimContext& ctx);

std::vector<Logic4Vec> PieceValues(const StreamedPiece& piece,
                                   const Logic4Vec& bits, SimContext& ctx);

std::vector<ObjectMember> DataMembersOf(ClassObject& obj);

StreamedKind KindOfMember(const ObjectMember& member, SimContext& ctx);

void CollectAssocValues(const AssocArrayObject& aa, Arena& arena,
                        std::vector<Logic4Vec>& out);

std::vector<Logic4Vec> MemberValues(const ObjectMember& member,
                                    SimContext& ctx);

}  // namespace delta
