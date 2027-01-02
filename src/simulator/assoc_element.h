#pragma once

#include <cstdint>
#include <string>

#include "common/types.h"

namespace delta {

struct DataType;
enum class DataTypeKind : uint8_t;
enum class ElementKind : uint8_t;
struct Expr;
struct AssocArrayObject;
struct StructTypeInfo;
class SimContext;
class Arena;

bool IsPackedLayout(const StructTypeInfo& layout);

DataTypeKind AssocElementKindOf(const DataType& type, const SimContext& ctx);

DataTypeKind AssocConstantKindOf(const DataType& type, const SimContext& ctx);

ElementKind StoredKindOf(DataTypeKind kind, const StructTypeInfo* layout);

ElementKind DeclaredElementKind(const DataType& type, SimContext& ctx);

ElementKind ConstantElementKind(const DataType& type, SimContext& ctx);

bool IntegralElementIs4State(const DataType& type, bool otherwise,
                             SimContext& ctx);

bool ElementStartsAtX(const DataType& type, bool holds_handles,
                      SimContext& ctx);

void RecordAssocElementType(AssocArrayObject* aa, DataTypeKind kind,
                            const StructTypeInfo* layout);

void ShareAssocElementType(AssocArrayObject* to, const AssocArrayObject& from);

const StructTypeInfo* AssocPatternLayout(const AssocArrayObject& aa);

const StructTypeInfo* LayoutOfWholeElement(const StructTypeInfo* layout,
                                           uint32_t elem_width);

Logic4Vec AssocStoredValue(const AssocArrayObject& aa, const Logic4Vec& value,
                           Arena& arena);

std::string AssocKeyText(const AssocArrayObject& aa, const Logic4Vec& index,
                         Arena& arena);

Logic4Vec AssocAllocValue(const AssocArrayObject* aa, Arena& arena);

Logic4Vec* AssocEntryForWrite(const Expr* sel, SimContext& ctx, Arena& arena);

bool TryWriteAssocMemberField(const Expr* lhs, const Logic4Vec& rhs_val,
                              SimContext& ctx, Arena& arena);

bool TryWriteAssocElementBits(const Expr* lhs, const Logic4Vec& rhs_val,
                              SimContext& ctx, Arena& arena);

void AllocateAssocEntryForModify(const Expr* lhs, SimContext& ctx,
                                 Arena& arena);

}  // namespace delta
