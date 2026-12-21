#ifndef DELTA_SIMULATOR_BLOCK_ENUMS_H_
#define DELTA_SIMULATOR_BLOCK_ENUMS_H_

#include <functional>
#include <string>

#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/sim_context_types.h"

namespace delta {

class Arena;
struct ModuleItem;
struct RtlirDesign;
struct RtlirModule;
class SimContext;

std::string WrittenEnumKey(const DataType& enumeration);

DataType StackedOnNamedType(const DataType& use, const DataType& named);

void RegisterBlockEnumTypes(const RtlirModule* mod, const RtlirDesign* design,
                            SimContext& ctx, Arena& arena);

void RegisterDesignBlockEnumTypes(const RtlirDesign& design, SimContext& ctx,
                                  Arena& arena);

using EnumMemberVisitor =
    std::function<void(const EnumMemberInfo&, const EnumTypeInfo&)>;

void ForEachBlockEnumMember(const Stmt* stmt, SimContext& ctx,
                            const EnumMemberVisitor& fn);

void ForEachFormalEnumMember(const ModuleItem& subroutine, SimContext& ctx,
                             const EnumMemberVisitor& fn);

}  // namespace delta

#endif
