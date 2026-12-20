#pragma once

#include <string_view>

#include "elaborator/rtlir_scopes.h"

namespace delta {

struct RtlirModule;
struct RtlirNet;
struct RtlirParamDecl;
struct RtlirVariable;

struct NearestDeclaration {
  const RtlirLoopIndex* loop_index = nullptr;
  const RtlirParamDecl* param = nullptr;
  const RtlirVariable* variable = nullptr;
  const RtlirNet* net = nullptr;
  const RtlirBlockType* type = nullptr;
  const RtlirImportedName* imported = nullptr;
};

bool NamesAType(const NearestDeclaration& named);
bool NamesAValue(const NearestDeclaration& named);

void RecordBlockType(std::string_view name, const GenBlockPrefixes& blocks,
                     RtlirModule& mod);

std::string_view StoredName(const NearestDeclaration& named,
                            std::string_view written);

const RtlirParamDecl* NearestParam(std::string_view name,
                                   const RtlirModule& mod,
                                   const GenBlockPrefixes& blocks);

NearestDeclaration NearestDeclarationOf(std::string_view name,
                                        const RtlirModule& mod,
                                        const GenBlockPrefixes& blocks);

}  // namespace delta
