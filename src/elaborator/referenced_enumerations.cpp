#include "elaborator/referenced_enumerations.h"

#include <algorithm>
#include <format>
#include <string>
#include <string_view>
#include <tuple>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/type_eval.h"
#include "parser/ast_type.h"

namespace delta {

static bool RefersToAnEnumeration(const DataType& type) {
  return type.kind == DataTypeKind::kEnum && TakesTheTypeOfAnExpression(type);
}

static std::vector<RtlirEnumMember> MembersReferredTo(
    const RtlirModule& mod, const DataType& type,
    const EnumReferenceScope& scope) {
  for (const auto& [kKey, kMembers] : mod.enum_types) {
    if (std::ranges::any_of(kMembers, [&type](const RtlirEnumMember& member) {
          return SameEnumeration(*member.enumeration, type);
        }))
      return kMembers;
  }
  return FoldEnumMembers(type.enum_members, scope.constants, scope.arena);
}

const std::vector<RtlirEnumMember>* EnumerationNamed(const RtlirModule& mod,
                                                     std::string_view key) {
  auto referenced = mod.referenced_enum_types.find(key);
  if (referenced != mod.referenced_enum_types.end())
    return &referenced->second.members;
  auto declared = mod.enum_types.find(key);
  return declared != mod.enum_types.end() ? &declared->second : nullptr;
}

bool SameEnumeration(const DataType& a, const DataType& b) {
  const SourceLoc& at = a.decl_loc;
  const SourceLoc& other = b.decl_loc;
  return std::tie(at.file_id, at.line, at.column) ==
         std::tie(other.file_id, other.line, other.column);
}

void NameReferencedEnumeration(RtlirModule& mod, std::string_view name,
                               const DataType& type,
                               const EnumReferenceScope& scope) {
  if (!RefersToAnEnumeration(type)) return;
  mod.referenced_enum_types.insert_or_assign(
      name, RtlirReferencedEnum{
                .members = MembersReferredTo(mod, type, scope),
                .width = EvalTypeWidth(EnumArrayElement(type), scope.typedefs,
                                       scope.constants),
                .is_4state = Is4stateType(type, scope.typedefs),
                .is_signed = IsSignedType(type, scope.typedefs)});
}

std::string_view RecordReferencedEnumeration(RtlirModule& mod,
                                             const DataType& type,
                                             const EnumReferenceScope& scope) {
  if (!RefersToAnEnumeration(type)) return {};
  const SourceLoc& at = type.decl_loc;
  const std::string_view kKey = *scope.arena.Create<std::string>(
      std::format("type@{}.{}.{}", at.file_id, at.line, at.column));
  NameReferencedEnumeration(mod, kKey, type, scope);
  return kKey;
}

}  // namespace delta
