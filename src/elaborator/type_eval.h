#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/packed_range.h"
#include "elaborator/const_eval.h"
#include "parser/ast_type.h"

namespace delta {

struct DataType;
struct TypeOrigin;
enum class DataTypeKind : uint8_t;
class Arena;
struct PackageDecl;
struct ClassDecl;
struct CompilationUnit;
struct ModuleItem;

using TypedefMap = std::unordered_map<std::string_view, DataType>;

void ResolveNestedAggregateTypes(DataType& dt, const TypedefMap& typedefs,
                                 Arena& arena, const ScopeMap* scope = nullptr);

struct HandleTypeNames {
  const std::unordered_set<std::string_view>& classes;
  const std::unordered_set<std::string_view>& covergroups;
};

void SizeClassHandleMembers(DataType& dt, const TypedefMap& typedefs,
                            const HandleTypeNames& names,
                            std::string_view scope = {});

void SizeNestedClassHandleMembers(DataType& dt, const TypedefMap& typedefs,
                                  const HandleTypeNames& names, Arena& arena,
                                  std::string_view scope = {});

void SizeTypedefClassHandleMembers(TypedefMap& typedefs,
                                   const HandleTypeNames& names, Arena& arena);

const DataType* ResolvedAggregateType(const DataType& dtype,
                                      const TypedefMap& typedefs,
                                      const ScopeMap& scope, Arena& arena);

const DataType* NamedPackedVectorType(const DataType& dtype,
                                      const TypedefMap& typedefs, Arena& arena);

void FoldMemberDims(DataType& type, const ScopeMap& scope, Arena& arena);

void FoldTypeDims(DataType& type, const ScopeMap& scope, Arena& arena);

void FoldEnumValues(DataType& type, const ScopeMap& scope, Arena& arena);

void FoldUnpackedDims(std::vector<Expr*>& dims, const ScopeMap& scope,
                      Arena& arena);

uint32_t PackedDimProduct(const DataType& dtype);

uint32_t PackedDimProduct(const DataType& dtype, const ScopeMap& scope);

uint32_t EvalTypeWidth(const DataType& dtype);

DataType EnumArrayElement(const DataType& dtype);

bool IsStringType(const DataType& type, const TypedefMap& typedefs);

bool ResolvesToRealType(const DataType& type, const TypedefMap& typedefs);

bool IsTypeKeyword(std::string_view key);

inline constexpr uint32_t kStringMemberHandleWidth = 64;

inline constexpr uint32_t kDynamicMemberHandleWidth = 64;

inline constexpr uint32_t kClassMemberHandleWidth = 64;

inline constexpr uint32_t kEventMemberHandleWidth = 64;

inline constexpr uint32_t kVirtualInterfaceMemberHandleWidth = 64;

struct StructMember;
uint32_t EvalStructMemberWidth(const StructMember& m);
uint32_t HandleMemberWidth(DataTypeKind kind);
uint32_t UnpackedMemberCount(const StructMember& m);
bool IsDynamicArrayMember(const StructMember& m);
bool IsAssocArrayMember(const StructMember& m,
                        const TypedefMap* typedefs = nullptr);
uint32_t StructMemberStorageWidth(const StructMember& m);
std::vector<PackedRange> UnpackedMemberDims(const StructMember& m);
uint32_t EvalStructMemberWidth(const StructMember& m,
                               const TypedefMap& typedefs);
uint32_t NamedMemberWidthIn(const StructMember& m, const DataType& named,
                            const TypedefMap& typedefs, const ScopeMap& scope);
uint32_t StructMemberStorageWidth(const StructMember& m,
                                  const TypedefMap& typedefs);
uint32_t CombinedMemberWidth(
    const DataType& dtype,
    const std::function<uint32_t(const StructMember&)>& member_width);
uint32_t EvalStructOrUnionWidth(const DataType& dtype,
                                const TypedefMap& typedefs);
uint32_t FoldedMembersWidth(const DataType& dtype, const TypedefMap& typedefs,
                            const ScopeMap& scope);

std::vector<std::string_view> OuterScopePrefixes(const DataType& dt);

std::string TypeChainKey(const DataType& type);

const std::vector<DataType>& ArgumentsOfLastName(const DataType& type);

const DataType* FindNamedType(const DataType& dtype,
                              const TypedefMap& typedefs);

std::optional<DataType> ThroughBoundPrefix(const DataType& dtype,
                                           const TypedefMap& typedefs);

std::string ThroughTypedefPrefixes(std::string key, const TypedefMap& typedefs);

void RecordTypedef(TypedefMap& typedefs, std::string_view name,
                   const DataType& type);

DataType InPackageScope(const DataType& type, const PackageDecl& package);

std::string_view ImportedTypeSource(const std::vector<ModuleItem*>& items,
                                    std::size_t end, std::string_view name,
                                    const CompilationUnit& unit);

DataType InUnitScope(const DataType& type, const CompilationUnit& unit);

DataType InPackageScopeAt(const DataType& type, const PackageDecl& package,
                          std::size_t end, const CompilationUnit& unit);

DataType EnumBaseType(const DataType& enumeration);

DataType InClassScope(const DataType& type, const ClassDecl& cls);

DataType WithElementType(const DataType& declared, const DataType& element);

DataType InClassScope(const DataType& type, const ClassDecl& cls,
                      std::string_view scope);

using TypedefScopes = std::unordered_map<std::string_view, std::string_view>;

DataType InTypedefScopes(const DataType& type, const TypedefScopes& scopes,
                         Arena& arena);

void EnterTypedefScope(TypedefScopes& scopes, const ModuleItem& td,
                       std::string_view scope);

DataType PackageTypedefType(const ModuleItem& item, const PackageDecl& pkg,
                            Arena& arena);

using NextType = std::function<const DataType*(const DataType&)>;

std::vector<const DataType*> ChainOfTypes(const DataType& first,
                                          const NextType& next);

std::vector<const DataType*> TypesInChain(const DataType& dtype,
                                          const TypedefMap& typedefs);

std::vector<const DataType*> TypesNamed(std::string_view name,
                                        const TypedefMap& typedefs);

const DataType& LastTypeInChain(const DataType& dtype,
                                const TypedefMap& typedefs);

DataTypeKind ResolvedTypeKind(const DataType& dtype,
                              const TypedefMap& typedefs);

const DataType* TypeAtChainEnd(const DataType& dtype,
                               const TypedefMap& typedefs);

const DataType* MemberNamedType(const StructMember& m,
                                const TypedefMap& typedefs);

uint32_t EvalTypeWidth(const DataType& dtype, const TypedefMap& typedefs);

uint32_t EvalTypeWidth(const DataType& dtype, const TypedefMap& typedefs,
                       const ScopeMap& scope);

bool Is4stateType(DataTypeKind kind);

bool IsImplicitlySigned(DataTypeKind kind);

DataType TypeNameToDataType(std::string_view name);

bool Is4stateType(const DataType& dtype, const TypedefMap& typedefs);

bool IsSignedType(const DataType& dtype, const TypedefMap& typedefs);
bool IsSignedAsAWhole(const DataType& dtype, const TypedefMap& typedefs);

struct Expr;

bool IsAggregateType(const DataType& dtype);

bool IsSingularType(const DataType& dtype, const TypedefMap& typedefs);

bool IsAggregateType(const DataType& dtype, const TypedefMap& typedefs);

bool WeakRefTypeParamNamesClass(
    const DataType& tp, const TypedefMap& typedefs,
    const std::unordered_set<std::string_view>& class_names);

bool IsIntegralType(DataTypeKind kind);

bool IsIntegerVectorType(DataTypeKind kind);

bool HasPredefinedWidth(DataTypeKind kind);

bool IsMemberlessKind(DataTypeKind kind);

bool IsNetTypeKind(DataTypeKind kind);

using PackedRanges =
    std::vector<std::pair<std::optional<int64_t>, std::optional<int64_t>>>;

PackedRanges PackedRangesOf(const DataType& type, const ScopeMap& scope);

struct PartialPort {
  Direction direction;
  uint32_t width;
  PackedRanges ranges;
};

bool IsUnpackedAggregateType(const DataType& type);

bool WritesAStructure(const DataType& type);

void StackPackedDims(const DataType& use, const TypedefMap& typedefs,
                     DataType& aggregate);
void GiveOrigin(DataType& type, const TypeOrigin& origin, Arena& arena);
bool OriginsAgree(const TypeOrigin& a, const TypeOrigin& b);

bool TypesMatch(const DataType& a, const DataType& b);
bool TypesMatch(const DataType& a, const DataType& b, const ScopeMap& scope);

bool TypesEquivalent(const DataType& a, const DataType& b);

struct ElementTypeInfo {
  DataTypeKind kind;
  uint32_t width;
  bool is_signed;
  bool is_4state;
  std::string_view type_name;
  const DataType* aggregate = nullptr;
  std::vector<std::optional<uint32_t>> unpacked_shape = {};
};

bool ElementTypesEquivalent(const ElementTypeInfo& a, const ElementTypeInfo& b);

bool IsAssignmentCompatible(const DataType& a, const DataType& b);

bool IsCastCompatible(const DataType& a, const DataType& b);

uint32_t CastTargetWidth(std::string_view type_name);

uint32_t InferExprWidth(const Expr* expr, const TypedefMap& typedefs);

}  // namespace delta
