#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/packed_range.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "lexer/token.h"
#include "simulator/class_object.h"

namespace delta {

struct ArrayInfo;
struct ArrayOperand;
struct AssocArrayObject;
struct ClassArrayRef;
struct AssocArraySpec;
struct DataType;
struct Expr;
struct QueueObject;
struct Stmt;
struct StructFieldInfo;
struct StructTypeInfo;
struct Variable;
class SimContext;
class Arena;
enum class DataTypeKind : uint8_t;

void CoerceTo2State(Logic4Vec& v);

void RecordMemberTags(const Stmt* stmt, SimContext& ctx);

Logic4Vec OwnRhsWords(const Logic4Vec& val, Arena& arena);

Logic4Vec ConvertRealOnAssign(const Logic4Vec& rhs_val, const Variable& var,
                              Arena& arena);

Logic4Vec ConvertRealForKnownLhs(Logic4Vec rhs_val, bool lhs_is_real,
                                 uint32_t target_width, Arena& arena);

Logic4Vec RoundedIfReal(const Logic4Vec& val, uint32_t width, Arena& arena);

inline constexpr uint32_t kRoundedRealWidth = 64;

uint8_t CharacterStoredBy(const Logic4Vec& val, Arena& arena);

Logic4Vec ValueHeldBy(const Variable& var, bool is_real, const Logic4Vec& val,
                      Arena& arena);

bool IsRealMemberKind(DataTypeKind kind);

Logic4Vec MemberStoreBits(const Logic4Vec& val, DataTypeKind kind,
                          uint32_t width, Arena& arena);

void ApplyCompoundAssignOp(const Stmt* stmt, SimContext& ctx, Arena& arena);

void AssignToScalarLhs(const Stmt* stmt, Logic4Vec rhs_val, SimContext& ctx,
                       Arena& arena);

bool NamesBuiltInWeakReference(std::string_view class_type,
                               const SimContext& ctx);

uint64_t ReferentActual(const Expr* call, SimContext& ctx, Arena& arena);

Logic4Vec EvalWeakReferenceNew(const Expr* call, SimContext& ctx, Arena& arena);
bool TryWeakReferenceNewAssign(const Stmt* stmt, SimContext& ctx, Arena& arena);
Logic4Vec NewHandleForVariable(std::string_view name,
                               std::string_view class_type, const Expr* call,
                               SimContext& ctx, Arena& arena);

void WriteVar(Variable* var, const Logic4Vec& val, Arena& arena);

void StoreArrayElement(Variable* elem, const Logic4Vec& val, Arena& arena);

void SnapshotSelectIndices(const Expr* lhs, SimContext& ctx, Arena& arena);
void ClearSelectIndices(const Expr* lhs, SimContext& ctx);

using LhsIndexSnapshots = std::vector<std::pair<const Expr*, Logic4Snapshot>>;
LhsIndexSnapshots CollectLhsIndexSnapshots(const Expr* lhs, SimContext& ctx,
                                           Arena& arena);
void InstallLhsIndexSnapshots(const LhsIndexSnapshots& snaps, SimContext& ctx);
void ClearLhsIndexSnapshots(const LhsIndexSnapshots& snaps, SimContext& ctx);

bool MentionsDollar(const Expr* expr);

class LhsIndexPin {
 public:
  LhsIndexPin(const Expr* lhs, SimContext& ctx, Arena& arena);
  ~LhsIndexPin();
  LhsIndexPin(const LhsIndexPin&) = delete;
  LhsIndexPin& operator=(const LhsIndexPin&) = delete;
  LhsIndexPin(LhsIndexPin&&) = delete;
  LhsIndexPin& operator=(LhsIndexPin&&) = delete;

 private:
  SimContext* ctx_;
  LhsIndexSnapshots snaps_;
};

class StreamRangePins {
 public:
  StreamRangePins(SimContext& ctx, Arena& arena) : ctx_(&ctx), arena_(&arena) {}
  ~StreamRangePins();
  StreamRangePins(const StreamRangePins&) = delete;
  StreamRangePins& operator=(const StreamRangePins&) = delete;
  StreamRangePins(StreamRangePins&&) = delete;
  StreamRangePins& operator=(StreamRangePins&&) = delete;

  void Pin(const Expr* target);

 private:
  SimContext* ctx_;
  Arena* arena_;
  std::vector<LhsIndexSnapshots> pinned_;
};

void CreateDeclAggregate(const Stmt* stmt, uint32_t elem_width, SimContext& ctx,
                         Arena& arena);
void AssignDeclAggregateInit(const Stmt* stmt, SimContext& ctx, Arena& arena);
QueueObject* QueueAssigned(const QueueObject& like, const Expr* value,
                           SimContext& ctx, Arena& arena);
AssocArrayObject* AssocAssigned(const AssocArrayObject& like, const Expr* value,
                                SimContext& ctx, Arena& arena);
const Expr* DeclareCastValue(const Expr* cast, SimContext& ctx, Arena& arena);
const Stmt* DeclParameterTypedByValue(const Stmt* stmt, SimContext& ctx,
                                      Arena& arena);
const Stmt* DeclOfRunningTypeParam(const Stmt* stmt, SimContext& ctx,
                                   Arena& arena);
void CreateBlockArrayElements(const Stmt* stmt, uint32_t elem_width,
                              SimContext& ctx, Arena& arena);

void RecordClassParamActuals(std::string_view var_name,
                             std::string_view class_name,
                             const std::vector<DataType>& type_params,
                             SimContext& ctx);
void RecordHandleClass(std::string_view name, const DataType& type,
                       std::string_view class_key, SimContext& ctx);

std::string IndexTypeKey(const Expr* dim, const SimContext& ctx);

bool IsAssocIndexDim(const Expr* dim, SimContext& ctx);

DataType AssocIndexType(const Expr* dim, SimContext& ctx);

bool IsStringIndexDim(const Expr* dim, SimContext& ctx);

bool IndexTypeIsString(const DataType& index_type, const SimContext& ctx);

AssocArraySpec AssocIndexSpec(const Expr* dim, bool elem_4state,
                              SimContext& ctx);

AssocArraySpec AssocIndexSpecOfType(const DataType& index_type,
                                    bool elem_4state, SimContext& ctx);

bool TrySelectBlockingAssign(const Expr* lhs, Logic4Vec& rhs_val,
                             SimContext& ctx, Arena& arena);

bool IsConcatLhs(const Expr* lhs);

const Expr* UnwrapTypedPattern(const Expr* expr);

std::vector<const Expr*> SpreadPatternItems(const Expr* pattern,
                                            SimContext& ctx, Arena& arena);

const Expr* UnpackedArrayTypedPattern(const Expr* expr, SimContext& ctx);

const Expr* TypedUnpackedArrayPattern(const Expr* expr, SimContext& ctx);

bool IsKeyedArrayPattern(const Expr* expr, SimContext& ctx);

void CollectFixedArrayElements(std::string_view name, const ArrayInfo& ai,
                               SimContext& ctx, std::vector<Logic4Vec>& out);

void CollectArrayLeaves(std::string_view name, const ArrayInfo& ai,
                        SimContext& ctx, std::vector<Logic4Vec>& out);

std::vector<Logic4Vec> CollectConcatElements(const Expr* rhs, SimContext& ctx,
                                             Arena& arena);

void DistributeConcatToArray(std::string_view arr_name, const ArrayInfo& info,
                             const Expr* rhs, SimContext& ctx, Arena& arena);

struct SubarrayRef {
  const ArrayInfo& info;
  const std::string& prefix;
  size_t dim;
};
void DistributeConcatToSubarray(const SubarrayRef& sub, const Expr* concat,
                                SimContext& ctx, Arena& arena);

size_t StoreSubarrayElements(const SubarrayRef& sub,
                             const std::vector<Logic4Vec>& elems,
                             SimContext& ctx, Arena& arena);

bool CollectArrayItemElements(const Expr* item, SimContext& ctx, Arena& arena,
                              std::vector<Logic4Vec>& out);

void CollectArrayOperand(const Expr* operand, SimContext& ctx, Arena& arena,
                         std::vector<Logic4Vec>& out);

bool CollectConditionalArray(const Expr* item, SimContext& ctx, Arena& arena,
                             std::vector<Logic4Vec>& out);

Logic4Vec MissingElementOf(const ArrayOperand& array, uint32_t width,
                           SimContext& ctx, Arena& arena);

const AssocArrayObject* AssocValueOf(const Expr* value, SimContext& ctx,
                                     Arena& arena);

bool CollectAssocArray(const Expr* item, SimContext& ctx, Arena& arena,
                       std::vector<Logic4Vec>& out);

bool CollectCastArray(const Expr* item, SimContext& ctx, Arena& arena,
                      std::vector<Logic4Vec>& out);

bool CopyArrayItemToSubarray(const SubarrayRef& sub, const Expr* item,
                             SimContext& ctx, Arena& arena);

uint32_t ConcatLhsElemWidth(const Expr* lhs, SimContext& ctx, Arena& arena);

const ClassTypeInfo::PropertyInfo* PropertyNamedInMethod(const Expr* e,
                                                         SimContext& ctx);

bool NamesMethodProperty(const Expr* e, SimContext& ctx);

struct SelectedElementMember {
  const StructTypeInfo* layout = nullptr;
  const StructFieldInfo* field = nullptr;
  uint32_t offset = 0;
};
SelectedElementMember ResolveSelectedElementMember(const Expr* lhs,
                                                   SimContext& ctx);

bool ConcatLhsElemHasWritableBits(const Expr* e, const Variable& var,
                                  SimContext& ctx, Arena& arena);

void ReportZeroWidthPartSelect(const Expr* sel, SimContext& ctx, Arena& arena);

bool TryUnpackConcatLhs(const Expr* lhs, const Logic4Vec& rhs_val,
                        SimContext& ctx, Arena& arena);

uint32_t LhsContextWidth(const Expr* lhs, SimContext& ctx, Arena& arena);

Logic4Vec RoundedForConcatLhs(const Expr* lhs, const Logic4Vec& rhs_val,
                              SimContext& ctx, Arena& arena);

void CopyTagChain(const std::string& src, const std::string& dst,
                  const StructTypeInfo* layout, SimContext& ctx);

void AssignConditionalToQueue(QueueObject* q, const Expr* cond, SimContext& ctx,
                              Arena& arena);
bool TryConditionalAssocAssign(const Stmt* stmt, SimContext& ctx, Arena& arena);
bool TryConditionalArrayAssign(const Stmt* stmt, SimContext& ctx, Arena& arena);

Logic4Vec MergedConditionalElement(const Logic4Vec& t, const Logic4Vec& e,
                                   const Variable& dst, Arena& arena);

struct MemberArrayValue {
  const StructFieldInfo& field;
  size_t depth;
  const Expr* value;
  SourceLoc loc;
};

std::optional<Logic4Vec> PackMemberArrayValue(const MemberArrayValue& v,
                                              SimContext& ctx, Arena& arena);

uint32_t CompoundOperandWidth(TokenKind base_op, const Expr* lhs,
                              SimContext& ctx, Arena& arena);

std::optional<Logic4Vec> EvalTaggedForLayout(const Expr* expr,
                                             const StructTypeInfo& layout,
                                             SimContext& ctx, Arena& arena);
Logic4Vec EvalTaggedOrPlain(const Expr* init, const StructTypeInfo* layout,
                            SimContext& ctx, Arena& arena,
                            uint32_t context_width = 0);

const StructTypeInfo* AssignTargetLayout(const Expr* lhs, SimContext& ctx);

std::vector<uint32_t> PackedSpansOf(const Variable& var);

bool TakesTargetType(const Expr* rhs);

Logic4Vec EvalRhsWithStructContext(const Stmt* stmt, SimContext& ctx,
                                   Arena& arena);

bool TryUnpackedSliceAssign(const Stmt* stmt, SimContext& ctx, Arena& arena);

bool TrySubarrayAssign(const Stmt* stmt, SimContext& ctx, Arena& arena);

void DistributePatternToArray(std::string_view arr_name, const ArrayInfo& info,
                              const Expr* rhs, SimContext& ctx, Arena& arena);

struct LaidOutArray {
  std::string_view name;
  const ArrayInfo& info;
  const StructTypeInfo* layout;
};

void DistributePatternWithLayout(const LaidOutArray& dst, const Expr* rhs,
                                 SimContext& ctx, Arena& arena);

void AssignPatternToArray(std::string_view arr_name, const ArrayInfo& info,
                          const Expr* rhs, SimContext& ctx, Arena& arena);

using ElementQueueLookup = std::function<QueueObject*(const std::string&)>;

struct ElementQueueArray {
  std::string_view name;
  const ArrayInfo& info;
  const ElementQueueLookup& queue_at;
};

void DistributePatternToElementQueues(const ElementQueueArray& dst,
                                      const Expr* rhs, SimContext& ctx,
                                      Arena& arena);

void AssignPatternToElementQueues(const ElementQueueArray& dst, const Expr* rhs,
                                  SimContext& ctx, Arena& arena);

void DistributeConcatToElementQueues(const ElementQueueArray& dst,
                                     const Expr* rhs, SimContext& ctx,
                                     Arena& arena);

bool TryAssocCopyAssign(const Stmt* stmt, SimContext& ctx);
bool TryAssocMapAssign(const Stmt* stmt, SimContext& ctx, Arena& arena);
bool TryAssocLiteralAssign(const Stmt* stmt, SimContext& ctx, Arena& arena);

bool TryMemberClassNewAssign(const Stmt* stmt, SimContext& ctx, Arena& arena);
bool TryStructMemberClassNewAssign(const Stmt* stmt, SimContext& ctx,
                                   Arena& arena);

Logic4Vec ApplyStreamPackToTargetWidening(const Stmt* stmt, Logic4Vec rhs_val,
                                          SimContext& ctx, Arena& arena);
Logic4Vec WidenStreamPackToFixedTarget(Logic4Vec stream, uint32_t target_width,
                                       SourceLoc loc, SimContext& ctx,
                                       Arena& arena);
Logic4Vec RightPadStreamToWidth(const Logic4Vec& stream, uint32_t stream_w,
                                uint32_t total_w, Arena& arena);
bool UnstreamIntoDynamicStruct(const StructTypeInfo* layout,
                               const Logic4Vec& stream, SimContext& ctx,
                               Logic4Vec& out);
const StructTypeInfo* StreamTargetLayout(const Expr* lhs, SimContext& ctx);
struct StreamTarget {
  const StructTypeInfo* layout = nullptr;
  uint32_t width = 0;
  SourceLoc loc;
};
Logic4Vec FitStreamToTarget(const Logic4Vec& stream, const StreamTarget& target,
                            SimContext& ctx, Arena& arena);
Logic4Vec FitStreamToProperty(const ClassTypeInfo::PropertyInfo& prop,
                              const Logic4Vec& val, SimContext& ctx,
                              Arena& arena);

void UnpackStreamingConcatLhs(const Expr* lhs, const Logic4Vec& rhs_val,
                              SimContext& ctx, Arena& arena);

bool TryStreamingConcatToQueueTarget(const Stmt* stmt, SimContext& ctx,
                                     Arena& arena);

bool TryBitStreamToUnpackedTarget(const Stmt* stmt, SimContext& ctx,
                                  Arena& arena);

void StreamIntoQueue(QueueObject* queue, const Logic4Vec& stream,
                     SourceLoc bound_loc, SimContext& ctx, Arena& arena);

struct StreamFit {
  SourceLoc loc;
  const Expr* cast;
};

bool IsArrayBitStreamCast(const Expr* expr);

StreamFit BitStreamFitOf(const Expr* source, SourceLoc stream_loc);

Logic4Vec BitStreamSource(const Expr* source, SimContext& ctx, Arena& arena);

bool HoldsDynamicItems(const std::string& prefix, const ArrayInfo& info,
                       SimContext& ctx);

void ReportAssocTakesStream(SourceLoc loc, SimContext& ctx);

bool ReportedStreamIntoAssoc(const Stmt* stmt, SimContext& ctx, Arena& arena);

bool StreamFitsTarget(const StreamFit& fit, const Logic4Vec& stream,
                      size_t target_width, SimContext& ctx);

bool CopyNamedArray(SourceLoc report_loc, std::string_view dst_name,
                    std::string_view src_name, SimContext& ctx);

struct StreamedItems {
  uint32_t count;
  uint32_t width;
  bool are_strings;
  SourceLoc loc;
};

std::optional<std::vector<Logic4Vec>> StreamIntoItems(
    const StreamedItems& items, const Expr* source, SimContext& ctx,
    Arena& arena);

struct FixedArrayStreamTarget {
  const std::string& prefix;
  const ArrayInfo& info;
  StreamFit fit;
};

void StreamIntoFixedArray(const FixedArrayStreamTarget& target,
                          const Logic4Vec& stream, SimContext& ctx,
                          Arena& arena);

void StreamIntoClassArray(const ClassArrayRef& dst, const Logic4Vec& stream,
                          const StreamFit& fit, SimContext& ctx, Arena& arena);

struct ArrayGeom {
  uint32_t size = 0;
  int64_t lo = 0;
  bool varies = false;
};

struct StreamSliceRange {
  int64_t start = 0;
  uint32_t count = 0;

  int64_t ItemFromLeft(uint32_t i, bool descending) const {
    return descending ? start + count - 1 - i : start + i;
  }
};

ArrayGeom GeomOfArray(const ArrayInfo& info);

ArrayGeom GeomOfQueue(const QueueObject& queue);

StreamSliceRange ResolveWithRange(const Expr* with_expr, SimContext& ctx,
                                  Arena& arena, const ArrayGeom& geom);

void ReportNegativeWithRange(const Expr* elem, SimContext& ctx);

uint32_t PatternKeyIndex(const Expr* key, SimContext& ctx, Arena& arena);

struct ArrayPatternTarget {
  const ArrayInfo& info;
  const StructTypeInfo* layout;
};

Logic4Vec PatternItemAt(const Expr* rhs, const ArrayPatternTarget& target,
                        uint32_t i, SimContext& ctx, Arena& arena);

std::vector<size_t> QueueSlicePositions(const Expr* expr, QueueObject* q,
                                        SimContext& ctx, Arena& arena);

void CollectQueueElements(const Expr* expr, SimContext& ctx, Arena& arena,
                          std::vector<Logic4Vec>& out);

bool ResizeByNew(QueueObject* q, const Expr* rhs, SimContext& ctx,
                 Arena& arena);

void WritePartSelect(Variable* var, const PartSelectBits& bits,
                     const Logic4Vec& rhs_val, Arena& arena);

std::vector<std::string> MultiDimLeafSuffixes(const ArrayInfo& info);

void CopyArrayElements(std::string_view dst_name, const ArrayInfo& dst,
                       std::string_view src_name, const ArrayInfo& src,
                       SimContext& ctx);

}  // namespace delta
