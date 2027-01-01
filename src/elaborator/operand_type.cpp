#include "elaborator/operand_type.h"

#include <cstdint>
#include <cstdlib>
#include <map>
#include <optional>
#include <span>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/argument_place.h"
#include "elaborator/enum_base_typedefs.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/net_data_type.h"
#include "elaborator/packed_levels.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/unpacked_levels.h"
#include "elaborator/value_scopes.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using PackedRanges = std::vector<std::pair<Expr*, Expr*>>;

using TypedOperands =
    std::map<std::pair<const Expr*, const NameScope*>, std::optional<DataType>>;

void TakeRanges(const PackedRanges& ranges, DataType& type) {
  type.packed_dim_left = nullptr;
  type.packed_dim_right = nullptr;
  type.extra_packed_dims.clear();
  if (ranges.empty()) return;
  std::tie(type.packed_dim_left, type.packed_dim_right) = ranges.front();
  type.extra_packed_dims.assign(ranges.begin() + 1, ranges.end());
}

class OperandTyping {
 public:
  OperandTyping(const NameScope& where, const OperandPlaces& places,
                TypedOperands& typed)
      : where_(where), places_(places), typed_(typed) {}

  std::optional<DataType> TypeOf(const Expr& operand) const;

 private:
  std::optional<DataType> ReferredTo(const Expr& reference) const;

  std::optional<DataType> ConvertedTo(const Expr& target) const;

  const std::optional<DataType>& TypeBehind(const ScopedValue& value) const;

  std::optional<DeclaredValue> Declared(const ScopedValue& value) const;

  std::optional<DataType> ElementOf(const ScopedValue& value) const;

  std::optional<DataType> VectorOf(const ScopedValue& value) const;

  std::optional<DataType> EnumerationOf(const ScopedValue& value) const;

  std::optional<DataType> AggregateOf(const ScopedValue& value) const;

  std::optional<PackedRanges> RangesOf(
      std::span<const PackedLevelBounds> levels) const;

  bool AddDimension(const UnpackedDimension& dimension,
                    std::vector<Expr*>& dims) const;

  Expr* Number(std::int64_t value) const;

  Expr* Mark(std::string_view text) const;

  const NameScope& where_;
  const OperandPlaces& places_;
  TypedOperands& typed_;
};

Expr* OperandTyping::Number(std::int64_t value) const {
  auto* number = places_.arena.Create<Expr>();
  number->kind = ExprKind::kIntegerLiteral;
  number->int_val = static_cast<std::uint64_t>(std::abs(value));
  if (value >= 0) return number;
  auto* negated = places_.arena.Create<Expr>();
  negated->kind = ExprKind::kUnary;
  negated->op = TokenKind::kMinus;
  negated->lhs = number;
  return negated;
}

Expr* OperandTyping::Mark(std::string_view text) const {
  auto* mark = places_.arena.Create<Expr>();
  mark->kind = ExprKind::kIdentifier;
  mark->text = text;
  return mark;
}

bool OperandTyping::AddDimension(const UnpackedDimension& dimension,
                                 std::vector<Expr*>& dims) const {
  const UnpackedLevel kLevel =
      UnpackedLevelOf(dimension, places_.scopes, places_.around);
  switch (kLevel.kind) {
    case UnpackedKind::kDynamic:
      dims.push_back(nullptr);
      return true;
    case UnpackedKind::kQueue:
      dims.push_back(Mark("$"));
      return true;
    case UnpackedKind::kAssociative:
      dims.push_back(Mark("*"));
      return true;
    default:
      break;
  }
  if (!kLevel.bounds) return false;
  auto* range = places_.arena.Create<Expr>();
  range->kind = ExprKind::kBinary;
  range->op = TokenKind::kColon;
  range->lhs = Number(kLevel.bounds->first);
  range->rhs = Number(kLevel.bounds->second);
  dims.push_back(range);
  return true;
}

std::optional<PackedRanges> OperandTyping::RangesOf(
    std::span<const PackedLevelBounds> levels) const {
  PackedRanges ranges;
  ranges.reserve(levels.size());
  for (const PackedLevelBounds& level : levels) {
    if (!level.left || !level.right) return std::nullopt;
    ranges.emplace_back(Number(*level.left), Number(*level.right));
  }
  return ranges;
}

std::optional<DataType> OperandTyping::VectorOf(
    const ScopedValue& value) const {
  const PackedLevels kPacked = PackedLevelsOf(value, places_.around);
  const std::optional<PackedRanges> kRanges = RangesOf(kPacked.levels);
  if (!kRanges) return std::nullopt;
  DataType vector;
  vector.kind = kPacked.four_state ? DataTypeKind::kLogic : DataTypeKind::kBit;
  vector.is_signed = kPacked.levels.empty() ? kPacked.is_signed_bit
                                            : kPacked.levels.front().is_signed;
  TakeRanges(*kRanges, vector);
  return vector;
}

std::optional<DataType> OperandTyping::EnumerationOf(
    const ScopedValue& value) const {
  DataType own = *value.written;
  const DataType* const kBase = places_.arena.Create<DataType>(
      own.enum_base_kind == DataTypeKind::kImplicit ? EnumBaseType(own)
                                                    : EnumBaseAsWritten(own));
  const ScopedValue kHeld = places_.scopes.TypeOf(*kBase, *value.where);
  if (kHeld.written == nullptr || !IsPackedVector(*kHeld.written))
    return std::nullopt;
  const std::optional<DataType> kVector = VectorOf(kHeld);
  const PackedLevels kPacked = PackedLevelsOf(value, places_.around);
  const std::optional<PackedRanges> kOuter =
      RangesOf(std::span(kPacked.levels).first(value.packed));
  if (!kVector || !kOuter) return std::nullopt;
  own.enum_base_name = {};
  own.enum_base_kind = kVector->kind;
  own.is_signed = kVector->is_signed;
  own.packed_dim_left = kVector->packed_dim_left;
  own.packed_dim_right = kVector->packed_dim_right;
  own.extra_packed_dims = kVector->extra_packed_dims;
  own.enum_array_dims.insert(own.enum_array_dims.begin(), kOuter->begin(),
                             kOuter->end());
  return own;
}

std::optional<DataType> OperandTyping::AggregateOf(
    const ScopedValue& value) const {
  DataType own = *value.written;
  for (StructMember& member : own.struct_members) {
    std::optional<DeclaredValue> held =
        places_.scopes.StructMemberOf(value, member.name)
            .and_then([this](const ScopedValue& written) {
              return Declared(written);
            });
    if (!held) return std::nullopt;
    member.nested_type = places_.arena.Create<DataType>(std::move(held->type));
    member.unpacked_dims = std::move(held->dims);
  }
  const std::optional<PackedRanges> kRanges =
      RangesOf(PackedLevelsOf(value, places_.around).levels);
  if (!kRanges) return std::nullopt;
  TakeRanges(*kRanges, own);
  own.is_signed = own.is_signed && value.packed == 0;
  return own;
}

std::optional<DataType> OperandTyping::ElementOf(
    const ScopedValue& value) const {
  if (IsPackedVector(*value.written)) return VectorOf(value);
  switch (value.written->kind) {
    case DataTypeKind::kEnum:
      return EnumerationOf(value);
    case DataTypeKind::kStruct:
    case DataTypeKind::kUnion:
      return AggregateOf(value);
    default:
      return *value.written;
  }
}

const std::optional<DataType>& OperandTyping::TypeBehind(
    const ScopedValue& value) const {
  const auto [kAt, kFresh] = typed_.try_emplace({value.operand, value.where});
  if (kFresh) {
    kAt->second =
        OperandTyping(*value.where, places_, typed_).TypeOf(*value.operand);
  }
  return kAt->second;
}

std::optional<DeclaredValue> OperandTyping::Declared(
    const ScopedValue& value) const {
  std::optional<DataType> element;
  if (value.operand != nullptr) {
    element = TypeBehind(value);
  } else if (value.written != nullptr) {
    element = ElementOf(value);
  }
  if (!element || value.unpacked.size() != value.dims) return std::nullopt;
  std::vector<Expr*> dims;
  dims.reserve(value.dims);
  for (const UnpackedDimension& dimension : value.unpacked) {
    if (!AddDimension(dimension, dims)) return std::nullopt;
  }
  return DeclaredValue{std::move(*element), std::move(dims)};
}

std::optional<DataType> WholeTypeOf(std::optional<DeclaredValue> value) {
  if (!value || !value->dims.empty()) return std::nullopt;
  return std::move(value->type);
}

std::optional<DataType> OperandTyping::ReferredTo(const Expr& reference) const {
  return WholeTypeOf(
      Declared(places_.scopes.TypeReferredTo(reference, where_)));
}

std::optional<DataType> OperandTyping::ConvertedTo(const Expr& target) const {
  const bool kIsAName =
      target.kind == ExprKind::kIdentifier || target.is_scope_resolution;
  if (!kIsAName ||
      places_.scopes.ConstantNamedBy(target, where_) != ConstantKind::kNone) {
    return std::nullopt;
  }
  return WholeTypeOf(Declared(places_.scopes.ValueOf(target, where_)));
}

std::optional<DataType> OperandTyping::TypeOf(const Expr& operand) const {
  static const TypedefMap kNoTypedefs;
  static const std::unordered_map<std::string_view, std::vector<Expr*>> kNoDims;
  static const std::unordered_set<std::string_view> kNoClasses;
  const TypeShapeTables kTables{kNoTypedefs, kNoDims, kNoClasses};
  const ArgumentSurroundings kAround = places_.around(where_);
  const ArgumentPlace kPlace(kAround);
  ExprTypeScope scope{
      .value_named =
          [this](std::string_view name) {
            return Declared(places_.scopes.ValueNamed(name, where_));
          },
      .call_returns =
          [](const Expr*) { return std::optional<DeclaredValue>(); },
      .type_ref =
          [this](const Expr* reference) { return ReferredTo(*reference); },
      .typedefs = kNoTypedefs,
      .constants = kAround.constants,
      .arena = places_.arena,
      .iterator = nullptr,
      .array_tables = &kTables,
      .class_member =
          [](const DataType&, std::string_view) {
            return std::optional<UnpackedArrayType>();
          },
      .scoped_value =
          [](std::string_view, std::string_view) {
            return std::optional<DeclaredValue>();
          },
      .cast_type = [this](const Expr* target) { return ConvertedTo(*target); },
      .named_type =
          [this](std::string_view name) {
            return WholeTypeOf(
                Declared(places_.scopes.ValueNamed(name, where_)));
          },
      .value_of =
          [this](const Expr* path) {
            return Declared(places_.scopes.ValueOf(*path, where_));
          }};
  return ExprSelfType(&operand, scope);
}

}  // namespace

std::optional<DataType> OperandType(const ScopedValue& type,
                                    const OperandPlaces& places) {
  TypedOperands typed;
  return OperandTyping(*type.where, places, typed).TypeOf(*type.operand);
}

}  // namespace delta
