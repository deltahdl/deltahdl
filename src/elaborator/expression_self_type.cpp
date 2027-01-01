#include "elaborator/expression_self_type.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/net_data_type.h"
#include "elaborator/operator_classes.h"
#include "elaborator/scoped_array_shape.h"
#include "elaborator/system_function_types.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/typename_writer.h"
#include "elaborator/unpacked_array_type.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "parser/parser_token_skips.h"

namespace delta {
namespace {

struct Shape {
  uint32_t width = 0;
  bool is_signed = false;
  bool four_state = false;
  DataTypeKind real_kind = DataTypeKind::kImplicit;
};

bool IsReal(const Shape& shape) {
  return shape.real_kind != DataTypeKind::kImplicit;
}

Shape OneBit(bool four_state) { return {1, false, four_state}; }

DataTypeKind RealOfEither(const Shape& a, const Shape& b) {
  if (a.real_kind == DataTypeKind::kReal || b.real_kind == DataTypeKind::kReal)
    return DataTypeKind::kReal;
  if (IsReal(a) || IsReal(b)) return DataTypeKind::kShortreal;
  return DataTypeKind::kImplicit;
}

Shape Widest(const Shape& a, const Shape& b) {
  return {std::max(a.width, b.width), a.is_signed && b.is_signed,
          a.four_state || b.four_state, RealOfEither(a, b)};
}

Shape LeftSized(const Shape& left, const Shape& right) {
  return {left.width, left.is_signed, left.four_state || right.four_state,
          RealOfEither(left, right)};
}

Expr* IntLiteral(Arena& arena, uint32_t value) {
  auto* literal = arena.Create<Expr>();
  literal->kind = ExprKind::kIntegerLiteral;
  literal->int_val = value;
  return literal;
}

DataType TypeOfShape(const Shape& shape, Arena& arena) {
  if (shape.real_kind == DataTypeKind::kShortreal)
    return TypeNameToDataType("shortreal");
  if (IsReal(shape)) return TypeNameToDataType("real");
  return VectorType(shape.width, shape.is_signed, shape.four_state, arena);
}

std::optional<Shape> ShapeOf(const DataType& type, const ExprTypeScope& scope) {
  DataTypeKind kind = ResolvedTypeKind(type, scope.typedefs);
  if (kind == DataTypeKind::kShortreal) return Shape{0, true, false, kind};
  if (kind == DataTypeKind::kReal || kind == DataTypeKind::kRealtime)
    return Shape{0, true, false, DataTypeKind::kReal};
  const DataType* end = TypeAtChainEnd(type, scope.typedefs);
  if (end == nullptr) return std::nullopt;
  bool packed_aggregate =
      (kind == DataTypeKind::kStruct || kind == DataTypeKind::kUnion) &&
      end->is_packed;
  if (!IsIntegralType(kind) && !packed_aggregate) return std::nullopt;
  uint32_t width = EvalTypeWidth(type, scope.typedefs, scope.constants);
  if (width == 0) return std::nullopt;
  return Shape{width, IsSignedType(type, scope.typedefs),
               Is4stateType(type, scope.typedefs)};
}

std::optional<Shape> OperandShape(const Expr* expr,
                                  const ExprTypeScope& scope) {
  std::optional<DataType> type = ExprSelfType(expr, scope);
  if (!type) return std::nullopt;
  return ShapeOf(*type, scope);
}

std::optional<Shape> IntegralOnly(std::optional<Shape> shape) {
  if (shape && IsReal(*shape)) return std::nullopt;
  return shape;
}

std::optional<DeclaredValue> AsValue(std::optional<DataType> type) {
  if (!type) return std::nullopt;
  return DeclaredValue{std::move(*type)};
}

std::optional<DeclaredValue> ValueOf(const Expr* expr,
                                     const ExprTypeScope& scope);

std::optional<uint32_t> SelectedCount(const Expr* select,
                                      const ScopeMap& constants) {
  if (select->is_part_select_plus || select->is_part_select_minus) {
    std::optional<int64_t> count = ConstEvalInt(select->index_end, constants);
    if (!count || *count <= 0) return std::nullopt;
    return static_cast<uint32_t>(*count);
  }
  std::optional<int64_t> left = ConstEvalInt(select->index, constants);
  std::optional<int64_t> right = ConstEvalInt(select->index_end, constants);
  if (!left || !right) return std::nullopt;
  return static_cast<uint32_t>(std::abs(*left - *right) + 1);
}

std::optional<DataType> PackedPart(const DataType& array, const Expr* select,
                                   const ExprTypeScope& scope) {
  std::optional<uint32_t> count = SelectedCount(select, scope.constants);
  std::optional<Shape> element = ShapeOf(PackedElement(array), scope);
  if (!count || !element) return std::nullopt;
  return TypeOfShape({*count * element->width, false, element->four_state},
                     scope.arena);
}

std::optional<DataType> SelectedBits(const DataType& type, const Expr* select,
                                     const ExprTypeScope& scope) {
  std::optional<Shape> whole = IntegralOnly(ShapeOf(type, scope));
  if (!whole) return std::nullopt;
  if (select->index_end == nullptr)
    return TypeOfShape(OneBit(whole->four_state), scope.arena);
  std::optional<uint32_t> count = SelectedCount(select, scope.constants);
  if (!count) return std::nullopt;
  return TypeOfShape({*count, false, whole->four_state}, scope.arena);
}

std::optional<DataType> PackedSelectType(const DataType& type,
                                         const Expr* select,
                                         const ExprTypeScope& scope) {
  if (ResolvedTypeKind(type, scope.typedefs) == DataTypeKind::kString) {
    if (select->index_end != nullptr) return std::nullopt;
    return TypeNameToDataType("byte");
  }
  const DataType* array = PackedArrayType(type, scope.typedefs);
  if (array == nullptr) return SelectedBits(type, select, scope);
  if (select->index_end == nullptr) return PackedElement(*array);
  return PackedPart(*array, select, scope);
}

UnpackedKind OutermostKind(const DeclaredValue& array,
                           const ExprTypeScope& scope) {
  return UnpackedDimKind(array.dims.front(), *scope.array_tables);
}

DeclaredValue ElementOf(const DeclaredValue& array) {
  return DeclaredValue{
      array.type, std::vector<Expr*>(array.dims.begin() + 1, array.dims.end())};
}

DeclaredValue ThroughArrayTypedefs(DeclaredValue value,
                                   const ExprTypeScope& scope) {
  UnpackedArrayType whole =
      WithTypedefDims(value.type, std::move(value.dims), *scope.array_tables);
  return DeclaredValue{std::move(whole.element), std::move(whole.dims)};
}

std::optional<DeclaredValue> SelectedValue(const Expr* select,
                                           const ExprTypeScope& scope) {
  std::optional<DeclaredValue> base = ValueOf(select->base, scope);
  if (!base) return std::nullopt;
  if (base->dims.empty()) *base = ThroughArrayTypedefs(std::move(*base), scope);
  if (base->dims.empty())
    return AsValue(PackedSelectType(base->type, select, scope));
  if (select->index_end != nullptr ||
      OutermostKind(*base, scope) != UnpackedKind::kFixed) {
    return std::nullopt;
  }
  return ElementOf(*base);
}

std::optional<DeclaredValue> ClassMemberValue(const DataType& handle,
                                              std::string_view name,
                                              const ExprTypeScope& scope) {
  std::optional<UnpackedArrayType> member = scope.class_member(handle, name);
  if (!member) return std::nullopt;
  return DeclaredValue{std::move(member->element), std::move(member->dims)};
}

std::optional<DeclaredValue> ValueBehindScope(std::string_view prefix,
                                              std::string_view name,
                                              const ExprTypeScope& scope) {
  return scope.scoped_value(prefix, name);
}

std::optional<DeclaredValue> ClassScopedValue(const Expr* access,
                                              const ExprTypeScope& scope) {
  return ClassMemberValue(TypeSpelledBy(access->lhs), access->rhs->text, scope);
}

std::optional<DeclaredValue> MemberValue(const Expr* access,
                                         const ExprTypeScope& scope) {
  if (access->is_scope_resolution) {
    if (std::optional<DeclaredValue> behind =
            ValueBehindScope(access->lhs->text, access->rhs->text, scope)) {
      return behind;
    }
    return ClassScopedValue(access, scope);
  }
  std::optional<DeclaredValue> base = ValueOf(access->lhs, scope);
  if (!base || !base->dims.empty()) return std::nullopt;
  const DataType* aggregate = ResolvedAggregateType(
      base->type, scope.typedefs, scope.constants, scope.arena);
  if (aggregate == nullptr)
    return ClassMemberValue(base->type, access->rhs->text, scope);
  auto member = std::ranges::find(aggregate->struct_members, access->rhs->text,
                                  &StructMember::name);
  if (member == aggregate->struct_members.end()) return std::nullopt;
  return DeclaredValue{MemberWrittenType(*member), member->unpacked_dims};
}

using TypeNameByMethod = std::pair<std::string_view, std::string_view>;
constexpr std::array<TypeNameByMethod, 12> kStringMethodTypes = {
    {{"len", "int"},
     {"getc", "byte"},
     {"toupper", "string"},
     {"tolower", "string"},
     {"compare", "int"},
     {"icompare", "int"},
     {"substr", "string"},
     {"atoi", "integer"},
     {"atohex", "integer"},
     {"atooct", "integer"},
     {"atobin", "integer"},
     {"atoreal", "real"}}};

using MethodNames = std::span<const std::string_view>;

constexpr std::array<std::string_view, 4> kEnumerationSteps = {"first", "last",
                                                               "next", "prev"};

constexpr std::array<std::string_view, 7> kAssociativeIntMethods = {
    "num", "size", "exists", "first", "last", "next", "prev"};

constexpr std::array<std::string_view, 6> kElementLocators = {
    "find", "find_first", "find_last", "min", "max", "unique"};
constexpr std::array<std::string_view, 4> kIndexLocators = {
    "find_index", "find_first_index", "find_last_index", "unique_index"};

constexpr std::array<std::string_view, 5> kReductionMethods = {
    "sum", "product", "and", "or", "xor"};

constexpr std::array<std::string_view, 2> kQueuePops = {"pop_front",
                                                        "pop_back"};

bool Among(MethodNames names, std::string_view method) {
  return std::ranges::find(names, method) != names.end();
}

std::optional<DataType> StringMethodType(std::string_view method) {
  auto it =
      std::ranges::find(kStringMethodTypes, method, &TypeNameByMethod::first);
  if (it == kStringMethodTypes.end()) return std::nullopt;
  return TypeNameToDataType(it->second);
}

std::optional<DataType> EnumerationMethodType(const DataType& enumeration,
                                              std::string_view method) {
  if (Among(kEnumerationSteps, method)) return enumeration;
  if (method == "num") return TypeNameToDataType("int");
  if (method == "name") return TypeNameToDataType("string");
  return std::nullopt;
}

bool GivesAnInt(UnpackedKind kind, std::string_view method) {
  if (kind == UnpackedKind::kAssociative)
    return Among(kAssociativeIntMethods, method);
  return kind != UnpackedKind::kFixed && method == "size";
}

std::optional<DataType> IndexTypeOf(const DeclaredValue& array,
                                    const ExprTypeScope& scope) {
  if (OutermostKind(array, scope) == UnpackedKind::kAssociative)
    return IndexDimType(array.dims.front());
  return TypeNameToDataType("int");
}

std::string_view FirstNameIn(const Expr* path) {
  while (path->kind == ExprKind::kSelect ||
         path->kind == ExprKind::kMemberAccess ||
         path->kind == ExprKind::kCall) {
    path = path->kind == ExprKind::kSelect ? path->base : path->lhs;
  }
  return path->text;
}

std::optional<DataType> WithClauseType(const Expr* host,
                                       const DeclaredValue& array,
                                       const ExprTypeScope& scope) {
  const TypedIterator kIterator{.name = NameGiven(*host, 0, "item"),
                                .index_method = NameGiven(*host, 1, "index"),
                                .index = IndexTypeOf(array, scope),
                                .outer = scope.iterator};
  ExprTypeScope within = scope;
  within.value_named =
      [&](std::string_view name) -> std::optional<DeclaredValue> {
    if (name == kIterator.name) return ElementOf(array);
    return scope.value_named(name);
  };
  if (scope.value_of) {
    within.value_of = [&](const Expr* path) {
      return FirstNameIn(path) == kIterator.name ? std::nullopt
                                                 : scope.value_of(path);
    };
  }
  within.iterator = &kIterator;
  return ExprSelfType(host->with_expr, within);
}

DeclaredValue QueueOf(DeclaredValue element, Arena& arena) {
  auto* queue = arena.Create<Expr>();
  queue->kind = ExprKind::kIdentifier;
  queue->text = "$";
  element.dims.insert(element.dims.begin(), queue);
  return element;
}

std::optional<DeclaredValue> IndexQueue(const DeclaredValue& array,
                                        const ExprTypeScope& scope) {
  std::optional<DataType> index = IndexTypeOf(array, scope);
  if (!index) return std::nullopt;
  return QueueOf(DeclaredValue{std::move(*index)}, scope.arena);
}

std::optional<DeclaredValue> ArrayMethodValue(const Expr* host,
                                              std::string_view method,
                                              const DeclaredValue& array,
                                              const ExprTypeScope& scope) {
  if (Among(kReductionMethods, method)) {
    if (host->with_expr == nullptr) return ElementOf(array);
    return AsValue(WithClauseType(host, array, scope));
  }
  if (Among(kElementLocators, method))
    return QueueOf(ElementOf(array), scope.arena);
  if (Among(kIndexLocators, method)) return IndexQueue(array, scope);
  const UnpackedKind kKind = OutermostKind(array, scope);
  if (GivesAnInt(kKind, method))
    return DeclaredValue{TypeNameToDataType("int")};
  if (kKind == UnpackedKind::kQueue && Among(kQueuePops, method))
    return ElementOf(array);
  return std::nullopt;
}

std::optional<DataType> IteratorIndexType(const Expr* access,
                                          const ExprTypeScope& scope) {
  if (access->lhs->kind != ExprKind::kIdentifier) return std::nullopt;
  for (const TypedIterator* at = scope.iterator; at != nullptr;
       at = at->outer) {
    if (at->name != access->lhs->text) continue;
    return access->rhs->text == at->index_method ? at->index : std::nullopt;
  }
  return std::nullopt;
}

std::optional<DeclaredValue> BuiltinMethodValue(const Expr* host,
                                                const ExprTypeScope& scope) {
  const Expr* member = BuiltinMethodMember(host);
  if (member == nullptr) return std::nullopt;
  const std::string_view kMethod = member->rhs->text;
  std::optional<DeclaredValue> receiver = ValueOf(member->lhs, scope);
  if (!receiver) return std::nullopt;
  if (!receiver->dims.empty())
    return ArrayMethodValue(host, kMethod, *receiver, scope);
  DataTypeKind kind = ResolvedTypeKind(receiver->type, scope.typedefs);
  if (kind == DataTypeKind::kString) return AsValue(StringMethodType(kMethod));
  if (kind == DataTypeKind::kEnum)
    return AsValue(EnumerationMethodType(receiver->type, kMethod));
  return std::nullopt;
}

std::optional<DeclaredValue> MemberOrMethodValue(const Expr* access,
                                                 const ExprTypeScope& scope) {
  if (std::optional<DeclaredValue> member = MemberValue(access, scope))
    return member;
  if (std::optional<DataType> index = IteratorIndexType(access, scope))
    return AsValue(std::move(index));
  return BuiltinMethodValue(access, scope);
}

std::optional<DeclaredValue> CallValue(const Expr* call,
                                       const ExprTypeScope& scope) {
  const Expr* method = call->lhs;
  if (method == nullptr) return std::nullopt;
  if (method->kind != ExprKind::kMemberAccess || method->is_scope_resolution) {
    return scope.call_returns(call);
  }
  if (std::optional<DataType> index = IteratorIndexType(method, scope))
    return AsValue(std::move(index));
  if (std::optional<DeclaredValue> builtin = BuiltinMethodValue(call, scope))
    return builtin;
  return MemberValue(method, scope);
}

std::optional<DeclaredValue> ValueOf(const Expr* expr,
                                     const ExprTypeScope& scope) {
  if (scope.value_of && IsPathToAValue(*expr)) {
    if (std::optional<DeclaredValue> known = scope.value_of(expr)) return known;
  }
  switch (expr->kind) {
    case ExprKind::kIdentifier:
      if (!expr->scope_prefix.empty())
        return ValueBehindScope(expr->scope_prefix, expr->text, scope);
      return scope.value_named(expr->text);
    case ExprKind::kSelect:
      return SelectedValue(expr, scope);
    case ExprKind::kMemberAccess:
      return MemberOrMethodValue(expr, scope);
    case ExprKind::kCall:
      return CallValue(expr, scope);
    default:
      return AsValue(ExprSelfType(expr, scope));
  }
}

std::optional<DataType> WholeValueType(const Expr* expr,
                                       const ExprTypeScope& scope) {
  std::optional<DeclaredValue> value = ValueOf(expr, scope);
  if (!value || !value->dims.empty()) return std::nullopt;
  return std::move(value->type);
}

std::optional<DataType> Resigned(const Expr* operand, bool is_signed,
                                 const ExprTypeScope& scope) {
  std::optional<Shape> shape = IntegralOnly(OperandShape(operand, scope));
  if (!shape) return std::nullopt;
  shape->is_signed = is_signed;
  return TypeOfShape(*shape, scope.arena);
}

std::optional<DataType> SizeCastType(const Expr* cast,
                                     const ExprTypeScope& scope) {
  const int64_t kSize = ConstEvalInt(cast->rhs, scope.constants).value_or(0);
  std::optional<Shape> operand = IntegralOnly(OperandShape(cast->lhs, scope));
  if (kSize <= 0 || !operand) return std::nullopt;
  return TypeOfShape(
      {static_cast<uint32_t>(kSize), operand->is_signed, operand->four_state},
      scope.arena);
}

bool IsTypeName(std::string_view name, const TypedefMap& typedefs) {
  return TypeNameToDataType(name).kind != DataTypeKind::kNamed ||
         typedefs.contains(name);
}

std::optional<DataType> CastToWrittenType(const Expr* cast,
                                          const ExprTypeScope& scope) {
  const Expr* target = cast->rhs;
  if (target->kind == ExprKind::kTypeRef)
    return scope.type_ref ? scope.type_ref(target) : std::nullopt;
  if (scope.cast_type) {
    if (std::optional<DataType> named = scope.cast_type(target)) return named;
  }
  if (target->kind == ExprKind::kIdentifier &&
      IsTypeName(target->text, scope.typedefs)) {
    return TypeNameToDataType(target->text);
  }
  if (target->kind == ExprKind::kMemberAccess && target->is_scope_resolution) {
    DataType named;
    named.kind = DataTypeKind::kNamed;
    named.scope_name = target->lhs->text;
    named.type_name = target->rhs->text;
    return named;
  }
  return SizeCastType(cast, scope);
}

std::optional<DataType> CastType(const Expr* cast, const ExprTypeScope& scope) {
  if (cast->text == "signed" || cast->text == "unsigned")
    return Resigned(cast->lhs, cast->text == "signed", scope);
  if (cast->text == "const") return ExprSelfType(cast->lhs, scope);
  if (!cast->text.empty()) {
    DataType named = TypeNameToDataType(cast->text);
    const bool kLookedUp =
        named.kind == DataTypeKind::kNamed && scope.named_type;
    return kLookedUp ? scope.named_type(cast->text) : std::move(named);
  }
  return CastToWrittenType(cast, scope);
}

const Expr* FirstArgument(const Expr* call) {
  return call->args.empty() ? nullptr : call->args.front();
}

std::optional<DataType> SystemCallType(const Expr* call,
                                       const ExprTypeScope& scope) {
  if (call->callee == "$signed" || call->callee == "$unsigned")
    return Resigned(FirstArgument(call), call->callee == "$signed", scope);
  auto listed = std::ranges::find(kSystemFunctionTypes, call->callee,
                                  &SystemFunctionType::name);
  if (listed != kSystemFunctionTypes.end()) {
    const SelfType& result = listed->type;
    return TypeOfShape({result.width, result.is_signed, result.four_state},
                       scope.arena);
  }
  if (std::ranges::find(kArgumentTypedFunctions, call->callee) !=
      kArgumentTypedFunctions.end()) {
    return ExprSelfType(FirstArgument(call), scope);
  }
  if (std::ranges::find(kRealSystemFunctions, call->callee) !=
      kRealSystemFunctions.end()) {
    return TypeNameToDataType(call->callee == "$bitstoshortreal" ? "shortreal"
                                                                 : "real");
  }
  return std::nullopt;
}

DataType StringLiteralType(const Expr* literal, Arena& arena) {
  const std::string kCharacters = ConstEvalString(literal).value_or("");
  size_t count = std::max<size_t>(kCharacters.size(), 1);
  return TypeOfShape({static_cast<uint32_t>(8 * count), false, true}, arena);
}

std::optional<DataType> UnaryType(const Expr* unary,
                                  const ExprTypeScope& scope) {
  if (unary->op == TokenKind::kPlusPlus || unary->op == TokenKind::kMinusMinus)
    return ExprSelfType(unary->lhs, scope);
  std::optional<Shape> operand = OperandShape(unary->lhs, scope);
  if (!operand) return std::nullopt;
  if (IsUnaryReductionOp(unary->op) || unary->op == TokenKind::kBang)
    return TypeOfShape(OneBit(operand->four_state), scope.arena);
  return TypeOfShape(*operand, scope.arena);
}

std::optional<DataType> BinaryType(const Expr* binary,
                                   const ExprTypeScope& scope) {
  if (binary->op == TokenKind::kEq || IsCompoundAssignOp(binary->op))
    return ExprSelfType(binary->lhs, scope);
  std::optional<Shape> left = OperandShape(binary->lhs, scope);
  std::optional<Shape> right = OperandShape(binary->rhs, scope);
  if (!left || !right) return std::nullopt;
  if (IsMaxWidthBinaryOp(binary->op))
    return TypeOfShape(Widest(*left, *right), scope.arena);
  if (IsLeftWidthBinaryOp(binary->op))
    return TypeOfShape(LeftSized(*left, *right), scope.arena);
  return TypeOfShape(OneBit(left->four_state || right->four_state),
                     scope.arena);
}

std::optional<DataType> ConditionalType(const Expr* conditional,
                                        const ExprTypeScope& scope) {
  std::optional<Shape> condition = OperandShape(conditional->condition, scope);
  std::optional<Shape> chosen = OperandShape(conditional->true_expr, scope);
  std::optional<Shape> other = OperandShape(conditional->false_expr, scope);
  if (!condition || !chosen || !other) return std::nullopt;
  Shape result = Widest(*chosen, *other);
  result.four_state = result.four_state || condition->four_state;
  return TypeOfShape(result, scope.arena);
}

std::optional<Shape> JoinedShape(const std::vector<Expr*>& operands,
                                 const ExprTypeScope& scope) {
  Shape joined;
  for (const Expr* operand : operands) {
    if (IsZeroReplicate(operand, scope.constants)) continue;
    std::optional<Shape> part = IntegralOnly(OperandShape(operand, scope));
    if (!part) return std::nullopt;
    joined.width += part->width;
    joined.four_state = joined.four_state || part->four_state;
  }
  if (joined.width == 0) return std::nullopt;
  return joined;
}

std::optional<DataType> ConcatenationType(const Expr* concatenation,
                                          const ExprTypeScope& scope) {
  std::optional<Shape> joined = JoinedShape(concatenation->elements, scope);
  if (!joined) return std::nullopt;
  return TypeOfShape(*joined, scope.arena);
}

std::optional<DataType> ReplicationType(const Expr* replication,
                                        const ExprTypeScope& scope) {
  const int64_t kCount =
      ConstEvalInt(replication->repeat_count, scope.constants).value_or(0);
  std::optional<Shape> joined = JoinedShape(replication->elements, scope);
  if (kCount <= 0 || !joined) return std::nullopt;
  joined->width *= static_cast<uint32_t>(kCount);
  return TypeOfShape(*joined, scope.arena);
}

std::optional<bool> RangeItemFourState(const Expr* item,
                                       const ExprTypeScope& scope) {
  if (item->kind == ExprKind::kSelect && item->base == nullptr) {
    std::optional<Shape> low = OperandShape(item->index, scope);
    std::optional<Shape> high = OperandShape(item->index_end, scope);
    if (!low || !high) return std::nullopt;
    return low->four_state || high->four_state;
  }
  std::optional<Shape> shape = OperandShape(item, scope);
  if (!shape) return std::nullopt;
  return shape->four_state;
}

std::optional<DataType> InsideType(const Expr* inside,
                                   const ExprTypeScope& scope) {
  std::optional<Shape> tested = OperandShape(inside->lhs, scope);
  if (!tested) return std::nullopt;
  bool four_state = tested->four_state;
  for (const Expr* item : inside->elements) {
    std::optional<bool> item_four_state = RangeItemFourState(item, scope);
    if (!item_four_state) return std::nullopt;
    four_state = four_state || *item_four_state;
  }
  return TypeOfShape(OneBit(four_state), scope.arena);
}

DataType IntegerLiteralType(const Expr* literal, Arena& arena) {
  return TypeOfShape(
      {ConstLiteralWidth(literal), IsSignedLiteral(literal->text), true},
      arena);
}

}  // namespace

bool IsPathToAValue(const Expr& e) {
  switch (e.kind) {
    case ExprKind::kIdentifier:
      return true;
    case ExprKind::kMemberAccess:
      return e.is_scope_resolution || IsPathToAValue(*e.lhs);
    case ExprKind::kCall:
      return e.lhs != nullptr && IsPathToAValue(*e.lhs);
    case ExprKind::kSelect:
      return e.index_end == nullptr && IsPathToAValue(*e.base);
    default:
      return false;
  }
}

const DataType* PackedArrayType(const DataType& type,
                                const TypedefMap& typedefs) {
  const DataType* last = &LastTypeInChain(type, typedefs);
  for (const DataType* at = &type;; at = FindNamedType(*at, typedefs)) {
    if (at->kind == DataTypeKind::kEnum) return nullptr;
    if (at->packed_dim_left != nullptr) return at;
    if (at == last) return nullptr;
  }
}

DataType PackedElement(const DataType& array) {
  DataType element = array;
  element.packed_dim_left = nullptr;
  element.packed_dim_right = nullptr;
  if (!element.extra_packed_dims.empty()) {
    element.packed_dim_left = element.extra_packed_dims.front().first;
    element.packed_dim_right = element.extra_packed_dims.front().second;
    element.extra_packed_dims.erase(element.extra_packed_dims.begin());
  }
  if (element.kind == DataTypeKind::kBit ||
      element.kind == DataTypeKind::kLogic ||
      element.kind == DataTypeKind::kReg) {
    element.is_signed = false;
  }
  return element;
}

std::vector<uint32_t> BitsBySelects(const DataType& type,
                                    const std::vector<Expr*>& dims,
                                    const TypeShapeTables& tables,
                                    const ScopeMap& constants) {
  const UnpackedArrayType kWhole = WithTypedefDims(type, dims, tables);
  std::vector<uint32_t> bits(kWhole.dims.size(), 0);
  DataType held = kWhole.element;
  bits.push_back(EvalTypeWidth(held, tables.typedefs, constants));
  while (const DataType* array = PackedArrayType(held, tables.typedefs)) {
    held = PackedElement(*array);
    bits.push_back(EvalTypeWidth(held, tables.typedefs, constants));
  }
  return bits;
}

DataType VectorType(uint32_t width, bool is_signed, bool four_state,
                    Arena& arena) {
  DataType type;
  type.kind = four_state ? DataTypeKind::kLogic : DataTypeKind::kBit;
  type.is_signed = is_signed;
  if (width > 1) {
    type.packed_dim_left = IntLiteral(arena, width - 1);
    type.packed_dim_right = IntLiteral(arena, 0);
  }
  return type;
}

std::optional<UnpackedArrayType> ExprSelfArrayType(const Expr* expr,
                                                   const ExprTypeScope& scope) {
  std::optional<DeclaredValue> value = ValueOf(expr, scope);
  if (!value) return std::nullopt;
  return UnpackedArrayType{std::move(value->type), std::move(value->dims)};
}

std::optional<DataType> ExprSelfType(const Expr* expr,
                                     const ExprTypeScope& scope) {
  if (expr == nullptr) return std::nullopt;
  switch (expr->kind) {
    case ExprKind::kIdentifier:
    case ExprKind::kSelect:
    case ExprKind::kMemberAccess:
    case ExprKind::kCall:
      return WholeValueType(expr, scope);
    case ExprKind::kCast:
      return CastType(expr, scope);
    case ExprKind::kSystemCall:
      return SystemCallType(expr, scope);
    case ExprKind::kIntegerLiteral:
      return IntegerLiteralType(expr, scope.arena);
    case ExprKind::kUnbasedUnsizedLiteral:
      return TypeOfShape(OneBit(true), scope.arena);
    case ExprKind::kRealLiteral:
    case ExprKind::kTimeLiteral:
      return TypeNameToDataType("real");
    case ExprKind::kStringLiteral:
      return StringLiteralType(expr, scope.arena);
    case ExprKind::kPostfixUnary:
      return ExprSelfType(expr->lhs, scope);
    case ExprKind::kUnary:
      return UnaryType(expr, scope);
    case ExprKind::kBinary:
      return BinaryType(expr, scope);
    case ExprKind::kTernary:
      return ConditionalType(expr, scope);
    case ExprKind::kConcatenation:
      return ConcatenationType(expr, scope);
    case ExprKind::kReplicate:
      return ReplicationType(expr, scope);
    case ExprKind::kInside:
      return InsideType(expr, scope);
    case ExprKind::kMinTypMax:
      return ExprSelfType(SelectMinTypMaxMember(expr), scope);
    default:
      return std::nullopt;
  }
}

}  // namespace delta
