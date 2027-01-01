#include <algorithm>
#include <initializer_list>
#include <optional>
#include <string_view>

#include "elaborator/expression_self_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

ScopedValue PlainValue(DataTypeKind kind) {
  ScopedValue value;
  value.kind = kind;
  return value;
}

using Names = std::initializer_list<std::string_view>;

constexpr Names kIndexLocators = {"unique_index", "find_index",
                                  "find_first_index", "find_last_index"};

bool Among(std::string_view name, Names names) {
  return std::ranges::find(names, name) != names.end();
}

const Expr& QueueDimension() {
  static const Expr kQueue = [] {
    Expr queue;
    queue.kind = ExprKind::kIdentifier;
    queue.text = "$";
    return queue;
  }();
  return kQueue;
}

void AddQueueDimension(ScopedValue& element) {
  ++element.dims;
  element.unpacked.insert(element.unpacked.begin(),
                          {&QueueDimension(), nullptr});
}

void DropOutermostDimension(ScopedValue& array) {
  --array.dims;
  if (!array.unpacked.empty()) array.unpacked.erase(array.unpacked.begin());
}

MethodResult ArrayMethod(const ScopedValue& array, std::string_view name,
                         bool has_with) {
  ScopedValue element = array;
  DropOutermostDimension(element);
  if (Among(name, {"sum", "product", "and", "or", "xor"})) {
    return {true, has_with ? ScopedValue{} : element};
  }
  ScopedValue queue = element;
  if (Among(name,
            {"min", "max", "unique", "find", "find_first", "find_last"})) {
    AddQueueDimension(queue);
    return {true, queue};
  }
  if (name == "map") {
    ScopedValue mapped;
    mapped.dims = 1;
    return {true, mapped};
  }
  if (Among(name, {"size", "num"}))
    return {true, PlainValue(DataTypeKind::kInt)};
  return {Among(name, {"pop_front", "pop_back"}), element};
}

MethodResult StringMethod(std::string_view name) {
  if (Among(name, {"toupper", "tolower"})) {
    return {true, PlainValue(DataTypeKind::kString)};
  }
  return {Among(name, {"len", "atoi", "atohex", "atooct", "atobin", "atoreal"}),
          PlainValue(DataTypeKind::kInt)};
}

MethodResult ReferenceMethod(const HandleClass& referent,
                             std::string_view name) {
  if (name != "get")
    return {name == "get_id", PlainValue(DataTypeKind::kLongint)};
  ScopedValue value;
  value.cls = referent.cls;
  value.std_class = referent.std_class;
  value.inside = referent.inside;
  return {true, value};
}

MethodResult HandleMethod(const ScopedValue& handle, std::string_view name) {
  if (handle.cls == nullptr && handle.std_class == "weak_reference")
    return ReferenceMethod(handle.referent, name);
  const bool kProcess = handle.std_class == "process";
  if (kProcess && name == "status") {
    return {true, PlainValue(DataTypeKind::kEnum)};
  }
  if (name == "get_randstate") {
    return {kProcess || handle.cls != nullptr,
            PlainValue(DataTypeKind::kString)};
  }
  return {(handle.cls != nullptr && name == "randomize") ||
              (handle.std_class == "mailbox" && name == "num") ||
              (handle.std_class == "semaphore" && name == "try_get"),
          PlainValue(DataTypeKind::kInt)};
}

MethodResult EnumMethod(const ScopedValue& receiver, std::string_view name) {
  if (Among(name, {"first", "last", "next", "prev"})) return {true, receiver};
  const bool kName = name == "name";
  return {kName || name == "num",
          PlainValue(kName ? DataTypeKind::kString : DataTypeKind::kInt)};
}

}  // namespace

ScopedValue ObjectOfClass(const NameScope* members) {
  ScopedValue object;
  if (members == nullptr || members->cls == nullptr) return object;
  if (members->members != nullptr) return ObjectOfClass(members->members);
  object.cls = members->cls;
  if (members->is_bound) object.inside = members;
  return object;
}

const Expr* WithoutConstCast(const Expr* e) {
  const bool kCast = e->kind == ExprKind::kCast && e->text == "const";
  return kCast ? WithoutConstCast(e->lhs) : e;
}

ScopedValue EnclosingObject(const NameScope& scope) {
  const NameScope* at = &scope;
  while (at != nullptr && at->cls == nullptr) at = at->outer;
  return ObjectOfClass(at);
}

bool IsBuiltinMethodNameWithoutArguments(std::string_view name) {
  ScopedValue array;
  array.dims = 1;
  return Among(name, {"index", "triggered", "randomize", "get_randstate",
                      "rand_mode", "constraint_mode", "status", "try_get"}) ||
         Among(name, kIndexLocators) ||
         ArrayMethod(array, name, false).is_method ||
         StringMethod(name).is_method || EnumMethod(array, name).is_method;
}

ScopedValue ValueScopes::IndexQueueOf(const ScopedValue& array) const {
  static const DataType kInt = TypeNameToDataType("int");
  const bool kHasASize =
      !array.unpacked.empty() && array.unpacked.front().size != nullptr;
  std::optional<ScopedValue> index;
  if (kHasASize) {
    const auto& [kSize, kWhere] = array.unpacked.front();
    index = IndexTypeOf(*kSize, *kWhere);
  }
  if (!index) {
    index = PlainValue(DataTypeKind::kInt);
    index->written = &kInt;
  }
  AddQueueDimension(*index);
  return *index;
}

MethodResult ValueScopes::MethodOn(const ScopedValue& receiver,
                                   std::string_view name, bool has_with) const {
  if (MemberOf(receiver, name).has_value()) return {};
  if (receiver.iterator && name == "index") {
    return {true, PlainValue(DataTypeKind::kInt)};
  }
  if (!receiver.mode.empty() && receiver.mode == name) {
    return {true, PlainValue(DataTypeKind::kInt)};
  }
  if (receiver.dims != 0 && Among(name, kIndexLocators))
    return {true, IndexQueueOf(receiver)};
  if (receiver.dims != 0) return ArrayMethod(receiver, name, has_with);
  if (receiver.packed != 0) return {};
  switch (receiver.kind) {
    case DataTypeKind::kString:
      return StringMethod(name);
    case DataTypeKind::kEnum:
      return EnumMethod(receiver, name);
    case DataTypeKind::kEvent:
      return {name == "triggered", PlainValue(DataTypeKind::kBit)};
    default:
      return HandleMethod(receiver, name);
  }
}

ScopedValue ValueScopes::ValueOfIdentifier(const Expr& e,
                                           const NameScope& scope) const {
  if (e.text != "this" && e.text != "super") {
    return ValueOfSymbol(SymbolNamedBy(e, scope));
  }
  const ScopedValue kObject = EnclosingObject(scope);
  return kObject.cls != nullptr && e.text == "super"
             ? BaseValueOf(MembersOf(kObject))
             : kObject;
}

ScopedValue ValueScopes::ValueOfSelect(const Expr& e,
                                       const NameScope& scope) const {
  ScopedValue value = ValueOf(*e.base, scope);
  const bool kOfElements = value.dims != 0;
  if (!kOfElements && value.packed == 0) return {};
  if (e.index_end != nullptr) {
    value.unpacked.clear();
  } else if (kOfElements) {
    DropOutermostDimension(value);
  } else {
    --value.packed;
  }
  return value;
}

ScopedValue ValueScopes::ValueOfAccess(const Expr& access, const Expr& written,
                                       const NameScope& scope) const {
  if (const auto kReached = MemberThroughPath(access, scope)) return *kReached;
  const ScopedValue kHolder = ValueOf(*access.lhs, scope);
  if (written.kind != ExprKind::kCall) {
    if (const auto kBelow = ScopeBelow(kHolder, access.rhs->text))
      return *kBelow;
  }
  const std::optional<ScopedValue> kMember =
      MemberOf(kHolder, access.rhs->text);
  const MethodResult kMethod =
      MethodOn(kHolder, access.rhs->text, written.with_expr != nullptr);
  ScopedValue value = kMember             ? *kMember
                      : kMethod.is_method ? kMethod.value
                                          : ScopedValue{};
  value.overridable |= kHolder.overridable;
  return value;
}

ScopedValue ValueScopes::ValueOfCast(const Expr& cast,
                                     const NameScope& scope) const {
  if (cast.text == "string") return PlainValue(DataTypeKind::kString);
  return cast.rhs == nullptr ? ScopedValue{} : ValueOf(*cast.rhs, scope);
}

ScopedValue ValueScopes::ValueOfConcatenation(const Expr& e,
                                              const NameScope& scope) const {
  for (const Expr* element : e.elements) {
    ScopedValue value = ValueOf(*element, scope);
    if (value.kind == DataTypeKind::kString && value.dims == 0) return value;
  }
  return {};
}

ScopedValue ValueScopes::ValueOfName(const Expr& name, const Expr& written,
                                     const NameScope& scope) const {
  switch (name.kind) {
    case ExprKind::kIdentifier:
      return ValueOfIdentifier(name, scope);
    case ExprKind::kSelect:
      return ValueOfSelect(name, scope);
    case ExprKind::kMemberAccess:
      return name.is_scope_resolution ? ValueBehindScope(name, scope)
                                      : ValueOfAccess(name, written, scope);
    default:
      return {};
  }
}

ScopedValue ValueScopes::ValueOf(const Expr& e, const NameScope& scope) const {
  switch (e.kind) {
    case ExprKind::kCast:
      return ValueOfCast(e, scope);
    case ExprKind::kTernary:
      return ValueOf(*e.true_expr, scope);
    case ExprKind::kConcatenation:
    case ExprKind::kReplicate:
      return ValueOfConcatenation(e, scope);
    case ExprKind::kSystemCall:
      return e.callee == "$sformatf" ? PlainValue(DataTypeKind::kString)
                                     : ScopedValue{};
    case ExprKind::kCall:
      return e.lhs == nullptr ? ScopedValue{} : ValueOfName(*e.lhs, e, scope);
    default:
      return ValueOfName(e, e, scope);
  }
}

ScopedValue ValueScopes::TypeNamedIn(const Expr& operand,
                                     const NameScope& where) const {
  if (operand.kind != ExprKind::kCast)
    return IsPathToAValue(operand) ? ValueOf(operand, where) : ScopedValue{};
  if (operand.rhs == nullptr) return ValueNamed(operand.text, where);
  const bool kNamesAType =
      IsPathToAValue(*operand.rhs) &&
      ConstantNamedBy(*operand.rhs, where) == ConstantKind::kNone;
  return kNamesAType ? ValueOf(*operand.rhs, where) : ScopedValue{};
}

ScopedValue ValueScopes::TypeReferredTo(const Expr& reference,
                                        const NameScope& where) const {
  const bool kOperator = reference.kind == ExprKind::kTypeRef;
  if (kOperator && reference.type_value != nullptr)
    return TypeOf(*reference.type_value, where);
  const Expr& operand =
      *WithoutConstCast(kOperator ? reference.lhs : &reference);
  ScopedValue value = TypeNamedIn(operand, where);
  const bool kKnown = value.written != nullptr || value.operand != nullptr ||
                      value.cls != nullptr || !value.std_class.empty();
  if (kKnown) return value;
  ScopedValue unknown;
  unknown.where = &where;
  unknown.operand = &operand;
  return unknown;
}

void ValueScopes::DeclareIterator(const Expr& call, const NameScope& scope,
                                  NameScope& with) const {
  const Expr* access = call.kind == ExprKind::kCall ? call.lhs : &call;
  for (const Expr* arg : call.args) {
    if (arg != nullptr) DeclareOther(arg->text, with);
  }
  if (access->kind != ExprKind::kMemberAccess) return;
  ValueSymbol symbol;
  symbol.kind = SymbolKind::kValue;
  symbol.value = ValueOf(*access->lhs, scope);
  if (symbol.value.dims == 0) return;
  DropOutermostDimension(symbol.value);
  symbol.value.iterator = true;
  const bool kNamed = !call.args.empty() && call.args[0] != nullptr;
  with.names.insert_or_assign(
      kNamed ? call.args[0]->text : std::string_view("item"), symbol);
}

}  // namespace delta
