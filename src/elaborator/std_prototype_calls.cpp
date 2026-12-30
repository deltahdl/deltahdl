#include "elaborator/std_prototype_calls.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/class_ancestry.h"
#include "elaborator/elaborator_validate_classes_internal.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/std_package.h"
#include "elaborator/system_function_types.h"
#include "elaborator/type_eval.h"
#include "elaborator/value_scopes.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct StdReceiver {
  StdPackageMember member = StdPackageMember::kSemaphore;
  const ClassDecl* derived = nullptr;
  HandleClass referent = {};

  std::string_view ClassName() const {
    return derived != nullptr ? derived->name : StdPackageMemberName(member);
  }
};

struct CheckedMethod {
  const StdMethodPrototype& prototype;
  std::string what;
  std::string_view subclause;
};

struct StdCall {
  const Expr& method;
  const Expr& call;
  bool enabled = false;

  bool IsAccess() const { return method.kind == ExprKind::kMemberAccess; }

  bool IsRead() const { return &method == &call && !enabled; }

  std::string_view Name() const {
    return IsAccess() ? method.rhs->text : method.text;
  }
};

struct ClassBuiltinMethod {
  StdMethodPrototype prototype;
  std::string_view subclause;
};

const ClassBuiltinMethod* ClassBuiltinMethodNamed(std::string_view name) {
  static const std::vector<ClassBuiltinMethod> kMethods{
      {{"randomize", StdMethodKind::kFunction, "int", {}, true}, "18.6.1"},
      {{"pre_randomize", StdMethodKind::kFunction, "void", {}}, "18.6.2"},
      {{"post_randomize", StdMethodKind::kFunction, "void", {}}, "18.6.2"},
      {{"rand_mode", StdMethodKind::kFunction, "void", {{"on_off"}}}, "18.8"},
      {{"constraint_mode", StdMethodKind::kFunction, "void", {{"on_off"}}},
       "18.9"},
      {{"srandom", StdMethodKind::kFunction, "void", {{"seed"}}}, "18.13.3"},
      {{"get_randstate", StdMethodKind::kFunction, "string", {}}, "18.13.4"},
      {{"set_randstate", StdMethodKind::kFunction, "void", {{"state"}}},
       "18.13.5"},
  };
  const auto kFound = std::ranges::find(
      kMethods, name,
      [](const ClassBuiltinMethod& m) { return m.prototype.name; });
  return kFound == kMethods.end() ? nullptr : &*kFound;
}

std::string_view MailboxMessageSubclause(std::string_view method) {
  if (method == "put") return "15.4.3";
  if (method == "try_put") return "15.4.4";
  if (method == "get") return "15.4.5";
  if (method == "try_get") return "15.4.6";
  if (method == "peek") return "15.4.7";
  return "15.4.8";
}

bool IsConstruction(const Expr* init) {
  return init != nullptr && init->kind == ExprKind::kCall &&
         init->text == "new" && init->lhs == nullptr;
}

bool NamesStorage(const Expr& e) {
  return e.kind == ExprKind::kIdentifier || e.kind == ExprKind::kSelect ||
         e.kind == ExprKind::kMemberAccess;
}

bool IsLeftHandExpr(const Expr* e) {
  return e->kind == ExprKind::kConcatenation
             ? std::ranges::all_of(e->elements, IsLeftHandExpr)
             : NamesStorage(*e);
}

std::string_view NameOf(const HandleClass& named) {
  return named.cls == nullptr ? named.std_class : named.cls->name;
}

bool TakesItsArgumentsType(const Expr& call) {
  return std::ranges::contains(kArgumentTypedFunctions, call.callee) &&
         !call.args.empty() && call.args[0] != nullptr;
}

bool IsAggregateValue(const ScopedValue& value) {
  return value.dims != 0 || IsUnpackedAggregate(value.written);
}

bool IsKnown(const HandleClass& named) {
  return named.cls != nullptr ||
         StdPackageMemberNamed(named.std_class).has_value();
}

bool YieldsNoHandle(const Expr& e) {
  static constexpr std::array kNoHandles = {ExprKind::kIntegerLiteral,
                                            ExprKind::kRealLiteral,
                                            ExprKind::kTimeLiteral,
                                            ExprKind::kStringLiteral,
                                            ExprKind::kUnbasedUnsizedLiteral,
                                            ExprKind::kSystemCall,
                                            ExprKind::kUnary,
                                            ExprKind::kBinary,
                                            ExprKind::kConcatenation,
                                            ExprKind::kReplicate,
                                            ExprKind::kAssignmentPattern,
                                            ExprKind::kPostfixUnary,
                                            ExprKind::kInside,
                                            ExprKind::kStreamingConcat,
                                            ExprKind::kTagged};
  return std::ranges::contains(kNoHandles, e.kind);
}

const Expr* EnabledBy(const Stmt& s) {
  if (s.kind != StmtKind::kExprStmt) return nullptr;
  const Expr* call = SubroutineCallOfStmt(&s);
  return call == nullptr ? s.expr : call;
}

class StdPrototypeWalk : public ScopedWalk {
 public:
  StdPrototypeWalk(const CompilationUnit& unit, DiagEngine& diag)
      : ScopedWalk(unit), unit_(unit), diag_(diag) {}

 private:
  void VisitItem(const ModuleItem& item, const NameScope& scope) override {
    CheckInitializer(item.name, item.init_expr, scope);
  }

  void VisitClass(const ClassDecl& cls, const NameScope& scope) override {
    if (!cls.base_class_type_params.empty()) {
      CheckTakesParameters(Scopes().BaseValueOf(scope), cls.range.start);
    }
    for (const ClassMember* member : cls.members) {
      CheckInitializer(member->name, member->init_expr, scope);
    }
  }

  void VisitType(const DataType& type, SourceLoc loc,
                 const NameScope& scope) override {
    if (!type.type_params.empty()) {
      CheckTakesParameters(Scopes().TypeOf(type, scope), loc);
    }
  }

  void VisitStmt(const Stmt& s, const NameScope& scope) override {
    CheckInitializer(s.var_name, s.var_init, scope);
    if (IsConstruction(s.rhs)) {
      CheckConstruction(Scopes().ValueOf(*s.lhs, scope), *s.rhs, scope);
    }
    enabled_.insert(EnabledBy(s));
  }

  void VisitMatchCall(const Expr& call) override { enabled_.insert(&call); }

  void VisitExpr(const Expr& e, const NameScope& scope) override {
    const bool kEnabled = enabled_.erase(&e) != 0;
    const bool kPart = parts_.erase(&e) != 0;
    parts_.insert(e.pattern_keys.begin(), e.pattern_keys.end());
    if (e.kind == ExprKind::kMemberAccess) parts_.insert(e.rhs);
    const bool kName =
        e.kind == ExprKind::kIdentifier || e.kind == ExprKind::kMemberAccess;
    const bool kCalls = e.kind == ExprKind::kCall && e.text != "new";
    const Expr* method = kCalls ? e.lhs : nullptr;
    if (method != nullptr) {
      parts_.insert(method);
      CheckCall({.method = *method, .call = e, .enabled = kEnabled}, scope);
    } else if (kName && !kPart) {
      CheckCall({.method = e, .call = e, .enabled = kEnabled}, scope);
    }
  }

  void CheckInitializer(std::string_view name, const Expr* init,
                        const NameScope& scope) {
    if (!IsConstruction(init)) return;
    CheckConstruction(Scopes().ValueNamed(name, scope), *init, scope);
  }

  void CheckTakesParameters(const ScopedValue& named, SourceLoc loc) {
    const std::optional<StdReceiver> kReceiver = ReceiverOf(named, {});
    if (!kReceiver || kReceiver->derived != nullptr) return;
    const StdPackageMember kMember = kReceiver->member;
    if (kMember != StdPackageMember::kSemaphore &&
        kMember != StdPackageMember::kProcess) {
      return;
    }
    diag_.ErrorOnce(loc,
                    std::format("class '{}' declares no parameter",
                                StdPackageMemberName(kMember)),
                    Subclause(PrototypeSubclauseOfStdPackageMember(kMember)));
  }

  std::optional<StdReceiver> ReceiverOf(const ScopedValue& held,
                                        std::string_view method) const {
    if (held.dims != 0 || held.overridable) return std::nullopt;
    const ScopedValue kStd =
        held.cls == nullptr ? held : Scopes().StdBaseOf(held, method);
    const std::optional<StdPackageMember> kMember =
        StdPackageMemberNamed(kStd.std_class);
    if (!kMember) return std::nullopt;
    return StdReceiver{
        .member = *kMember, .derived = held.cls, .referent = kStd.referent};
  }

  ScopedValue HolderOf(const Expr& method, const NameScope& scope) const {
    if (method.kind == ExprKind::kMemberAccess) {
      return method.is_scope_resolution
                 ? Scopes().TypeNamedBy(*method.lhs, scope)
                 : Scopes().ValueOf(*method.lhs, scope);
    }
    return method.scope_prefix.empty()
               ? Scopes().ObjectReachedBy(method.text, scope)
               : ScopedValue{};
  }

  void CheckCall(const StdCall& made, const NameScope& scope) {
    const ScopedValue kHeld = HolderOf(made.method, scope);
    if (made.Name() == "new") {
      CheckConstruction(kHeld, made.call, scope);
      return;
    }
    const std::optional<StdReceiver> kReceiver = ReceiverOf(kHeld, made.Name());
    if (!kReceiver) {
      CheckRandomNumberMethod(made, kHeld);
      return;
    }
    const StdMethodPrototype* prototype =
        StdMethodNamed(kReceiver->member, made.Name());
    if (prototype != nullptr) {
      CheckReached(made, *prototype, *kReceiver, scope);
      CheckOperand(made, *prototype);
      CheckPrototype(made.call, *prototype, *kReceiver, scope);
    } else if (made.IsAccess() && !made.IsRead()) {
      CheckInherited(made, *kReceiver);
    }
  }

  void CheckReached(const StdCall& made, const StdMethodPrototype& prototype,
                    const StdReceiver& receiver, const NameScope& scope) {
    if (!made.method.is_scope_resolution || prototype.is_static ||
        ExtendsWithin(receiver.member, scope)) {
      return;
    }
    diag_.ErrorOnce(
        made.method.rhs->range.start,
        std::format("cannot reach non-static member '{}' through the class "
                    "scope operator from outside its class",
                    prototype.name),
        Subclause("8.23"));
  }

  bool ExtendsWithin(StdPackageMember member, const NameScope& scope) const {
    const std::optional<StdReceiver> kReceiver =
        ReceiverOf(EnclosingObject(scope), {});
    return kReceiver && kReceiver->member == member;
  }

  void CheckOperand(const StdCall& made, const StdMethodPrototype& prototype) {
    if (made.enabled) return;
    const SourceLoc kLoc = made.call.range.start;
    if (prototype.kind == StdMethodKind::kTask) {
      diag_.ErrorOnce(kLoc,
                      std::format("task '{}' is enabled from a statement and "
                                  "cannot be an operand of an expression",
                                  prototype.name),
                      Subclause("13.3"));
    } else if (prototype.return_type == "void") {
      diag_.ErrorOnce(
          kLoc,
          std::format("void function '{}' used as expression operand",
                      prototype.name),
          Subclause("13.4.1"));
    }
  }

  void CheckPrototype(const Expr& call, const StdMethodPrototype& prototype,
                      const StdReceiver& receiver, const NameScope& scope) {
    const CheckedMethod kMethod{
        .prototype = prototype,
        .what = std::format("method '{}' of class '{}'", prototype.name,
                            StdPackageMemberName(receiver.member)),
        .subclause = PrototypeSubclauseOfStdPackageMember(receiver.member)};
    if (!CheckActuals(call, kMethod) || prototype.formals.empty()) return;
    if (receiver.member == StdPackageMember::kMailbox) {
      CheckMailboxMessage(*call.args[0], prototype, scope);
    } else if (receiver.member == StdPackageMember::kWeakReference) {
      CheckReferent(call, kMethod, receiver.referent, scope);
    }
  }

  void CheckInherited(const StdCall& made, const StdReceiver& receiver) {
    const ClassBuiltinMethod* builtin = ClassBuiltinMethodNamed(made.Name());
    if (builtin == nullptr) {
      diag_.ErrorOnce(
          made.call.range.start,
          std::format("class '{}' declares no method '{}'",
                      receiver.ClassName(), made.Name()),
          Subclause(PrototypeSubclauseOfStdPackageMember(receiver.member)));
    } else if (!builtin->prototype.variadic) {
      CheckBuiltinActuals(made, *builtin, receiver.ClassName());
    }
  }

  void CheckBuiltinActuals(const StdCall& made,
                           const ClassBuiltinMethod& builtin,
                           std::string_view class_name) {
    CheckActuals(made.call, {.prototype = builtin.prototype,
                             .what = std::format("method '{}' of class '{}'",
                                                 made.Name(), class_name),
                             .subclause = builtin.subclause});
  }

  void CheckRandomNumberMethod(const StdCall& made, const ScopedValue& object) {
    static constexpr std::array<std::string_view, 3> kMethods = {
        "srandom", "get_randstate", "set_randstate"};
    if (!std::ranges::contains(kMethods, made.Name()) || !made.IsAccess() ||
        object.cls == nullptr || object.overridable ||
        Scopes().FindHere(made.Name(), Scopes().MembersOf(object)) != nullptr) {
      return;
    }
    CheckBuiltinActuals(made, *ClassBuiltinMethodNamed(made.Name()),
                        object.cls->name);
  }

  void CheckConstruction(const ScopedValue& held, const Expr& init,
                         const NameScope& scope) {
    const std::optional<StdReceiver> kReceiver = ReceiverOf(held, "new");
    if (!kReceiver || kReceiver->derived != nullptr) return;
    const StdPackageMember kMember = kReceiver->member;
    if (!StdClassHasConstructor(kMember)) {
      diag_.ErrorOnce(init.range.start,
                      std::format("cannot construct a {} object with 'new'",
                                  StdPackageMemberName(kMember)),
                      Subclause("9.7"));
      return;
    }
    const StdMethodPrototype* constructor = StdMethodNamed(kMember, "new");
    const CheckedMethod kMethod{
        .prototype = *constructor,
        .what = std::format("constructor of class '{}'",
                            StdPackageMemberName(kMember)),
        .subclause = PrototypeSubclauseOfStdPackageMember(kMember)};
    if (CheckActuals(init, kMethod) &&
        kMember == StdPackageMember::kWeakReference) {
      CheckReferent(init, kMethod, kReceiver->referent, scope);
    }
  }

  void CheckReferent(const Expr& call, const CheckedMethod& method,
                     const HandleClass& referent, const NameScope& scope) {
    if (!IsKnown(referent) || MayRefer(referent, *call.args[0], scope)) return;
    diag_.ErrorOnce(
        call.range.start,
        std::format("actual for '{}' of {} is not assignment compatible with "
                    "class '{}'",
                    method.prototype.formals[0].name, method.what,
                    NameOf(referent)),
        Subclause("13.5"));
  }

  bool MayRefer(const HandleClass& referent, const Expr& e,
                const NameScope& scope) const {
    if (e.kind == ExprKind::kTernary) {
      return MayRefer(referent, *e.true_expr, scope) &&
             MayRefer(referent, *e.false_expr, scope);
    }
    if (e.kind == ExprKind::kBinary && e.op == TokenKind::kEq)
      return MayRefer(referent, *e.lhs, scope);
    return !YieldsNoHandle(e) && MayHold(referent, HeldBy(e, scope));
  }

  ScopedValue HeldBy(const Expr& e, const NameScope& scope) const {
    if (e.kind != ExprKind::kCast) return Scopes().ValueOf(e, scope);
    const DataType kTarget = TypeNameToDataType(e.text);
    ScopedValue value = Scopes().TypeOf(kTarget, scope);
    value.members = nullptr;
    value.written = nullptr;
    return value;
  }

  bool MayHold(const HandleClass& referent, const ScopedValue& value) const {
    if (value.overridable) return true;
    if (value.dims != 0) return false;
    if (value.cls != nullptr) {
      return value.cls == referent.cls ||
             SpecializationDerivesFrom(
                 value.cls, nullptr, NameOf(referent),
                 AncestryTables{.unit = &unit_, .typedefs = nullptr});
    }
    if (StdPackageMemberNamed(value.std_class))
      return value.std_class == referent.std_class;
    return value.kind == DataTypeKind::kImplicit;
  }

  bool CheckActuals(const Expr& call, const CheckedMethod& method) {
    return CheckActualCount(call, method) && CheckActualNames(call, method);
  }

  bool CheckActualCount(const Expr& call, const CheckedMethod& method) {
    const std::size_t kLeast = LeastActualsOf(method.prototype);
    const std::size_t kMost = MostActualsOf(method.prototype);
    const bool kTooMany = call.args.size() > kMost;
    const auto kWritten = static_cast<std::size_t>(std::ranges::count_if(
        call.args, [](const Expr* actual) { return actual != nullptr; }));
    if (!kTooMany && kWritten >= kLeast) return true;
    const std::size_t kBound = kTooMany ? kMost : kLeast;
    diag_.ErrorOnce(
        call.range.start,
        std::format("{} takes at {} {} argument{}; {} given", method.what,
                    kTooMany ? "most" : "least", kBound, kBound == 1 ? "" : "s",
                    kTooMany ? call.args.size() : kWritten),
        Subclause(method.subclause));
    return false;
  }

  bool CheckActualNames(const Expr& call, const CheckedMethod& method) {
    if (call.arg_names.empty() ||
        std::ranges::contains(method.prototype.formals, call.arg_names.front(),
                              &StdFormal::name)) {
      return true;
    }
    diag_.ErrorOnce(call.range.start,
                    std::format("no parameter '{}' in '{}'",
                                call.arg_names.front(), method.prototype.name),
                    Subclause(method.subclause));
    return false;
  }

  void CheckMailboxMessage(const Expr& message,
                           const StdMethodPrototype& method,
                           const NameScope& scope) {
    const Subclause kSubclause(MailboxMessageSubclause(method.name));
    if (method.formals[0].by_reference && !IsLeftHandExpr(&message)) {
      diag_.ErrorOnce(message.range.start,
                      std::format("message of mailbox method '{}' is not a "
                                  "valid left-hand expression",
                                  method.name),
                      kSubclause);
      return;
    }
    if (IsAggregate(message, scope)) {
      diag_.ErrorOnce(message.range.start,
                      std::format("message of mailbox method '{}' is of an "
                                  "unpacked aggregate type; a mailbox message "
                                  "is singular",
                                  method.name),
                      kSubclause);
    }
  }

  bool IsAggregate(const Expr& e, const NameScope& scope) const {
    switch (e.kind) {
      case ExprKind::kTernary:
        return IsAggregate(*e.true_expr, scope) ||
               IsAggregate(*e.false_expr, scope);
      case ExprKind::kBinary:
        return e.op == TokenKind::kEq && IsAggregate(*e.lhs, scope);
      case ExprKind::kSystemCall:
        return TakesItsArgumentsType(e) && IsAggregate(*e.args[0], scope);
      case ExprKind::kCast:
        return CastsToAggregate(e, scope);
      default:
        return IsAggregateValue(Scopes().ValueOf(e, scope));
    }
  }

  bool CastsToAggregate(const Expr& cast, const NameScope& scope) const {
    if (cast.text == "const") return IsAggregate(*cast.lhs, scope);
    if (cast.rhs == nullptr) {
      const DataType kTarget = TypeNameToDataType(cast.text);
      return IsAggregateValue(Scopes().TypeOf(kTarget, scope));
    }
    const Expr& target = *cast.rhs;
    if (target.kind != ExprKind::kTypeRef) {
      return target.is_scope_resolution &&
             IsAggregateValue(Scopes().TypeNamedBy(target, scope));
    }
    return target.type_value == nullptr
               ? IsAggregate(*target.lhs, scope)
               : IsAggregateValue(Scopes().TypeOf(*target.type_value, scope));
  }

  const CompilationUnit& unit_;
  DiagEngine& diag_;
  std::unordered_set<const Expr*> enabled_;
  std::unordered_set<const Expr*> parts_;
};

}  // namespace

void CheckStdPrototypeCalls(const CompilationUnit& unit, DiagEngine& diag) {
  StdPrototypeWalk(unit, diag).WalkUnit(unit);
}

void CheckElaboratedStdPrototypeCalls(const CompilationUnit& unit,
                                      const std::vector<RtlirModule*>& tops,
                                      DiagEngine& diag) {
  StdPrototypeWalk(unit, diag).WalkElaborated(unit, tops);
}

}  // namespace delta
