#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_parameter_values.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/unit_param_values.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static const std::unordered_map<std::string_view, const ClassDecl*>*
    g_param_class_registry = nullptr;

std::unordered_map<std::string_view, const ClassDecl*> ClassesByName(
    const std::vector<ClassDecl*>& classes) {
  std::unordered_map<std::string_view, const ClassDecl*> registry;
  for (const ClassDecl* cls : classes) registry.emplace(cls->name, cls);
  return registry;
}

ParamClassRegistryGuard::ParamClassRegistryGuard(
    const std::unordered_map<std::string_view, const ClassDecl*>* classes)
    : prev_(g_param_class_registry) {
  g_param_class_registry = classes;
}

ParamClassRegistryGuard::~ParamClassRegistryGuard() {
  g_param_class_registry = prev_;
}

const std::unordered_map<std::string_view, const ClassDecl*>*
RegisteredParamClasses() {
  return g_param_class_registry;
}

static const ClassDecl* NestedClassNamed(const ClassDecl& outer,
                                         std::string_view name) {
  for (const ClassMember* m : outer.members) {
    if (m->kind == ClassMemberKind::kClassDecl &&
        m->nested_class->name == name) {
      return m->nested_class;
    }
  }
  return nullptr;
}

static const ClassDecl* ClassNamedBy(const Expr* name) {
  if (name->kind == ExprKind::kIdentifier) {
    auto it = g_param_class_registry->find(name->text);
    return it == g_param_class_registry->end() ? nullptr : it->second;
  }
  if (!name->is_scope_resolution) return nullptr;
  const ClassDecl* outer = ClassNamedBy(name->lhs);
  return outer != nullptr ? NestedClassNamed(*outer, name->rhs->text) : nullptr;
}

static bool WritesArguments(const Expr& name) {
  return name.has_param_spec && !name.elements.empty();
}

static bool ArgumentsWrittenAlong(const Expr* base) {
  for (const Expr* at = base; at != nullptr;
       at = at->kind == ExprKind::kMemberAccess && at->is_scope_resolution
                ? at->lhs
                : nullptr) {
    if (WritesArguments(*at)) return true;
  }
  return false;
}

static const ClassDecl* SpecializedParamClass(const Expr* expr) {
  if (!g_param_class_registry) return nullptr;
  const Expr* base = expr->lhs;
  if (!ArgumentsWrittenAlong(base)) return nullptr;
  if (!expr->rhs || expr->rhs->kind != ExprKind::kIdentifier) return nullptr;
  const ClassDecl* cls = ClassNamedBy(base);
  if (cls == nullptr) return nullptr;
  return WritesArguments(*base) && cls->params.empty() ? nullptr : cls;
}

static size_t OrdinalOf(const ClassDecl& cls, size_t i) {
  size_t ordinal = 0;
  for (size_t k = 0; k < i; ++k) {
    if (!cls.localparam_port_names.contains(cls.params[k].first)) ++ordinal;
  }
  return ordinal;
}

static const Expr* WrittenParamActual(const Expr& base, const ClassDecl& cls,
                                      size_t i) {
  std::string_view pname = cls.params[i].first;
  if (cls.localparam_port_names.contains(pname)) return nullptr;
  const auto& elems = base.elements;
  const auto& names = base.arg_names;
  for (size_t j = 0; j < elems.size(); ++j) {
    if (j < names.size() && names[j] == pname) return elems[j];
  }
  const size_t kPos = OrdinalOf(cls, i);
  bool ordered = names.empty() || (kPos < names.size() && names[kPos].empty());
  return ordered && kPos < elems.size() ? elems[kPos] : nullptr;
}

static std::optional<ConstVal> FoldClassParamDefault(const Expr* pexpr,
                                                     const DataType& type,
                                                     const ScopeMap& values) {
  auto v = FoldParamValueRoundingReal(pexpr, type, values);
  if (!v) return std::nullopt;
  return ConstVal{*v, 32, true};
}

static bool HeldInShape(const DataType& declared, const ParamTypeShape& shape) {
  return !TakesItsTypeFromItsValue(declared) && shape.width != 0 &&
         !shape.holds_real;
}

static std::optional<double> HeldAs(const DataType& type,
                                    std::optional<double> value) {
  if (type.kind != DataTypeKind::kShortreal) return value;
  return value.transform(
      [](double v) { return static_cast<double>(static_cast<float>(v)); });
}

namespace {

class DeclarationFrame {
 public:
  explicit DeclarationFrame(const ClassDeclarationScope& at)
      : module_(at.module),
        generate_(at.module_scopes),
        prefix_(std::string_view{}),
        types_(&at.names->typedefs, &at.names->aggregate_typedefs,
               RegisteredTypeRefComparer()),
        functions_(&at.names->functions),
        classes_(&at.names->classes) {}

 private:
  ParamRangeRegistryGuard module_;
  RegisteredGenScopeGuard generate_;
  UnitNamePrefixGuard prefix_;
  TypedefRegistryGuard types_;
  ConstFuncRegistryGuard functions_;
  ParamClassRegistryGuard classes_;
};

class DeclarationGuard {
 public:
  DeclarationGuard(const ClassDeclarationScope* at, LocalNames& names)
      : names_(names) {
    if (at != nullptr) frame_.emplace(*at);
  }

 private:
  std::optional<DeclarationFrame> frame_;
  LocalNamesGuard names_;
};

constexpr size_t kConstantNameBlockSize = 256;

struct SpecializedTarget {
  std::optional<ConstVal> value;
  const Expr* source = nullptr;
  DataType type;
  ParamTypeShape shape;
  bool written = false;
};

class SpecializationWalk {
 public:
  SpecializationWalk(const Expr* expr, const ClassDecl* decl,
                     const ScopeMap& scope)
      : expr_(expr),
        decl_(decl),
        scope_(scope),
        declared_(FindClassDeclarationScope(*decl)),
        values_(declared_ != nullptr ? declared_->values : scope) {}

  std::optional<SpecializedTarget> Find() {
    BindEnclosingClass();
    const std::string_view kName = expr_->rhs->text;
    std::optional<SpecializedTarget> found = FindInHeader(kName);
    return found ? found : FindInBody(kName);
  }

  std::optional<double> RealOf(const SpecializedTarget& at) {
    if (!HoldsReal(at))
      return at.value.transform(
          [](const ConstVal& v) { return static_cast<double>(v.value); });
    return HeldAs(at.type, ReadWhereItStands(at, [&at](const ScopeMap& scope) {
                    return ConstEvalReal(at.source, scope);
                  }));
  }

  std::optional<std::string> StringOf(const SpecializedTarget& at) {
    return ReadWhereItStands(at, [&at](const ScopeMap& scope) {
      return ConstEvalString(at.source, scope);
    });
  }

 private:
  std::optional<SpecializedTarget> FindInHeader(std::string_view target) {
    std::optional<SpecializedTarget> constant;
    const EnumTypeVisitor kTake = TakingEnumConstants(target, constant);
    for (size_t i = 0; i < decl_->params.size(); ++i) {
      const DataType& type = decl_->param_types[i];
      ForEachEnumTypeIn(type, kTake);
      if (constant) return constant;
      const std::string_view kName = decl_->params[i].first;
      const Expr* actual = WrittenParamActual(*expr_->lhs, *decl_, i);
      if (decl_->type_param_names.count(kName) != 0) {
        BindTypeParam(kName, actual, type);
        continue;
      }
      SpecializedTarget param = actual != nullptr
                                    ? Written(*actual, type)
                                    : Default(decl_->params[i].second, type);
      if (kName == target) return param;
      Take(kName, param);
    }
    return std::nullopt;
  }

  std::optional<SpecializedTarget> FindInBody(std::string_view target) {
    std::optional<SpecializedTarget> constant;
    const EnumTypeVisitor kTake = TakingEnumConstants(target, constant);
    for (size_t k = 0; k < decl_->members.size(); ++k) {
      const ClassMember* m = decl_->members[k];
      seen_ = k;
      ForEachEnumTypeOfMember(*m, kTake);
      if (constant) return constant;
      if (m->kind != ClassMemberKind::kProperty || !m->is_param) continue;
      SpecializedTarget param =
          Default(m->init_expr, InClassScope(m->data_type, *decl_));
      if (m->name == target) return param;
      Take(m->name, param);
    }
    return std::nullopt;
  }

  EnumTypeVisitor TakingEnumConstants(
      std::string_view target, std::optional<SpecializedTarget>& constant) {
    return [this, target, &constant](std::string_view, const DataType& type) {
      if (!constant) constant = TakeEnumConstants(type, target);
    };
  }

  std::optional<SpecializedTarget> TakeEnumConstants(
      const DataType& enumeration, std::string_view target) {
    const DeclarationGuard kDeclared(declared_, names_);
    const ParamTypeShape kShape = ShapeOfConstantsOf(enumeration);
    Arena arena(kConstantNameBlockSize);
    std::optional<SpecializedTarget> found;
    for (const RtlirEnumMember& member :
         FoldEnumMembers(enumeration.enum_members, values_, arena)) {
      const std::string_view kName = InternedConstantName(member.name);
      HideOuter(kName);
      BindDeclaredConstant(values_, kName, member.value);
      if (kName != target || member.xz_value != nullptr) continue;
      found = SpecializedTarget{
          .value = ConstVal{member.value, kShape.width, kShape.is_signed},
          .source = nullptr,
          .type = enumeration,
          .shape = kShape,
          .written = false};
    }
    return found;
  }

  ParamTypeShape ShapeOfConstantsOf(const DataType& enumeration) const {
    if (!enumeration.enum_base_name.empty())
      return ShapeOf(InClassScope(EnumBaseType(enumeration), *decl_));
    const TypedefMap& types = RegisteredTypedefsOrNone();
    return {
        .width = EvalTypeWidth(EnumArrayElement(enumeration), types, values_),
        .is_signed = IsSignedType(enumeration, types),
        .two_state = !Is4stateType(enumeration, types),
        .holds_real = false};
  }

  void HideOuter(std::string_view name) {
    names_.reals.erase(name);
    names_.strings.erase(name);
    names_.declared.insert(name);
  }

  template <typename Read>
  std::invoke_result_t<const Read&, const ScopeMap&> ReadWhereItStands(
      const SpecializedTarget& at, const Read& read) {
    if (at.written) return read(scope_);
    const DeclarationGuard kDeclared(declared_, names_);
    return read(values_);
  }

  bool HoldsReal(const SpecializedTarget& at) {
    return ReadWhereItStands(at, [&at](const ScopeMap&) {
      return HoldsRealValue(at.type, at.source);
    });
  }

  std::optional<int64_t> TwoStatesOf(const SpecializedTarget& at) {
    if (!at.value || at.source == nullptr) return std::nullopt;
    const int64_t kValue = at.value->value;
    return ReadWhereItStands(at, [&at, kValue](const ScopeMap& scope) {
      return TwoStateReading(at.source, at.shape, scope, kValue);
    });
  }

  void Take(std::string_view name, const SpecializedTarget& param) {
    const std::optional<double> kReal =
        HoldsReal(param) ? RealOf(param) : std::nullopt;
    const std::optional<int64_t> kReading = TwoStatesOf(param);
    const std::optional<std::string> kString =
        param.type.kind == DataTypeKind::kString ? StringOf(param)
                                                 : std::nullopt;
    HideOuter(name);
    if (param.type.kind == DataTypeKind::kString)
      names_.strings[name] = kString;
    if (kReal) names_.reals[name] = *kReal;
    if (param.value) {
      values_[name] = param.value->value;
    } else {
      values_.erase(name);
    }
    SetTwoStateReading(values_, name, kReading);
  }

  void BindEnclosingClass() {
    const Expr& base = *expr_->lhs;
    if (base.kind != ExprKind::kMemberAccess || !base.is_scope_resolution)
      return;
    const ClassDecl* outer = ClassNamedBy(base.lhs);
    if (outer == nullptr) return;
    SpecializationWalk walk(&base, outer, scope_);
    walk.Find();
    declared_ = walk.declared_;
    names_ = std::move(walk.names_);
    values_ = std::move(walk.values_);
    shapes_ = std::move(walk.shapes_);
  }

  void BindTypeParam(std::string_view name, const Expr* actual,
                     const DataType& fallback) {
    shapes_.insert_or_assign(
        name, actual != nullptr
                  ? ShapeOfParamType(TypeSpelledBy(actual), scope_)
                  : ShapeWhereDeclared(fallback));
  }

  std::optional<size_t> OwnTypedefBefore(const DataType& declared,
                                         size_t limit) const {
    if (declared.scope_name != decl_->name) return std::nullopt;
    for (size_t k = 0; k < limit; ++k) {
      const ClassMember* m = decl_->members[k];
      if (m->kind == ClassMemberKind::kTypedef && m->name == declared.type_name)
        return k;
    }
    return std::nullopt;
  }

  std::optional<ParamTypeShape> BoundElement(const DataType& declared,
                                             size_t limit) const {
    if (declared.kind != DataTypeKind::kNamed) return std::nullopt;
    if (declared.scope_name.empty() || declared.scope_name == decl_->name) {
      auto bound = shapes_.find(declared.type_name);
      if (bound != shapes_.end()) return bound->second;
    }
    std::optional<size_t> own = OwnTypedefBefore(declared, limit);
    if (!own) return std::nullopt;
    return BoundShape(
        InClassScope(decl_->members[*own]->typedef_item->typedef_type, *decl_),
        *own);
  }

  std::optional<ParamTypeShape> BoundShape(const DataType& declared,
                                           size_t limit) const {
    std::optional<ParamTypeShape> element = BoundElement(declared, limit);
    if (!element || declared.packed_dim_left == nullptr) return element;
    return ParamTypeShape{
        .width = element->width * PackedDimProduct(declared, values_),
        .is_signed = declared.is_signed,
        .two_state = element->two_state,
        .holds_real = false};
  }

  ParamTypeShape ShapeOf(const DataType& declared) const {
    if (std::optional<ParamTypeShape> bound = BoundShape(declared, seen_))
      return *bound;
    return ShapeOfParamType(declared, values_);
  }

  ParamTypeShape ShapeWhereDeclared(const DataType& declared) {
    const DeclarationGuard kDeclared(declared_, names_);
    return ShapeOf(declared);
  }

  SpecializedTarget Written(const Expr& actual, const DataType& declared) {
    const ParamTypeShape kShape = ShapeWhereDeclared(declared);
    return {.value = HeldInShape(declared, kShape)
                         ? FoldInParamShape(&actual, kShape, scope_)
                         : ConstEvalFull(&actual, scope_),
            .source = &actual,
            .type = declared,
            .shape = kShape,
            .written = true};
  }

  SpecializedTarget Default(const Expr* value, const DataType& declared) {
    const DeclarationGuard kDeclared(declared_, names_);
    const ParamTypeShape kShape = ShapeOf(declared);
    return {.value = FoldDefault(value, declared, kShape),
            .source = value,
            .type = declared,
            .shape = kShape,
            .written = false};
  }

  std::optional<ConstVal> FoldDefault(const Expr* value,
                                      const DataType& declared,
                                      const ParamTypeShape& shape) const {
    if (value == nullptr) return std::nullopt;
    if (!HeldInShape(declared, shape))
      return FoldClassParamDefault(value, declared, values_);
    return FoldInParamShape(value, shape, values_);
  }

  const Expr* expr_;
  const ClassDecl* decl_;
  const ScopeMap& scope_;
  const ClassDeclarationScope* declared_;
  ScopeMap values_;
  LocalNames names_;
  size_t seen_ = 0;
  std::unordered_map<std::string_view, ParamTypeShape> shapes_;
};

}  // namespace

SpecializationArg ConstEvalSpecializedClassParam(const Expr* expr,
                                                 const ScopeMap& scope) {
  const ClassDecl* decl = SpecializedParamClass(expr);
  if (!decl) return {};
  const std::optional<SpecializedTarget> kTarget =
      SpecializationWalk(expr, decl, scope).Find();
  if (!kTarget) return {};
  return {.supplied = kTarget->written || kTarget->value.has_value(),
          .value = kTarget->value};
}

static bool BindsTypeParam(const Expr& base, const ClassDecl& decl, size_t j) {
  std::string_view name =
      j < base.arg_names.size() ? base.arg_names[j] : std::string_view{};
  if (name.empty()) name = OrderedParameter(decl, j);
  return decl.type_param_names.count(name) != 0;
}

bool SpecializationValueArgsConstant(const Expr* expr, const ScopeMap& scope) {
  const ClassDecl* decl = SpecializedParamClass(expr);
  const auto& elems = expr->lhs->elements;
  for (size_t j = 0; j < elems.size(); ++j) {
    if (decl != nullptr && BindsTypeParam(*expr->lhs, *decl, j)) continue;
    if (!IsConstantExpr(elems[j], scope)) return false;
  }
  return true;
}

bool NamesSpecializedClassParam(const Expr* expr) {
  return SpecializedParamClass(expr) != nullptr;
}

const ClassDecl* SpecializedClassOf(const Expr* expr) {
  return SpecializedParamClass(expr);
}

const Expr* WrittenSpecializationActual(const Expr& base, const ClassDecl& cls,
                                        size_t i) {
  return WrittenParamActual(base, cls, i);
}

std::optional<double> ConstEvalSpecializedClassParamReal(
    const Expr* expr, const ScopeMap& scope) {
  SpecializationWalk walk(expr, SpecializedParamClass(expr), scope);
  const std::optional<SpecializedTarget> kTarget = walk.Find();
  return kTarget ? walk.RealOf(*kTarget) : std::nullopt;
}

std::optional<std::string> ConstEvalSpecializedClassParamString(
    const Expr* expr, const ScopeMap& scope) {
  SpecializationWalk walk(expr, SpecializedParamClass(expr), scope);
  const std::optional<SpecializedTarget> kTarget = walk.Find();
  return kTarget ? walk.StringOf(*kTarget) : std::nullopt;
}

}  // namespace delta
