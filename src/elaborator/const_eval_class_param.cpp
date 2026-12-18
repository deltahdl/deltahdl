#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_parameter_values.h"
#include "elaborator/type_spelled_by.h"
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

struct BoundSource {
  const Expr* source;
  const DataType* type;
  const ScopeMap& source_scope;
};

static void Bind(ScopeMap& values, std::string_view name,
                 const std::optional<ConstVal>& v, const BoundSource& from) {
  if (v) {
    values[name] = v->value;
  } else {
    values.erase(name);
  }
  std::optional<int64_t> reading;
  if (v && from.source != nullptr && from.type != nullptr)
    reading =
        TwoStateReading(from.source, *from.type, from.source_scope, v->value);
  SetTwoStateReading(values, name, reading);
}

static SpecializationArg Answer(const SpecializationArg& arg) {
  if (arg.supplied || arg.value) return {true, arg.value};
  return {};
}

static bool HeldInShape(const DataType& declared, const ParamTypeShape& shape) {
  return !TakesItsTypeFromItsValue(declared) && shape.width != 0 &&
         !shape.holds_real;
}

struct SpecializedTarget {
  SpecializationArg arg;
  const Expr* source = nullptr;
  DataType type;
  ScopeMap scope;
};

static std::optional<double> HeldAs(const DataType& type,
                                    std::optional<double> value) {
  if (type.kind != DataTypeKind::kShortreal) return value;
  return value.transform(
      [](double v) { return static_cast<double>(static_cast<float>(v)); });
}

static void BindReal(std::string_view name, const BoundSource& from) {
  if (!HoldsRealValue(*from.type, from.source)) return;
  std::optional<double> value =
      HeldAs(*from.type, ConstEvalReal(from.source, from.source_scope));
  if (value) SetConstFuncRealLocal(name, *value);
}

static void BindString(std::string_view name, const BoundSource& from) {
  if (from.type->kind != DataTypeKind::kString) return;
  SetConstFuncStringLocal(name,
                          ConstEvalString(from.source, from.source_scope));
}

class SpecializationWalk {
 public:
  SpecializationWalk(const Expr* expr, const ClassDecl* decl,
                     const ScopeMap& scope)
      : expr_(expr), decl_(decl), scope_(scope), values_(scope) {}

  std::optional<SpecializedTarget> Find() {
    BindEnclosingClass();
    std::string_view target = expr_->rhs->text;
    for (size_t i = 0; i < decl_->params.size(); ++i) {
      std::string_view pname = decl_->params[i].first;
      const Expr* actual = WrittenParamActual(*expr_->lhs, *decl_, i);
      const DataType& type = decl_->param_types[i];
      if (decl_->type_param_names.count(pname) != 0) {
        BindTypeParam(pname, actual, type);
        continue;
      }
      SpecializationArg arg =
          actual != nullptr
              ? SpecializationArg{true, FoldWritten(*actual, type)}
              : SpecializationArg{false,
                                  FoldDefault(decl_->params[i].second, type)};
      BoundSource from =
          actual != nullptr
              ? BoundSource{actual, &type, scope_}
              : BoundSource{decl_->params[i].second, &type, values_};
      if (pname == target)
        return SpecializedTarget{Answer(arg), from.source, type,
                                 from.source_scope};
      Take(pname, arg.value, from);
    }
    for (size_t k = 0; k < decl_->members.size(); ++k) {
      const ClassMember* m = decl_->members[k];
      if (m->kind != ClassMemberKind::kProperty || !m->is_param) continue;
      seen_ = k;
      DataType type = InClassScope(m->data_type, *decl_);
      auto v = FoldDefault(m->init_expr, type);
      if (m->name == target)
        return SpecializedTarget{Answer({false, v}), m->init_expr,
                                 std::move(type), values_};
      Take(m->name, v, {m->init_expr, &type, values_});
    }
    return std::nullopt;
  }

 private:
  void Take(std::string_view name, const std::optional<ConstVal>& v,
            const BoundSource& from) {
    DeclareLocalName(name);
    BindReal(name, from);
    BindString(name, from);
    Bind(values_, name, v, from);
  }

  void BindEnclosingClass() {
    const Expr& base = *expr_->lhs;
    if (base.kind != ExprKind::kMemberAccess || !base.is_scope_resolution)
      return;
    const ClassDecl* outer = ClassNamedBy(base.lhs);
    if (outer == nullptr) return;
    SpecializationWalk walk(&base, outer, scope_);
    walk.Find();
    values_ = std::move(walk.values_);
    shapes_ = std::move(walk.shapes_);
  }

  void BindTypeParam(std::string_view name, const Expr* actual,
                     const DataType& fallback) {
    shapes_.insert_or_assign(
        name, actual != nullptr
                  ? ShapeOfParamType(TypeSpelledBy(actual), scope_)
                  : ShapeOf(fallback));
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

  std::optional<ConstVal> FoldWritten(const Expr& actual,
                                      const DataType& declared) const {
    const ParamTypeShape kShape = ShapeOf(declared);
    if (!HeldInShape(declared, kShape)) return ConstEvalFull(&actual, scope_);
    return FoldInParamShape(&actual, kShape, scope_);
  }

  std::optional<ConstVal> FoldDefault(const Expr* value,
                                      const DataType& declared) const {
    if (value == nullptr) return std::nullopt;
    const ParamTypeShape kShape = ShapeOf(declared);
    if (!HeldInShape(declared, kShape))
      return FoldClassParamDefault(value, declared, values_);
    return FoldInParamShape(value, kShape, values_);
  }

  const Expr* expr_;
  const ClassDecl* decl_;
  const ScopeMap& scope_;
  ScopeMap values_;
  size_t seen_ = 0;
  std::unordered_map<std::string_view, ParamTypeShape> shapes_;
};

SpecializationArg ConstEvalSpecializedClassParam(const Expr* expr,
                                                 const ScopeMap& scope) {
  const ClassDecl* decl = SpecializedParamClass(expr);
  if (!decl) return {};
  LocalNameFrame frame;
  std::optional<SpecializedTarget> target =
      SpecializationWalk(expr, decl, scope).Find();
  return target ? target->arg : SpecializationArg{};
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
  LocalNameFrame frame;
  std::optional<SpecializedTarget> target =
      SpecializationWalk(expr, SpecializedParamClass(expr), scope).Find();
  if (!target) return std::nullopt;
  if (!HoldsRealValue(target->type, target->source))
    return target->arg.value.transform(
        [](const ConstVal& v) { return static_cast<double>(v.value); });
  return HeldAs(target->type, ConstEvalReal(target->source, target->scope));
}

std::optional<std::string> ConstEvalSpecializedClassParamString(
    const Expr* expr, const ScopeMap& scope) {
  LocalNameFrame frame;
  std::optional<SpecializedTarget> target =
      SpecializationWalk(expr, SpecializedParamClass(expr), scope).Find();
  if (!target) return std::nullopt;
  return ConstEvalString(target->source, target->scope);
}

}  // namespace delta
