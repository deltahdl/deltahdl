#include "elaborator/constant_xz_bits.h"

#include <algorithm>
#include <cstddef>
#include <limits>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "elaborator/unit_param_values.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool IsUnitName(const Expr* e) {
  return e->kind == ExprKind::kIdentifier && e->scope_prefix == "$unit";
}

bool IsLocalName(const Expr* e) {
  return e->kind == ExprKind::kIdentifier && e->scope_prefix.empty();
}

std::optional<std::string> ScopedConstantKey(const Expr* e) {
  if (e->kind != ExprKind::kMemberAccess || !e->is_scope_resolution ||
      e->lhs == nullptr || e->rhs == nullptr) {
    return std::nullopt;
  }
  return ScopedNameKey(e);
}

bool IsScopedName(const Expr* e) { return ScopedConstantKey(e).has_value(); }

class ConstantFrame {
 public:
  explicit ConstantFrame(const UnitParamValue& param)
      : module_(param.module),
        scopes_(param.module_scopes),
        prefix_(param.prefix),
        later_(param) {}

 private:
  ParamRangeRegistryGuard module_;
  RegisteredGenScopeGuard scopes_;
  UnitNamePrefixGuard prefix_;
  LaterUnitNamesHiddenGuard later_;
};

bool UnitConstantHoldsXZ(const UnitParamValue& param) {
  if (!param.holds_four_states) return false;
  if (param.holds_xz) return *param.holds_xz;
  param.holds_xz = false;
  const ConstantFrame kFrame(param);
  const bool kHolds = ValueReachesXZ(param.value, ConstantNameHoldsXZ);
  param.holds_xz = kHolds;
  return kHolds;
}

const UnitParamValue* UnitConstantNamed(const Expr* e) {
  if (const std::optional<std::string> kKey = ScopedConstantKey(e)) {
    return FindUnitParamValue(*kKey);
  }
  if (IsUnitName(e)) return FindUnitParamValue(e->text);
  if (IsLocalName(e)) return FindUnitParamValueInTheCompilationUnit(e->text);
  return nullptr;
}

bool UnitNameHoldsXZ(const Expr* e) {
  const UnitParamValue* param = UnitConstantNamed(e);
  return param != nullptr && UnitConstantHoldsXZ(*param);
}

using WrittenAnswers = std::vector<std::optional<bool>>;

struct SpecializedDefault {
  const ClassDecl* cls = nullptr;
  std::size_t place = 0;
  WrittenAnswers written = {};

  auto operator<=>(const SpecializedDefault&) const = default;
};

using DefaultAnswers = std::map<SpecializedDefault, bool>;

DefaultAnswers* g_default_answers = nullptr;

class DefaultAnswersGuard {
 public:
  DefaultAnswersGuard() : prev_(g_default_answers) {
    if (prev_ == nullptr) g_default_answers = &answers_;
  }
  ~DefaultAnswersGuard() { g_default_answers = prev_; }
  DefaultAnswersGuard(const DefaultAnswersGuard&) = delete;
  DefaultAnswersGuard& operator=(const DefaultAnswersGuard&) = delete;
  DefaultAnswersGuard(DefaultAnswersGuard&&) = delete;
  DefaultAnswersGuard& operator=(DefaultAnswersGuard&&) = delete;

 private:
  DefaultAnswers* prev_;
  DefaultAnswers answers_;
};

WrittenAnswers AnswersWritten(const ClassDecl& cls, const Expr& base,
                              const NamesXzConstant& outside) {
  WrittenAnswers written(cls.params.size());
  for (std::size_t i = 0; i < written.size(); ++i) {
    if (cls.type_param_names.contains(cls.params[i].first)) continue;
    if (const Expr* actual = WrittenSpecializationActual(base, cls, i)) {
      written[i] = ValueReachesXZ(actual, outside);
    }
  }
  return written;
}

std::optional<bool> SpecializedConstantHoldsXZ(const Expr* e,
                                               const NamesXzConstant& outside);

class SpecializedConstant {
 public:
  SpecializedConstant(const ClassDecl& cls, std::string key_prefix,
                      WrittenAnswers written)
      : cls_(cls),
        key_prefix_(std::move(key_prefix)),
        written_(std::move(written)) {}

  std::optional<bool> HoldsXZ(std::string_view name,
                              std::size_t visible) const {
    const std::size_t kHeader = std::min(visible, cls_.params.size());
    for (std::size_t i = 0; i < kHeader; ++i) {
      if (cls_.params[i].first == name) return HeaderParameterHoldsXZ(i);
    }
    return BodyParameterHoldsXZ(name, visible);
  }

 private:
  std::optional<bool> HeaderParameterHoldsXZ(std::size_t i) const {
    const auto& [kName, kDefault] = cls_.params[i];
    if (cls_.type_param_names.contains(kName)) return false;
    if (!HoldsFourStates(kName, cls_.param_types[i])) return false;
    if (written_[i]) return written_[i];
    return DefaultHoldsXZ(kDefault, i);
  }

  std::optional<bool> BodyParameterHoldsXZ(std::string_view name,
                                           std::size_t visible) const {
    std::size_t place = cls_.params.size();
    for (const ClassMember* m : cls_.members) {
      if (m->kind != ClassMemberKind::kProperty || !m->is_param) continue;
      if (place >= visible) break;
      if (m->name == name) {
        if (!HoldsFourStates(m->name, m->data_type)) return false;
        return DefaultHoldsXZ(m->init_expr, place);
      }
      ++place;
    }
    return std::nullopt;
  }

  bool DefaultHoldsXZ(const Expr* value, std::size_t place) const {
    const auto [kAt, kFresh] = g_default_answers->try_emplace(
        SpecializedDefault{.cls = &cls_, .place = place, .written = written_},
        false);
    if (kFresh) kAt->second = ValueReachesXZ(value, Inside(place));
    return kAt->second;
  }

  const UnitParamValue* Registered(std::string_view name) const {
    return FindUnitParamValue(key_prefix_ + "." + std::string(name));
  }

  bool HoldsFourStates(std::string_view name, const DataType& declared) const {
    if (TakesItsRangeFromItsValue(declared)) return true;
    if (const UnitParamValue* param = Registered(name)) {
      return param->holds_four_states;
    }
    return Is4stateType(declared, RegisteredTypedefsOrNone());
  }

  bool NamesParameter(std::string_view name) const {
    return std::ranges::any_of(
               cls_.params, [&](const auto& p) { return p.first == name; }) ||
           std::ranges::any_of(cls_.members, [&](const ClassMember* m) {
             return m->kind == ClassMemberKind::kProperty && m->is_param &&
                    m->name == name;
           });
  }

  NamesXzConstant Inside(std::size_t visible) const {
    return [this, visible](const Expr* e) { return NameHoldsXZ(e, visible); };
  }

  bool NameHoldsXZ(const Expr* e, std::size_t visible) const {
    if (std::optional<bool> specialized =
            SpecializedConstantHoldsXZ(e, Inside(visible))) {
      return *specialized;
    }
    if (!IsLocalName(e)) return UnitNameHoldsXZ(e);
    if (std::optional<bool> own = HoldsXZ(e->text, visible)) return *own;
    if (NamesParameter(e->text)) return UnitNameHoldsXZ(e);
    const UnitParamValue* member = Registered(e->text);
    return member != nullptr ? UnitConstantHoldsXZ(*member)
                             : UnitNameHoldsXZ(e);
  }

  const ClassDecl& cls_;
  std::string key_prefix_;
  WrittenAnswers written_;
};

std::string ClassKeyOf(const Expr& name) {
  if (name.kind == ExprKind::kIdentifier) return std::string(name.text);
  return ClassKeyOf(*name.lhs) + "." + std::string(name.rhs->text);
}

std::optional<bool> SpecializedConstantHoldsXZ(const Expr* e,
                                               const NamesXzConstant& outside) {
  if (!IsScopedName(e) || !e->lhs->has_param_spec) return std::nullopt;
  const ClassDecl* cls = SpecializedClassOf(e);
  if (cls == nullptr) return std::nullopt;
  const DefaultAnswersGuard kAnswers;
  return SpecializedConstant(*cls, ClassKeyOf(*e->lhs),
                             AnswersWritten(*cls, *e->lhs, outside))
      .HoldsXZ(e->rhs->text, std::numeric_limits<std::size_t>::max());
}

const RtlirParamDecl* VisibleValueParam(const RtlirModule& mod,
                                        std::string_view name,
                                        const GenBlockPrefixes& scopes) {
  const RtlirParamDecl* found = nullptr;
  for (const RtlirParamDecl& param : mod.params) {
    if (param.name == name && !param.is_type_param &&
        ParamVisibleFromScopes(param.gen_block_prefix, scopes)) {
      found = &param;
    }
  }
  return found;
}

const RtlirEnumMember* VisibleEnumConstant(const RtlirModule& mod,
                                           std::string_view name,
                                           const GenBlockPrefixes& scopes) {
  const RtlirEnumMember* found = nullptr;
  for (const RtlirEnumMember& constant : mod.enum_constants) {
    if (constant.name == name &&
        ParamVisibleFromScopes(constant.gen_block_prefix, scopes)) {
      found = &constant;
    }
  }
  return found;
}

std::size_t ScopeDepth(std::string_view prefix,
                       const GenBlockPrefixes& scopes) {
  if (prefix.empty()) return 0;
  return static_cast<std::size_t>(std::ranges::find(scopes, prefix) -
                                  scopes.begin()) +
         1;
}

const UnitParamValue* ImportedConstant(const RtlirModule& mod,
                                       std::string_view name) {
  for (const RtlirImport& imp : mod.imports) {
    if (const UnitParamValue* found =
            FindUnitParamValueImported({.package_name = imp.package_name,
                                        .item_name = imp.item_name,
                                        .is_wildcard = imp.is_wildcard},
                                       name)) {
      return found;
    }
  }
  return nullptr;
}

}  // namespace

bool ValueReachesXZ(const Expr* e, const NamesXzConstant& names_xz_constant) {
  if (e == nullptr) return false;
  if ((e->kind == ExprKind::kIntegerLiteral ||
       e->kind == ExprKind::kUnbasedUnsizedLiteral) &&
      LiteralHasXZ(e->text)) {
    return true;
  }
  if (e->kind == ExprKind::kIdentifier || IsScopedName(e)) {
    return names_xz_constant(e);
  }
  return AnyExprChild(e, [&](const Expr* child) {
    return ValueReachesXZ(child, names_xz_constant);
  });
}

bool ModuleConstantHoldsXZ(const Expr* name, const RtlirModule& mod,
                           const GenBlockPrefixes& scopes) {
  if (IsLocalName(name)) {
    const RtlirParamDecl* param = VisibleValueParam(mod, name->text, scopes);
    const RtlirEnumMember* constant =
        VisibleEnumConstant(mod, name->text, scopes);
    if (constant != nullptr &&
        (param == nullptr || ScopeDepth(constant->gen_block_prefix, scopes) >
                                 ScopeDepth(param->gen_block_prefix, scopes))) {
      return constant->holds_xz;
    }
    if (param != nullptr) return param->value_has_xz;
    if (const UnitParamValue* imported = ImportedConstant(mod, name->text)) {
      return UnitConstantHoldsXZ(*imported);
    }
  }
  if (std::optional<bool> specialized =
          SpecializedConstantHoldsXZ(name, [&](const Expr* e) {
            return ModuleConstantHoldsXZ(e, mod, scopes);
          })) {
    return *specialized;
  }
  return UnitNameHoldsXZ(name);
}

bool ConstantNameHoldsXZ(const Expr* name) {
  if (IsLocalName(name)) {
    if (const UnitParamValue* own = FindUnitParamValueOwn(name->text)) {
      return UnitConstantHoldsXZ(*own);
    }
    if (const RtlirModule* mod = RegisteredModule()) {
      return ModuleConstantHoldsXZ(name, *mod, RegisteredGenPrefixes());
    }
  }
  if (std::optional<bool> specialized =
          SpecializedConstantHoldsXZ(name, ConstantNameHoldsXZ)) {
    return *specialized;
  }
  return UnitNameHoldsXZ(name);
}

bool WrittenValueHoldsXZ(const RtlirParamDecl& pd, const DataType* declared,
                         const WrittenParamValue& written,
                         const TypedefMap& typedefs) {
  if (pd.is_type_param || pd.is_real_value || pd.is_string_value) return false;
  if (!Is4stateType(*declared, typedefs)) return false;
  return ValueReachesXZ(written.value, [&](const Expr* e) {
    return written.names_in != nullptr &&
           ModuleConstantHoldsXZ(e, *written.names_in, written.visible);
  });
}

bool ParamValueHoldsXZ(const RtlirParamDecl& pd, const DataType* declared,
                       const RtlirModule& mod, const ParamValueScopes& scopes,
                       const TypedefMap& typedefs) {
  if (pd.from_override) {
    return WrittenValueHoldsXZ(pd, declared,
                               {.value = pd.override_expr,
                                .names_in = pd.override_module,
                                .visible = scopes.instantiating},
                               typedefs);
  }
  return WrittenValueHoldsXZ(
      pd, declared,
      {.value = pd.default_value, .names_in = &mod, .visible = scopes.own},
      typedefs);
}

}  // namespace delta
