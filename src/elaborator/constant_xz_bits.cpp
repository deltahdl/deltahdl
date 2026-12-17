#include "elaborator/constant_xz_bits.h"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "elaborator/unit_param_values.h"
#include "parser/ast_expr.h"

namespace delta {

namespace {

bool IsUnitName(const Expr* e) {
  return e->kind == ExprKind::kIdentifier && e->scope_prefix == "$unit";
}

bool IsLocalName(const Expr* e) {
  return e->kind == ExprKind::kIdentifier && e->scope_prefix.empty();
}

bool IsScopedName(const Expr* e) {
  return e->kind == ExprKind::kMemberAccess && e->is_scope_resolution &&
         e->lhs != nullptr && e->rhs != nullptr && ScopedNameKey(e).has_value();
}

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
  if (IsScopedName(e)) return FindUnitParamValue(*ScopedNameKey(e));
  if (IsUnitName(e)) return FindUnitParamValue(e->text);
  if (IsLocalName(e)) return FindUnitParamValueInTheCompilationUnit(e->text);
  return nullptr;
}

bool UnitNameHoldsXZ(const Expr* e) {
  const UnitParamValue* param = UnitConstantNamed(e);
  return param != nullptr && UnitConstantHoldsXZ(*param);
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
  return UnitNameHoldsXZ(name);
}

bool WrittenValueHoldsXZ(const RtlirParamDecl& pd, const DataType* declared,
                         const WrittenParamValue& written,
                         const TypedefMap& typedefs) {
  if (pd.is_type_param || pd.is_real_value || pd.is_string_value) return false;
  if (declared != nullptr && !Is4stateType(*declared, typedefs)) {
    return false;
  }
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
