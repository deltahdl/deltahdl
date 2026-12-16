#include "elaborator/final_param_values.h"

#include <algorithm>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>

#include "elaborator/rtlir.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

static std::string ParamPath(const std::string& inst_path,
                             const RtlirParamDecl& param) {
  std::string path = inst_path;
  path.append(1, '.').append(param.gen_block_prefix).append(param.name);
  return path;
}

static bool IsTakenWhole(const RtlirParamDecl& param) {
  return param.override_expr != nullptr &&
         param.override_expr->kind != ExprKind::kIntegerLiteral;
}

static auto ValueOf(const RtlirParamDecl& param) {
  return std::tie(param.resolved_value, param.resolved_high_words,
                  param.value_width, param.value_is_signed, param.resolved_real,
                  param.is_real_value, param.resolved_string,
                  param.is_string_value, param.value_has_xz,
                  param.is_unbounded);
}

static bool HoldTheSameValue(const RtlirParamDecl& a, const RtlirParamDecl& b) {
  if (IsTakenWhole(a))
    return a.defparam_value_expr == b.defparam_value_expr &&
           a.defparam_value_scope == b.defparam_value_scope;
  return ValueOf(a) == ValueOf(b);
}

void FinalParamValues::Learn(const ModulePaths& paths) {
  std::unordered_set<std::string> unsettled;
  for (const auto& [kModule, kPath] : paths) {
    for (const RtlirParamDecl& param : kModule->params) {
      const std::string kName = ParamPath(kPath, param);
      const RtlirParamDecl* known =
          by_path_.try_emplace(kName, &param).first->second;
      if (param.defparam_value_expr == nullptr ||
          !HoldTheSameValue(*known, param))
        unsettled.insert(kName);
    }
  }
  for (const std::string& name : unsettled) by_path_.erase(name);
}

void FinalParamValues::Give(const std::string& inst_path,
                            RtlirParamDecl& param) const {
  auto learned = by_path_.find(ParamPath(inst_path, param));
  if (learned == by_path_.end()) return;
  const RtlirParamDecl& from = *learned->second;
  param.override_expr = from.override_expr;
  param.defparam_value_expr = from.defparam_value_expr;
  param.defparam_value_scope = from.defparam_value_scope;
  param.defparam_value_scopes = from.defparam_value_scopes;
  param.defparam_value_consts = from.defparam_value_consts;
  param.defparam_module = from.defparam_module;
  param.resolved_value = from.resolved_value;
  param.resolved_high_words = from.resolved_high_words;
  param.value_width = from.value_width;
  param.value_is_signed = from.value_is_signed;
  param.resolved_real = from.resolved_real;
  param.is_real_value = from.is_real_value;
  param.value_is_shortreal = from.value_is_shortreal;
  param.resolved_string = from.resolved_string;
  param.is_string_value = from.is_string_value;
  param.value_has_xz = from.value_has_xz;
  param.is_resolved = from.is_resolved;
  param.from_override = from.from_override;
  param.is_unbounded = from.is_unbounded;
}

static bool HoldsADefparam(const std::vector<ModuleItem*>& items) {
  return std::ranges::any_of(items, [](const ModuleItem* item) {
    if (item->kind == ModuleItemKind::kDefparam) return true;
    if (item->gen_else != nullptr && HoldsADefparam({item->gen_else}))
      return true;
    return HoldsADefparam(item->gen_body) ||
           std::ranges::any_of(item->gen_case_items,
                               [](const GenerateCaseItem& arm) {
                                 return HoldsADefparam(arm.body);
                               });
  });
}

bool WritesADefparam(const CompilationUnit& unit) {
  return std::ranges::any_of(unit.modules, [](const ModuleDecl* decl) {
    return HoldsADefparam(decl->items);
  });
}

}  // namespace delta
