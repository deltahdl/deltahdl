#include "parser/display_format_check.h"

#include <format>
#include <string_view>

#include "common/diagnostic.h"
#include "common/format_conversion.h"
#include "common/string_literal.h"
#include "parser/ast_expr.h"

namespace delta {

namespace {

bool IsFormatListTask(std::string_view name) {
  static constexpr std::string_view kStems[] = {
      "display", "write",   "strobe",   "monitor", "fdisplay",
      "fwrite",  "fstrobe", "fmonitor", "swrite"};
  static constexpr std::string_view kSeverity[] = {"$error", "$warning",
                                                   "$info", "$fatal"};
  for (std::string_view task : kSeverity) {
    if (name == task) return true;
  }
  name.remove_prefix(1);
  if (name.ends_with('b') || name.ends_with('o') || name.ends_with('h')) {
    for (std::string_view stem : kStems) {
      if (name.substr(0, name.size() - 1) == stem) return true;
    }
  }
  for (std::string_view stem : kStems) {
    if (name == stem) return true;
  }
  return false;
}

void ReportUndefinedConversion(const Expr* lit, std::string_view spec,
                               std::string_view task, DiagEngine& diag) {
  diag.Error(lit->range.start,
             std::format("undefined format specifier '{}' in a string "
                         "literal argument of {}",
                         spec, task),
             Subclause("21.2.1.1"));
}

void CheckFormatLiteral(const Expr* lit, std::string_view fmt,
                        std::string_view task, DiagEngine& diag) {
  for (const FormatConversion& conversion : FormatConversions(fmt)) {
    if (!conversion.IsDefined())
      ReportUndefinedConversion(lit, conversion.text, task, diag);
  }
}

void CheckIfLiteral(const Expr* arg, std::string_view task, DiagEngine& diag) {
  if (arg != nullptr && arg->kind == ExprKind::kStringLiteral)
    CheckFormatLiteral(arg, StringLiteralChars(arg->text), task, diag);
}

}  // namespace

void CheckDisplayFormatLiterals(const Expr* call, DiagEngine& diag) {
  std::string_view task = call->callee;
  if (task == "$sformat") {
    if (call->args.size() > 1) CheckIfLiteral(call->args[1], task, diag);
    return;
  }
  if (task == "$sformatf") {
    if (!call->args.empty()) CheckIfLiteral(call->args[0], task, diag);
    return;
  }
  if (!IsFormatListTask(task)) return;
  for (const Expr* arg : call->args) CheckIfLiteral(arg, task, diag);
}

}  // namespace delta
