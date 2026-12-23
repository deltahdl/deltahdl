#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/format_conversion.h"
#include "common/source_loc.h"
#include "common/string_literal.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/design_scopes.h"
#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "simulator/evaluation.h"

namespace delta {

namespace {

size_t CheckFatalFinishNumber(const Expr* expr, bool is_fatal,
                              DiagEngine& diag) {
  if (!is_fatal || expr->args.empty()) return 0;
  const Expr* first_arg = expr->args[0];
  if (first_arg == nullptr || first_arg->kind != ExprKind::kIntegerLiteral) {
    diag.Error((first_arg == nullptr ? expr : first_arg)->range.start,
               "the first argument of $fatal is a finish_number, 0, 1 or 2",
               Subclause("A.1.4"));
  } else if (first_arg->int_val > 2) {
    diag.Error(first_arg->range.start, "finish_number must be 0, 1, or 2",
               Subclause("20.10"));
  }
  return 1;
}

void CheckElabTaskArgsConstant(const Expr* expr, size_t arg_start,
                               std::string_view name, const ScopeMap& scope,
                               DiagEngine& diag) {
  for (size_t i = arg_start; i < expr->args.size(); ++i) {
    const Expr* arg = expr->args[i];
    if (arg == nullptr || arg->kind == ExprKind::kStringLiteral) continue;
    if (!IsConstantExpr(arg, scope)) {
      diag.Error(
          arg->range.start,
          std::format("argument to {} must be a constant expression", name),
          Subclause("20.10.1"));
    }
  }
}

std::string ElabTaskSeverity(bool is_fatal, bool is_error, bool is_warning) {
  if (is_fatal) return "FATAL";
  if (is_error) return "ERROR";
  if (is_warning) return "WARNING";
  return "INFO";
}

Logic4Vec ConstArgValue(const ConstVal& v, Arena& arena) {
  Logic4Vec out = MakeLogic4Vec(arena, v.width);
  const std::vector<uint64_t> kWords = ExtendedWords(v, v.width, false);
  for (size_t i = 0; i < out.nwords; ++i) out.words[i].aval = kWords[i];
  out.is_signed = v.is_signed;
  return out;
}

struct ElabTaskMessage {
  std::string text;
  const Expr* literal_short_of_arguments = nullptr;
};

void AppendLiteral(const Expr* expr, size_t& next, const ScopeMap& scope,
                   Arena& arena, ElabTaskMessage& message) {
  const Expr* literal = expr->args[next++];
  const std::string kFormat = StringLiteralChars(literal->text);
  const size_t kConversions = CountFormatConversions(kFormat);
  std::vector<std::optional<ConstVal>> taken;
  while (next < expr->args.size() && expr->args[next] != nullptr &&
         taken.size() < kConversions) {
    taken.push_back(ConstEvalFull(expr->args[next++], scope));
  }
  if (taken.size() < kConversions) message.literal_short_of_arguments = literal;
  std::vector<Logic4Vec> vals;
  vals.reserve(taken.size());
  for (const std::optional<ConstVal>& value : taken) {
    if (!value) {
      message.text += kFormat;
      return;
    }
    vals.push_back(ConstArgValue(*value, arena));
  }
  message.text += FormatDisplay(kFormat, vals);
}

ElabTaskMessage FormatElabTaskMessage(const Expr* expr, size_t arg_start,
                                      const ScopeMap& scope, Arena& arena) {
  ElabTaskMessage message;
  size_t next = arg_start;
  while (next < expr->args.size()) {
    const Expr* arg = expr->args[next];
    if (arg != nullptr && arg->kind == ExprKind::kStringLiteral) {
      AppendLiteral(expr, next, scope, arena, message);
      continue;
    }
    ++next;
    if (arg == nullptr) {
      message.text += ' ';
    } else if (const auto kValue = ConstEvalFull(arg, scope)) {
      message.text += FormatArgAutoSized(ConstArgValue(*kValue, arena), 'd');
    }
  }
  return message;
}

void ReportLiteralShortOfArguments(const ElabTaskMessage& message,
                                   std::string_view name, DiagEngine& diag) {
  if (message.literal_short_of_arguments == nullptr) return;
  diag.Warning(message.literal_short_of_arguments->range.start,
               std::format("{}: a string literal has more format "
                           "specifications than arguments after it",
                           name),
               Subclause("21.2.1"));
}

}  // namespace

void Elaborator::ValidateElabSystemTask(const ModuleItem* item,
                                        RtlirModule* mod) {
  const Expr* expr = item->init_expr;
  auto name = expr->callee;
  bool is_fatal = name == "$fatal";
  bool is_error = name == "$error";
  bool is_warning = name == "$warning";

  size_t arg_start = CheckFatalFinishNumber(expr, is_fatal, diag_);

  const ScopeMap kScope = BuildConstantScope(mod);
  CheckElabTaskArgsConstant(expr, arg_start, name, kScope, diag_);

  std::string severity = ElabTaskSeverity(is_fatal, is_error, is_warning);
  const ElabTaskMessage kUserMessage =
      FormatElabTaskMessage(expr, arg_start, kScope, arena_);
  ReportLiteralShortOfArguments(kUserMessage, name, diag_);

  std::string message =
      std::format("elaboration {} in scope '{}': {}", severity,
                  GenerateBlockPath(std::string(mod->name), gen_block_path_),
                  kUserMessage.text);

  if (is_fatal || is_error) {
    diag_.Error(item->loc, message, Subclause("20.10.1"));
  } else {
    diag_.Warning(item->loc, message, Subclause("20.10.1"));
  }
  if (is_fatal || is_error) {
    elab_simulation_blocked_ = true;
  }
}

void ReportConstFuncSeverity(const Expr* call, const ScopeMap& locals,
                             DiagEngine& diag, Arena& arena) {
  const bool kFatal = call->callee == "$fatal";
  const bool kError = call->callee == "$error";
  const size_t kArgStart = kFatal ? 1 : 0;
  const ElabTaskMessage kUserMessage =
      FormatElabTaskMessage(call, kArgStart, locals, arena);
  std::string message =
      std::format("elaboration {}: {}",
                  ElabTaskSeverity(kFatal, kError, call->callee == "$warning"),
                  kUserMessage.text);
  const SourceLoc kAt = call->range.start;
  for (const Diagnostic& d : diag.Diagnostics()) {
    if (d.message == message && d.loc.line == kAt.line) return;
  }
  ReportLiteralShortOfArguments(kUserMessage, call->callee, diag);
  if (kFatal || kError) {
    diag.Error(kAt, message, Subclause("20.10.1"));
  } else {
    diag.Warning(kAt, message, Subclause("20.10.1"));
  }
}

}  // namespace delta
