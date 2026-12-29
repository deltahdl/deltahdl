#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/format_conversion.h"
#include "common/source_loc.h"
#include "common/string_literal.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/const_func_names.h"
#include "elaborator/design_scopes.h"
#include "elaborator/elab_messages.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/referenced_enumerations.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/time_literal_scale.h"
#include "elaborator/type_eval.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "parser/time_resolve.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context_types.h"

namespace delta {

namespace {

size_t CheckFatalFinishNumber(const Expr* expr, bool is_fatal,
                              DiagEngine& diag) {
  if (!is_fatal || !expr->has_arg_list) return 0;
  const Expr* first_arg = expr->args.empty() ? nullptr : expr->args[0];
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

std::string_view ElabTaskSeverity(std::string_view task) {
  if (task == "$fatal") return "FATAL";
  if (task == "$error") return "ERROR";
  if (task == "$warning") return "WARNING";
  return "INFO";
}

Logic4Vec ConstArgValue(const ConstVal& v, Arena& arena) {
  Logic4Vec out = MakeLogic4Vec(arena, v.width);
  const std::vector<uint64_t> kWords = ExtendedWords(v, v.width, false);
  for (size_t i = 0; i < out.nwords; ++i) out.words[i].aval = kWords[i];
  out.is_signed = v.is_signed;
  return out;
}

bool IsWrittenInLiterals(const Expr* expr) {
  return expr->kind == ExprKind::kStringLiteral ||
         (!expr->elements.empty() &&
          std::ranges::all_of(expr->elements, IsWrittenInLiterals));
}

std::optional<Logic4Vec> StringArgValue(const Expr* written,
                                        const ScopeMap& scope, Arena& arena) {
  if (IsWrittenInLiterals(written)) return std::nullopt;
  return ConstEvalString(written, scope)
      .transform([&arena](const std::string& characters) {
        Logic4Vec text = StringToLogic4Vec(arena, characters);
        text.is_string = true;
        return text;
      });
}

std::optional<Logic4Vec> FoldArgValue(const Expr* written,
                                      const ScopeMap& scope, Arena& arena) {
  if (written == nullptr) return std::nullopt;
  if (IsRealConstant(written)) {
    return ConstEvalReal(written, scope).transform([&arena](double value) {
      return MakeRealVec(arena, value, 64);
    });
  }
  if (auto text = StringArgValue(written, scope, arena)) return text;
  return ConstEvalFull(written, scope)
      .transform([&arena](const ConstVal& value) {
        return ConstArgValue(value, arena);
      });
}

std::vector<ElabTaskArg> FoldElabTaskArgs(const Expr* call, size_t first,
                                          const ScopeMap& scope, Arena& arena) {
  std::vector<ElabTaskArg> args;
  args.reserve(call->args.size());
  for (size_t i = first; i < call->args.size(); ++i) {
    ElabTaskArg& arg = args.emplace_back();
    arg.written = call->args[i];
    arg.value = FoldArgValue(arg.written, scope, arena);
  }
  return args;
}

struct ElabTaskText {
  std::string text;
  const Expr* literal_short_of_arguments = nullptr;
};

std::string PatternText(const ElabTaskArg& arg, const Logic4Vec& value) {
  const auto kNamed = std::ranges::find_if(
      arg.enumeration,
      [wanted = LongintValue(value)](const RtlirEnumMember& member) {
        return member.xz_value == nullptr && member.value == wanted;
      });
  if (kNamed != arg.enumeration.end()) return std::string(kNamed->name);
  return FormatSingularForP(value,
                            arg.written->kind == ExprKind::kStringLiteral);
}

std::string TimeText(const FormatConversion& conversion, const Logic4Vec& value,
                     const ElabMessage& message) {
  TimeFormatSpec time_format;
  time_format.units_number = message.precision_order;
  return FormatTime(value, conversion, time_format, message.time_order);
}

std::string ConstArgText(const FormatConversion& conversion,
                         const ElabTaskArg& arg, const Logic4Vec& value,
                         const ElabMessage& message) {
  switch (conversion.letter) {
    case 'p':
      return PatternText(arg, value);
    case 't':
      return TimeText(conversion, value, message);
    case 'v':
      return {};
    default:
      return FormatValue(value, conversion);
  }
}

void AppendLiteral(const ElabMessage& message, const std::string& scope,
                   size_t& next, ElabTaskText& out) {
  const Expr* literal = message.args[next++].written;
  const std::string kFormat = StringLiteralChars(literal->text);
  const size_t kConversions = CountFormatConversions(kFormat);
  std::vector<std::pair<const ElabTaskArg*, Logic4Vec>> taken;
  bool all_folded = true;
  while (next < message.args.size() && message.args[next].written != nullptr &&
         taken.size() < kConversions) {
    const ElabTaskArg& arg = message.args[next++];
    all_folded = all_folded && arg.value.has_value();
    taken.emplace_back(&arg, arg.value.value_or(Logic4Vec{}));
  }
  if (taken.size() < kConversions) out.literal_short_of_arguments = literal;
  if (!all_folded) {
    out.text += kFormat;
    return;
  }
  size_t used = 0;
  out.text += RenderFormat(
      kFormat, [&](const FormatConversion& conversion) -> std::string {
        if (conversion.letter == 'm') return scope;
        if (conversion.letter == 'l') return message.library_cell;
        if (used == taken.size()) return {};
        const auto& [kArg, kValue] = taken[used++];
        return ConstArgText(conversion, *kArg, kValue, message);
      });
}

ElabTaskText TextOf(const ElabMessage& message, const std::string& scope) {
  ElabTaskText out;
  size_t next = 0;
  while (next < message.args.size()) {
    const ElabTaskArg& arg = message.args[next];
    if (arg.written != nullptr &&
        arg.written->kind == ExprKind::kStringLiteral) {
      AppendLiteral(message, scope, next, out);
      continue;
    }
    ++next;
    if (arg.written == nullptr) {
      out.text += ' ';
    } else if (arg.value) {
      out.text +=
          FormatArgAutoSized(*arg.value, arg.value->is_string ? 's' : 'd');
    }
  }
  return out;
}

bool SameMessage(const ElabMessage& a, const ElabMessage& b) {
  return a.call == b.call && a.below == b.below &&
         a.text_without_scope == b.text_without_scope;
}

bool BlocksSimulation(const ElabMessage& message) {
  return message.call->callee == "$fatal" || message.call->callee == "$error";
}

void PrintElabMessage(const ElabMessage& message, const std::string& instance,
                      DiagEngine& diag) {
  const std::string kScope = instance + message.below;
  const std::string kText = std::format("elaboration {} in scope '{}': {}",
                                        ElabTaskSeverity(message.call->callee),
                                        kScope, TextOf(message, kScope).text);
  const SourceLoc kAt = message.call->range.start;
  if (BlocksSimulation(message)) {
    diag.Error(kAt, kText, Subclause("20.10.1"));
  } else {
    diag.Warning(kAt, kText, Subclause("20.10.1"));
  }
}

using InstanceVisitor =
    std::function<void(const RtlirModule&, const std::string& path)>;

void ForEachInstance(const RtlirModule& mod, const std::string& path,
                     const InstanceVisitor& visit) {
  visit(mod, path);
  for (const RtlirModuleInst& child : mod.children) {
    if (child.resolved != nullptr)
      ForEachInstance(*child.resolved, ChildInstancePath(path, child), visit);
  }
}

ConstFuncHome HomeOf(const ModuleItem* func, const CompilationUnit& unit) {
  const std::string kName(func->name);
  const RtlirModule* caller = RegisteredModule();
  if (caller != nullptr && std::ranges::contains(caller->decl->items, func))
    return {.module = caller,
            .package = nullptr,
            .scope = "." + kName,
            .scale = caller->timescale};
  const TimeScale kUnitScale = CompilationUnitTimescale(unit);
  const auto kPackage =
      std::ranges::find_if(unit.packages, [func](const PackageDecl* pkg) {
        return std::ranges::contains(pkg->items, func);
      });
  if (kPackage == unit.packages.end())
    return {.module = nullptr,
            .package = nullptr,
            .scope = "$unit::" + kName,
            .scale = kUnitScale};
  return {.module = nullptr,
          .package = *kPackage,
          .scope = std::string((*kPackage)->name) + "::" + kName,
          .scale = PackageTimescale(**kPackage, kUnitScale)};
}

std::string LibraryCellOf(const RtlirModule* mod) {
  return mod == nullptr ? std::string()
                        : std::format("{}.{}", mod->library, mod->name);
}

const DataType* EnumerationWritten(const DataType& type,
                                   const TypedefMap& typedefs) {
  for (const DataType* named : TypesInChain(type, typedefs)) {
    if (named->kind == DataTypeKind::kEnum)
      return named->enum_array_dims.empty() ? named : nullptr;
    if (named->packed_dim_left != nullptr) return nullptr;
  }
  return nullptr;
}

template <typename T>
class HeldDuringCall {
 public:
  HeldDuringCall(T& held, T during)
      : held_(held), before_(std::exchange(held, std::move(during))) {}
  ~HeldDuringCall() { held_ = std::move(before_); }
  HeldDuringCall(const HeldDuringCall&) = delete;
  HeldDuringCall& operator=(const HeldDuringCall&) = delete;
  HeldDuringCall(HeldDuringCall&&) = delete;
  HeldDuringCall& operator=(HeldDuringCall&&) = delete;

 private:
  T& held_;
  T before_;
};

void ReportLiteralShortOfArguments(const Expr* literal, std::string_view task,
                                   DiagEngine& diag) {
  if (literal == nullptr) return;
  diag.Warning(literal->range.start,
               std::format("{}: a string literal has more format "
                           "specifications than arguments after it",
                           task),
               Subclause("21.2.1"));
}

}  // namespace

void Elaborator::RecordElabMessage(const RtlirModule* holder,
                                   ElabMessage message) {
  std::vector<ElabMessage>& held = elab_messages_[holder];
  ElabTaskText shown = TextOf(message, {});
  message.text_without_scope = std::move(shown.text);
  if (std::ranges::any_of(held, [&message](const ElabMessage& earlier) {
        return SameMessage(earlier, message);
      }))
    return;
  ReportLiteralShortOfArguments(shown.literal_short_of_arguments,
                                message.call->callee, diag_);
  held.push_back(std::move(message));
}

void Elaborator::FindEnumerations(std::vector<ElabTaskArg>& args,
                                  const RtlirModule* mod,
                                  const ScopeMap& constants) const {
  for (ElabTaskArg& arg : args) {
    if (!arg.value) continue;
    const std::optional<DataType> kType = TypeRefExprType(arg.written, mod);
    if (!kType) continue;
    const DataType* enumeration = EnumerationWritten(*kType, typedefs_);
    if (enumeration == nullptr) continue;
    arg.enumeration =
        mod != nullptr
            ? MembersReferredTo(*mod, *enumeration,
                                {.typedefs = typedefs_,
                                 .constants = constants,
                                 .arena = arena_})
            : FoldEnumMembers(enumeration->enum_members, constants, arena_);
  }
}

void Elaborator::ValidateElabSystemTask(const ModuleItem* item,
                                        RtlirModule* mod) {
  const Expr* expr = item->init_expr;
  const size_t kArgStart =
      CheckFatalFinishNumber(expr, expr->callee == "$fatal", diag_);
  const ScopeMap kScope = BuildConstantScope(mod);
  CheckElabTaskArgsConstant(expr, kArgStart, expr->callee, kScope, diag_);
  std::vector<ElabTaskArg> args =
      FoldElabTaskArgs(expr, kArgStart, kScope, arena_);
  FindEnumerations(args, mod, kScope);
  RecordElabMessage(mod, {.call = expr,
                          .below = GenerateBlockPath({}, gen_block_path_),
                          .library_cell = LibraryCellOf(mod),
                          .time_order = EffectiveTimeOrder(
                              mod->timescale.unit, mod->timescale.magnitude),
                          .precision_order = GlobalTimePrecisionOrder(unit_),
                          .args = std::move(args)});
}

std::vector<ElabTaskArg> Elaborator::FoldConstFuncTaskArgs(
    const ConstFuncSeverityCall& call, const ConstFuncHome& home) {
  std::vector<ElabTaskArg> args = FoldElabTaskArgs(
      call.task, call.task->callee == "$fatal" ? 1 : 0, call.locals, arena_);
  const ConstFuncNames kNames = NamesVisibleAt(call, arena_);
  TypedefMap types = typedefs_;
  for (const ModuleItem* item : kNames.types)
    types.insert_or_assign(item->name, item->typedef_type);
  const HeldDuringCall kTypes(typedefs_, std::move(types));
  const HeldDuringCall kBlocks(gen_prefix_scopes_, {});
  const HeldDuringCall kLocals(type_ref_block_vars_, {});
  const HeldDuringCall kPackage(type_ref_package_, home.package);
  const HeldDuringCall kOutsideModules(type_ref_in_unit_procedure_,
                                       home.module == nullptr);
  InLocals(kNames.values,
           [&] { FindEnumerations(args, home.module, call.locals); });
  return args;
}

void Elaborator::RecordConstFuncSeverity(const ConstFuncSeverityCall& call) {
  const ConstFuncHome kHome = HomeOf(call.func, *unit_);
  RecordElabMessage(kHome.module,
                    {.call = call.task,
                     .below = kHome.scope + call.blocks,
                     .library_cell = LibraryCellOf(RegisteredModule()),
                     .time_order = EffectiveTimeOrder(kHome.scale.unit,
                                                      kHome.scale.magnitude),
                     .precision_order = GlobalTimePrecisionOrder(unit_),
                     .args = FoldConstFuncTaskArgs(call, kHome)});
}

void Elaborator::RefoldElabMessages(RtlirModule* mod) {
  if (!elab_messages_.contains(mod)) return;
  const ScopeMap kScope = BuildConstantScope(mod, {});
  std::vector<ElabMessage>& held = elab_messages_[mod];
  for (size_t i = 0; i < held.size(); ++i) {
    if (!held[i].below.empty()) continue;
    std::vector<ElabTaskArg> args = held[i].args;
    for (ElabTaskArg& arg : args) {
      if (auto value = FoldArgValue(arg.written, kScope, arena_))
        arg.value = value;
    }
    held[i].args = std::move(args);
  }
}

void Elaborator::PrintElabMessages(RtlirDesign& design) {
  auto print = [&](const RtlirModule* holder, const std::string& path) {
    auto held = elab_messages_.find(holder);
    if (held == elab_messages_.end()) return;
    for (const ElabMessage& message : held->second) {
      PrintElabMessage(message, path, diag_);
      design.simulation_blocked |= BlocksSimulation(message);
    }
  };
  if (elab_messages_.empty()) return;
  print(nullptr, {});
  for (const RtlirModule* top : design.top_modules) {
    ForEachInstance(*top, std::string(top->name),
                    [&](const RtlirModule& mod, const std::string& path) {
                      print(&mod, path);
                    });
  }
}

}  // namespace delta
