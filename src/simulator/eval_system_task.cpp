#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <ostream>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/format_conversion.h"
#include "common/packed_range.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "common/string_literal.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/array_value_receiver.h"
#include "simulator/component_names.h"
#include "simulator/deferred_caller.h"
#include "simulator/eval_call_result.h"
#include "simulator/eval_expr_internal.h"
#include "simulator/eval_format_internal.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/evaluation.h"
#include "simulator/net.h"
#include "simulator/probabilistic_distribution.h"
#include "simulator/process.h"
#include "simulator/scope_hier_name.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/stream_members.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"
#include "simulator/virtual_interface_path.h"

namespace delta {

bool IsPrngSysCall(std::string_view name) {
  return name == "$random" || name == "$urandom" || name == "$urandom_range";
}

Logic4Vec EvalPrngCall(const Expr* expr, SimContext& ctx, Arena& arena,
                       std::string_view name) {
  if (name == "$random") {
    int32_t* seed = ctx.RandomSeed();
    if (!expr->args.empty()) {
      *seed =
          static_cast<int32_t>(EvalExpr(expr->args[0], ctx, arena).ToUint64());
    }
    int32_t result = RtlDistRandom(seed);
    if (!expr->args.empty()) {
      WriteBackDistributionSeed(expr->args[0], *seed, ctx, arena);
    }
    return MakeLogic4VecVal(
        arena, 32, static_cast<uint64_t>(static_cast<uint32_t>(result)));
  }
  if (name == "$urandom") {
    if (!expr->args.empty()) {
      ctx.SeedUrandom(static_cast<uint32_t>(
          EvalExpr(expr->args[0], ctx, arena).ToUint64()));
    }
    return MakeLogic4VecVal(arena, 32, ctx.Urandom32());
  }
  uint32_t max_val = 0;
  uint32_t min_val = 0;
  if (!expr->args.empty()) {
    max_val =
        static_cast<uint32_t>(EvalExpr(expr->args[0], ctx, arena).ToUint64());
  }
  if (expr->args.size() > 1) {
    min_val =
        static_cast<uint32_t>(EvalExpr(expr->args[1], ctx, arena).ToUint64());
  }
  return MakeLogic4VecVal(arena, 32, ctx.UrandomRange(min_val, max_val));
}

static bool IsScalarNet(const Variable& var) {
  return !var.has_packed_range && var.value.width == 1;
}

enum class PercentVArgKind : uint8_t {
  kNoStrength,
  kNetBit,
  kVectorNet,
  kNetMultibitSelect,
};

struct PercentVArg {
  PercentVArgKind kind = PercentVArgKind::kNoStrength;
  const Net* net = nullptr;
  uint32_t bit = 0;
};

static PercentVArg ClassifyNetBitSelect(const Expr* arg, const Net* net,
                                        SimContext& ctx, Arena& arena) {
  if (net->resolved->packed_elem_width > 1)
    return {PercentVArgKind::kNetMultibitSelect};
  auto idx = EvalExpr(arg->index, ctx, arena);
  if (!idx.IsKnown()) return {};
  PackedRange range = net->resolved->BitSelectRange();
  auto declared = static_cast<int64_t>(idx.ToUint64());
  if (!range.Contains(declared)) return {};
  return {PercentVArgKind::kNetBit, net,
          static_cast<uint32_t>(range.OffsetOf(declared))};
}

static bool IsNetName(const Expr* e) {
  return e->kind == ExprKind::kIdentifier || e->kind == ExprKind::kMemberAccess;
}

static const Net* FindNamedNet(const Expr* e, SimContext& ctx) {
  if (e->kind == ExprKind::kIdentifier) return ctx.FindNet(e->text);
  return FindHierarchicalNet(e, ctx);
}

static PercentVArg ClassifyPercentVArg(const Expr* arg, SimContext& ctx,
                                       Arena& arena) {
  if (IsNetName(arg)) {
    const Net* net = FindNamedNet(arg, ctx);
    if (net == nullptr) return {};
    if (!IsScalarNet(*net->resolved)) return {PercentVArgKind::kVectorNet};
    return {PercentVArgKind::kNetBit, net, 0};
  }
  if (arg->kind != ExprKind::kSelect || !IsNetName(arg->base)) return {};
  const Net* net = FindNamedNet(arg->base, ctx);
  if (net == nullptr) return {};
  if (arg->index_end != nullptr) return {PercentVArgKind::kNetMultibitSelect};
  return ClassifyNetBitSelect(arg, net, ctx, arena);
}

bool IsDisplayOrWriteTask(std::string_view name) {
  return name == "$display" || name == "$displayb" || name == "$displayo" ||
         name == "$displayh" || name == "$write" || name == "$writeb" ||
         name == "$writeo" || name == "$writeh";
}

static char DefaultRadixForDisplayWriteTask(std::string_view callee) {
  switch (callee.back()) {
    case 'b':
      return 'b';
    case 'o':
      return 'o';
    case 'h':
      return 'h';
    default:
      return 'd';
  }
}

std::string BytesOfArray(std::string_view name, SimContext& ctx) {
  std::string out;
  auto add = [&out](const Logic4Vec& v) {
    out += static_cast<char>(v.ToUint64() & 0xFFU);
  };
  if (const QueueObject* q = ctx.FindQueue(name)) {
    for (const Logic4Vec& v : q->elements) add(v);
    return out;
  }
  if (const AssocArrayObject* aa = ctx.FindAssocArray(name)) {
    std::vector<Logic4Vec> in_index_order;
    CollectAssocValues(*aa, ctx.GetArena(), in_index_order);
    for (const Logic4Vec& v : in_index_order) add(v);
    return out;
  }
  const ArrayInfo& ai = *ctx.FindArrayInfo(name);
  for (uint32_t i = 0; i < ai.size; ++i) {
    uint32_t idx = ai.is_descending ? ai.lo + ai.size - 1 - i : ai.lo + i;
    std::string elem_name = std::string(name) + "[" + std::to_string(idx) + "]";
    add(ctx.FindVariable(elem_name)->value);
  }
  return out;
}

std::string ByteArrayText(std::string_view name, SimContext& ctx) {
  std::string text = BytesOfArray(name, ctx);
  std::erase(text, '\0');
  return text;
}

UnpackedAggregateKind ClassifyUnpackedAggregate(const Expr* arg,
                                                SimContext& ctx) {
  if (arg->kind != ExprKind::kIdentifier) return UnpackedAggregateKind::kNone;
  auto of_elements = [](DataTypeKind kind, bool are_arrays) {
    return kind == DataTypeKind::kByte && !are_arrays
               ? UnpackedAggregateKind::kByteArray
               : UnpackedAggregateKind::kArray;
  };
  if (const QueueObject* q = ctx.FindQueue(arg->text))
    return of_elements(q->elem_type_kind, q->elements_are_queues);
  if (const AssocArrayObject* aa = ctx.FindAssocArray(arg->text))
    return of_elements(aa->elem_type_kind,
                       aa->elements_are_queues || aa->element_assoc != nullptr);
  if (const ArrayInfo* ai = ctx.FindArrayInfo(arg->text))
    return of_elements(ai->elem_type_kind,
                       ai->elements_are_queues || ai->dim_sizes.size() > 1);
  const StructTypeInfo* st = StructLayoutOfName(arg->text, ctx);
  return st != nullptr && !st->is_packed ? UnpackedAggregateKind::kStruct
                                         : UnpackedAggregateKind::kNone;
}

static Logic4Vec UnformattedLayout(const Logic4Vec& val,
                                   const StructTypeInfo& st, Arena& arena) {
  size_t count =
      st.is_union ? std::min<size_t>(1, st.fields.size()) : st.fields.size();
  auto units_of = [](uint32_t width) { return (width + 31) / 32 * 32; };
  uint32_t total = 0;
  for (size_t m = 0; m < count; ++m) total += units_of(st.fields[m].width);
  Logic4Vec out = MakeLogic4Vec(arena, std::max<uint32_t>(total, 1));
  uint32_t base = 0;
  for (size_t m = 0; m < count; ++m) {
    const StructFieldInfo& field = st.fields[m];
    DepositBitField(out, base,
                    ExtractBitField(arena, val, field.bit_offset, field.width),
                    field.width);
    base += units_of(field.width);
  }
  return out;
}

static const Expr* IndexedArgument(const Expr* arg) {
  return arg->kind == ExprKind::kSelect || arg->kind == ExprKind::kMemberAccess
             ? arg
             : nullptr;
}

namespace {

class FormatRenderer {
 public:
  FormatRenderer(const Expr* call, size_t format_at, SourceLoc loc,
                 SimContext& ctx, Arena& arena)
      : call_(call), last_(format_at), loc_(loc), ctx_(ctx), arena_(arena) {}

  std::string Render(std::string_view fmt) {
    return RenderFormat(fmt, [this](const FormatConversion& conversion) {
      return TextOf(conversion);
    });
  }

  size_t LastTaken() const { return last_; }
  bool RanShort() const { return ran_short_; }

 private:
  std::string TextOf(const FormatConversion& conversion) {
    if (conversion.letter == 'm') return ScopeHierName(ctx_);
    if (conversion.letter == 'l') return LibraryBinding(ctx_);
    const Expr* arg = TakeArgument();
    if (!conversion.IsDefined()) return std::string(conversion.text);
    if (arg == nullptr) return {};
    CallResultReceiverScope receiver(arg, ctx_, arena_);
    const ArrayValueReceiver kArray(arg, ctx_, arena_);
    arg = kArray.Call();
    LhsIndexPin indices(IndexedArgument(arg), ctx_, arena_);
    const Logic4Vec kValue = EvalExpr(arg, ctx_, arena_);
    switch (conversion.letter) {
      case 'p':
        return BuildFormatP(arg, kValue, ctx_);
      case 'v':
        return StrengthOf(arg);
      case 't':
        return TimeOf(kValue, conversion);
      case 'e':
      case 'f':
      case 'g':
        return FormatValue(kValue, conversion);
      default:
        return DataOf(arg, kValue, conversion);
    }
  }

  const Expr* TakeArgument() {
    if (last_ + 1 >= call_->args.size() || call_->args[last_ + 1] == nullptr) {
      ran_short_ = true;
      return nullptr;
    }
    return call_->args[++last_];
  }

  std::string StrengthOf(const Expr* arg) {
    const PercentVArg kNamed = ClassifyPercentVArg(arg, ctx_, arena_);
    switch (kNamed.kind) {
      case PercentVArgKind::kNetBit:
        return FormatStrength(kNamed.net->BitStrength(kNamed.bit));
      case PercentVArgKind::kVectorNet:
        return Refused(
            "a %v format specification takes a scalar reference, and the "
            "argument it consumed is a net declared with a range",
            Subclause("21.2.1.4"));
      case PercentVArgKind::kNetMultibitSelect:
        return Refused(
            "a %v format specification takes a scalar reference, and the "
            "argument it consumed is a select naming more than one bit of a "
            "net",
            Subclause("21.2.1.4"));
      default:
        return {};
    }
  }

  std::string TimeOf(const Logic4Vec& value,
                     const FormatConversion& conversion) {
    const TimeScale& scale = ActiveInstanceTimeScale(ctx_);
    return FormatTime(value, conversion, ctx_.GetTimeFormat(),
                      EffectiveTimeOrder(scale.unit, scale.magnitude));
  }

  std::string DataOf(const Expr* arg, const Logic4Vec& value,
                     const FormatConversion& conversion) {
    const UnpackedAggregateKind kKind = ClassifyUnpackedAggregate(arg, ctx_);
    if (kKind == UnpackedAggregateKind::kNone)
      return FormatValue(value, conversion);
    if (conversion.letter == 's') return StringOf(arg, kKind, conversion);
    if (kKind == UnpackedAggregateKind::kStruct &&
        (conversion.letter == 'u' || conversion.letter == 'z')) {
      return FormatValue(
          UnformattedLayout(value, *StructLayoutOfName(arg->text, ctx_),
                            arena_),
          conversion);
    }
    return Refused(
        "an integer format specifier cannot be applied to an unpacked "
        "aggregate argument",
        Subclause("21.2.1.1"));
  }

  std::string StringOf(const Expr* arg, UnpackedAggregateKind kind,
                       const FormatConversion& conversion) {
    if (kind == UnpackedAggregateKind::kByteArray)
      return PaddedLeft(ByteArrayText(arg->text, ctx_), conversion.width, ' ');
    if (kind == UnpackedAggregateKind::kStruct) {
      return Refused(
          "a string format specifier cannot be applied to an unpacked "
          "structure or union",
          Subclause("21.2.1.7"));
    }
    return Refused(
        "a string format specifier applied to an unpacked array requires "
        "elements of type byte",
        Subclause("21.2.1.7"));
  }

  std::string Refused(const char* reason, Subclause subclause) {
    ctx_.GetDiag().Error(loc_, reason, subclause);
    return {};
  }

  const Expr* call_;
  size_t last_;
  SourceLoc loc_;
  SimContext& ctx_;
  Arena& arena_;
  bool ran_short_ = false;
};

}  // namespace

static bool AppendUnpackedArrayArg(const Expr* arg, SimContext& ctx,
                                   std::string& output) {
  UnpackedAggregateKind agg = ClassifyUnpackedAggregate(arg, ctx);
  if (agg == UnpackedAggregateKind::kNone) return false;
  if (agg == UnpackedAggregateKind::kByteArray) {
    output += ByteArrayText(arg->text, ctx);
  } else {
    ctx.GetDiag().Error(
        arg->range.start,
        "unformatted unpacked argument to a display or write task is illegal "
        "unless it is an unpacked array of byte",
        Subclause("21.2.1.1"));
  }
  return true;
}

struct DisplayText {
  std::string& text;
  char default_radix;
};

static void AppendDisplayArg(const Expr* expr, size_t& i, SimContext& ctx,
                             Arena& arena, DisplayText out) {
  const Expr* arg = expr->args[i];
  if (arg == nullptr) {
    out.text += ' ';
    return;
  }
  if (arg->kind == ExprKind::kStringLiteral) {
    FormatRenderer renderer(expr, i, arg->range.start, ctx, arena);
    out.text += renderer.Render(StringLiteralChars(arg->text));
    i = renderer.LastTaken();
    if (renderer.RanShort()) {
      ctx.GetDiag().Warning(arg->range.start,
                            std::string(expr->callee) +
                                ": a string literal has more format "
                                "specifications than arguments after it",
                            Subclause("21.2.1"));
    }
    return;
  }
  if (AppendUnpackedArrayArg(arg, ctx, out.text)) return;
  auto val = EvalExpr(arg, ctx, arena);
  char spec = val.is_string ? 's' : out.default_radix;
  out.text += FormatArgAutoSized(val, spec);
}

std::string RenderDisplayArgList(const Expr* expr, size_t first,
                                 char default_radix, SimContext& ctx,
                                 Arena& arena) {
  std::string output;
  DisplayText out{output, default_radix};
  for (size_t i = first; i < expr->args.size(); ++i)
    AppendDisplayArg(expr, i, ctx, arena, out);
  return output;
}

std::string FormatDisplayArgs(const Expr* expr, size_t fmt_index,
                              const std::string& fmt, SimContext& ctx,
                              Arena& arena) {
  return FormatRenderer(expr, fmt_index, expr->range.start, ctx, arena)
      .Render(fmt);
}

void ExecDisplayWrite(const Expr* expr, SimContext& ctx, Arena& arena) {
  expr = WithArgumentsNamed(expr, Naming::kStrict, ctx, arena);
  ctx.Out() << RenderDisplayArgList(
      expr, 0, DefaultRadixForDisplayWriteTask(expr->callee), ctx, arena);
  if (expr->callee.starts_with("$display")) ctx.Out() << "\n";
}

void EmitSeverityHeader(SimContext& ctx, std::string_view prefix,
                        std::string_view msg, std::ostream& os, SourceLoc loc) {
  std::string scope = ScopeHierName(ctx);
  const SourceManager& sources = ctx.GetDiag().Sources();
  SourceLoc origin = sources.ResolveToOrigin(loc);
  uint32_t line = origin.line;
  os << "[" << ctx.CurrentTime().ticks << "] " << prefix << " " << scope;
  if (line != 0) {
    os << " (" << sources.FilePath(origin.file_id) << ":" << line << ")";
  }
  if (!msg.empty()) os << ": " << msg;
  os << "\n";
  if (prefix == "ERROR" || prefix == "FATAL") ctx.NoteRuntimeError();
}

void ExecSeverityTask(const Expr* expr, SimContext& ctx, Arena& arena,
                      const char* prefix, std::ostream& os) {
  size_t start_idx = 0;
  if (std::string_view(prefix) == "FATAL" && !expr->args.empty()) {
    if (expr->args[0]->kind != ExprKind::kStringLiteral) {
      EvalExpr(expr->args[0], ctx, arena);
      start_idx = 1;
    }
  }
  std::string msg;
  DisplayText out{msg, 'd'};
  for (size_t i = start_idx; i < expr->args.size(); ++i) {
    AppendDisplayArg(expr, i, ctx, arena, out);
  }
  EmitSeverityHeader(ctx, prefix, msg, os, expr->range.start);
}

Logic4Vec EvalDeferredPrint(const Expr* expr, SimContext& ctx, Arena& arena) {
  auto* event = ctx.GetScheduler().GetEventPool().Acquire();
  std::shared_ptr<Process> caller = SnapshotCallingProcess(ctx);
  event->callback = [expr, caller, &ctx, &arena]() {
    CallerStandIn stand_in(caller.get(), ctx);
    ctx.SetDeferredBindingScope(caller->inst_prefix);
    ExecDisplayWrite(expr, ctx, arena);
    ctx.SetDeferredBindingScope(std::nullopt);
    ctx.Out() << "\n";
  };
  ctx.GetScheduler().ScheduleEvent(ctx.CurrentTime(), Region::kPostponed,
                                   event);
  return MakeLogic4VecVal(arena, 1, 0);
}

bool IsStrobeTask(std::string_view name) {
  return name == "$strobe" || name == "$strobeb" || name == "$strobeo" ||
         name == "$strobeh";
}

}  // namespace delta
