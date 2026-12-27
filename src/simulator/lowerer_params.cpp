#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/queue_dim.h"
#include "elaborator/rtlir.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/deferred_caller.h"
#include "simulator/eval_function_internal.h"
#include "simulator/eval_string.h"
#include "simulator/evaluation.h"
#include "simulator/expr_walk.h"
#include "simulator/lowerer.h"
#include "simulator/lowerer_register.h"
#include "simulator/process.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"
#include "simulator/vcd_dump_state.h"

namespace delta {

static void BindParamLayout(const RtlirParamDecl& p, std::string_view full,
                            uint32_t width, SimContext& ctx, Arena& arena) {
  const DataType* type = ParamValueType(p);
  if (type == nullptr) return;
  if (type->kind == DataTypeKind::kNamed) {
    BindNamedLayout(full, *type, ctx);
    return;
  }
  RegisterAggregateLayout(full, type, width, ctx, arena);
}

static void FillParamArray(std::string_view full, RtlirVariable& var,
                           const Expr* value, SimContext& ctx, Arena& arena) {
  const ArrayInfo* source = value->kind == ExprKind::kIdentifier
                                ? ctx.FindArrayInfo(value->text)
                                : nullptr;
  if (source != nullptr) {
    CopyArrayElements(full, *ctx.FindArrayInfo(full), value->text, *source,
                      ctx);
    return;
  }
  var.init_expr = UnwrapTypedPattern(value);
  InitArrayElements(full, var, ctx, arena);
}

static RtlirVariable CreateParamArray(const RtlirParamDecl& p,
                                      std::string_view full, SimContext& ctx,
                                      Arena& arena) {
  ParamStorageShape shape = ParamStorageShapeOf(p);
  BindParamLayout(p, full, shape.width, ctx, arena);
  const DataType& type = *p.decl_type;
  RtlirVariable var;
  var.name = p.name;
  var.width = shape.width;
  var.is_signed = shape.is_signed;
  const DataType& value_type = *ParamValueType(p);
  var.is_4state = DeclaredTypeIs4State(value_type, ctx);
  var.is_real = DeclaredTypeIsReal(value_type, ctx);
  var.dtype = &type;
  var.elem_type_kind = type.kind;
  var.unpacked_dims = p.unpacked_bounds;
  for (const auto& dim : p.unpacked_bounds) {
    var.unpacked_dim_sizes.push_back(dim.Size());
  }
  const RtlirUnpackedDim& outer = p.unpacked_bounds.front();
  var.unpacked_lo = outer.Low();
  var.unpacked_size = outer.Size();
  var.is_descending = outer.left > outer.right;
  var.num_unpacked_dims = static_cast<uint32_t>(p.unpacked_bounds.size());
  CreateArrayElements(full, var, ctx, arena);
  return var;
}

static const Expr* ParamValueExpr(const RtlirParamDecl& p) {
  return p.override_expr != nullptr ? p.override_expr : p.default_value;
}

static bool HasUnsizedFirstDim(const RtlirParamDecl& p) {
  return p.unpacked_dims != nullptr && (p.unpacked_dims->front() == nullptr ||
                                        IsQueueDim(p.unpacked_dims->front()));
}

static bool HasAssocFirstDim(const RtlirParamDecl& p, SimContext& ctx) {
  return p.unpacked_dims != nullptr &&
         IsAssocIndexDim(p.unpacked_dims->front(), ctx);
}

static std::optional<RtlirVariable> ParamElementShape(const RtlirParamDecl& p,
                                                      SimContext& ctx,
                                                      Arena& arena) {
  const std::vector<Expr*>& dims = *p.unpacked_dims;
  if (dims.size() < 2) return std::nullopt;
  const std::vector<const Expr*> kDims(dims.begin(), dims.end());
  RtlirVariable var;
  ShapeElementsOfDims(kDims, QueueLevelsFrom(dims, 1), var, ctx, arena);
  const ParamStorageShape kStorage = ParamStorageShapeOf(p);
  var.width = kStorage.width;
  var.is_signed = kStorage.is_signed;
  var.dtype = ParamValueType(p);
  var.written_type = var.dtype;
  var.elem_type_kind = var.dtype->kind;
  return var;
}

static bool ParamAwaitsImports(const RtlirParamDecl& p, SimContext& ctx) {
  return !p.is_unbounded && !HasUnsizedFirstDim(p) &&
         p.unpacked_bounds.empty() && !p.is_resolved &&
         !UnfoldedParamEvaluable(p, ctx);
}

void Lowerer::LowerParams(const RtlirModule* mod) {
  for (const auto& p : mod->params) {
    auto* full = arena_.Create<std::string>(
        inst_prefix_ + std::string(p.gen_block_prefix) + std::string(p.name));
    ctx_.Vcd().MarkVcdParameter(*full);
    if (ParamAwaitsImports(p, ctx_)) {
      params_awaiting_imports_.emplace_back(
          [this, mod, &p, full] { LowerParam(*mod, p, *full); });
      continue;
    }
    LowerParam(*mod, p, *full);
  }
  for (const auto& redefined : mod->block_param_overrides) {
    ctx_.RegisterBlockParamOverride(inst_prefix_, redefined.decl,
                                    redefined.init);
  }
}

void Lowerer::LowerParamsAwaitingImports() {
  std::vector<std::function<void()>> awaiting =
      std::move(params_awaiting_imports_);
  params_awaiting_imports_.clear();
  for (const auto& lower : awaiting) lower();
}

static QueueObject* CreateParamQueue(const RtlirParamDecl& p, const Expr* dim,
                                     std::string_view full, SimContext& ctx,
                                     Arena& arena) {
  ParamStorageShape shape = ParamStorageShapeOf(p);
  bool is_4state = DeclaredTypeIs4State(*ParamValueType(p), ctx);
  ctx.CreateVariable(full, shape.width);
  BindParamLayout(p, full, shape.width, ctx, arena);
  QueueObject* q =
      ctx.CreateQueue(full, shape.width, QueueDimMaxSize(dim), is_4state);
  q->is_signed = shape.is_signed;
  ShapePackedElements(ParamValueType(p), q, ctx, arena);
  q->element_kind = ConstantElementKind(*ParamValueType(p), ctx);
  if (dim != nullptr) return q;
  ArrayInfo info;
  info.is_dynamic = true;
  info.elem_width = shape.width;
  info.is_4state = is_4state;
  ctx.RegisterArray(full, info);
  return q;
}

static AssocArrayObject* CreateParamAssoc(const RtlirParamDecl& p,
                                          std::string_view full,
                                          SimContext& ctx, Arena& arena) {
  const Expr* dim = p.unpacked_dims->front();
  ParamStorageShape shape = ParamStorageShapeOf(p);
  const DataType& value_type = *ParamValueType(p);
  bool is_4state = DeclaredTypeIs4State(value_type, ctx);
  Variable* var = ctx.CreateVariable(full, shape.width);
  var->is_real = DeclaredTypeIsReal(value_type, ctx);
  if (var->is_real) ctx.RegisterRealVariable(full);
  if (DeclaredTypeIsString(value_type, ctx)) ctx.RegisterStringVariable(full);
  BindParamLayout(p, full, shape.width, ctx, arena);
  AssocArrayObject* aa =
      ctx.CreateAssocArray(full, shape.width, IsStringIndexDim(dim, ctx),
                           AssocIndexSpec(dim, is_4state, ctx));
  aa->is_signed = shape.is_signed;
  RecordAssocElementType(aa, AssocConstantKindOf(value_type, ctx),
                         ctx.GetVariableStructType(full));
  ShapePackedElements(&value_type, aa, ctx, arena);
  return aa;
}

static bool NamesOwnEnumConstant(const Expr* expr, const RtlirModule& mod) {
  bool found = false;
  ForEachSubExpr(expr, [&](const Expr* e) {
    if (e->kind != ExprKind::kIdentifier) return;
    for (const auto& entry : mod.enum_types) {
      for (const auto& m : entry.second)
        found = found || m.IsVisibleAs(e->text);
    }
  });
  return found;
}

static bool HoldStructParamValue(const RtlirParamDecl& p, std::string_view full,
                                 Variable* var, SimContext& ctx, Arena& arena) {
  const StructTypeInfo* layout = ctx.GetVariableStructType(full);
  if (layout == nullptr || (p.from_override && p.override_expr == nullptr))
    return false;
  const Expr* value = ParamValueExpr(p);
  const Expr* pattern = UnwrapTypedPattern(value);
  bool is_pattern = pattern->kind == ExprKind::kAssignmentPattern;
  if (!is_pattern && layout->is_packed) return false;
  uint32_t width = var->value.width;
  var->value =
      is_pattern ? EvalStructPatternValue(pattern, layout, ctx, arena)
                 : OwnRhsWords(ResizeToWidth(EvalExpr(value, ctx, arena, width),
                                             width, arena),
                               arena);
  return true;
}

namespace {

class InBlocks {
 public:
  InBlocks(std::vector<std::string> blocks, SimContext& ctx)
      : ctx_(ctx),
        blocks_(std::move(blocks)),
        outer_(ctx.ExchangeLoweringGenPrefixes(&blocks_)) {
    SetInnermostOf(&blocks_);
  }
  ~InBlocks() {
    ctx_.ExchangeLoweringGenPrefixes(outer_);
    SetInnermostOf(outer_);
  }
  InBlocks(const InBlocks&) = delete;
  InBlocks& operator=(const InBlocks&) = delete;

 private:
  void SetInnermostOf(const std::vector<std::string>* blocks) {
    const bool kInside = blocks != nullptr && !blocks->empty();
    ctx_.SetLoweringGenBlockPrefix(kInside ? std::string_view(blocks->back())
                                           : std::string_view{});
  }

  SimContext& ctx_;
  std::vector<std::string> blocks_;
  const std::vector<std::string>* outer_;
};

}  // namespace

static std::vector<std::string> BlocksAround(const RtlirParamDecl& p) {
  return {p.scopes.begin(), p.scopes.end()};
}

void Lowerer::FillInValueScope(const RtlirParamDecl& p,
                               const std::function<void()>& fill) {
  if (p.defparam_module != nullptr) {
    Process writer;
    writer.stand_in = true;
    writer.inst_prefix = instance_prefixes_[p.defparam_module];
    writer.gen_prefixes.assign(p.defparam_value_scopes.begin(),
                               p.defparam_value_scopes.end());
    InstallGenBlockConsts(p.defparam_value_consts, &writer);
    CallerStandIn in_writer(&writer, ctx_);
    fill();
    return;
  }
  if (p.override_expr == nullptr) {
    fill();
    return;
  }
  const std::string kOwn = ctx_.ActiveInstancePrefix();
  const InBlocks kInWriter(ctx_.InstanceGenBlocks(kOwn), ctx_);
  ctx_.SetLoweringInstancePrefix(ctx_.InstantiatingPrefix(kOwn));
  fill();
  ctx_.SetLoweringInstancePrefix(kOwn);
}

void Lowerer::FillParamValue(const RtlirParamDecl& p,
                             std::function<void()> fill) {
  if (p.defparam_module != nullptr &&
      !instance_prefixes_.contains(p.defparam_module)) {
    deferred_param_fills_.emplace_back(
        [this, &p, fill = std::move(fill)] { FillInValueScope(p, fill); });
    return;
  }
  FillInValueScope(p, fill);
}

bool Lowerer::LowerUnpackedParam(const RtlirParamDecl& p,
                                 std::string_view full) {
  if (HasUnsizedFirstDim(p)) {
    QueueObject* q =
        CreateParamQueue(p, p.unpacked_dims->front(), full, ctx_, arena_);
    if (auto shape = ParamElementShape(p, ctx_, arena_))
      ShapeQueueElements(q, *shape, ctx_, arena_);
    FillParamValue(p, [this, &p, q] {
      InitQueueFromDeclInit(q, ParamValueExpr(p), ctx_, arena_);
    });
    return true;
  }
  if (HasAssocFirstDim(p, ctx_)) {
    AssocArrayObject* aa = CreateParamAssoc(p, full, ctx_, arena_);
    if (auto shape = ParamElementShape(p, ctx_, arena_))
      ShapeAssocElements(aa, *shape, ctx_, arena_);
    FillParamValue(p, [this, &p, aa] {
      InitAssocFromDeclInit(ParamValueExpr(p), aa, ctx_, arena_);
    });
    return true;
  }
  if (p.unpacked_bounds.empty()) return false;
  RtlirVariable var = CreateParamArray(p, full, ctx_, arena_);
  FillParamValue(p, [this, &p, full, var]() mutable {
    FillParamArray(full, var, ParamValueExpr(p), ctx_, arena_);
  });
  return true;
}

static Logic4Vec FoldedParamBits(const RtlirParamDecl& p, uint32_t width,
                                 Arena& arena) {
  Logic4Vec bits =
      MakeLogic4VecVal(arena, width, static_cast<uint64_t>(p.resolved_value));
  const std::size_t kHighWords =
      std::min<std::size_t>(p.resolved_high_words.size(), bits.nwords - 1);
  for (std::size_t i = 0; i < kHighWords; ++i)
    bits.words[i + 1].aval = p.resolved_high_words[i];
  return bits;
}

void Lowerer::LowerParam(const RtlirModule& mod, const RtlirParamDecl& p,
                         std::string_view full) {
  const InBlocks kInOwn(BlocksAround(p), ctx_);
  if (p.is_unbounded) {
    ctx_.RegisterUnboundedParam(full);
    ctx_.CreateVariable(full, 32);
    return;
  }
  if (LowerUnpackedParam(p, full)) return;
  if (!p.is_resolved && !UnfoldedParamEvaluable(p, ctx_)) return;
  if (p.is_real_value) {
    Logic4Vec real = ToDeclaredReal(
        MakeRealVec(arena_, p.resolved_real, p.value_is_shortreal ? 32 : 64),
        ParamValueType(p), ctx_, arena_);
    auto* rvar = ctx_.CreateVariable(full, real.width);
    rvar->value = real;
    rvar->is_real = true;
    ctx_.RegisterRealVariable(full);
    return;
  }
  if (p.is_string_value) {
    auto chars =
        StripStringZeros(StringToLogic4Vec(arena_, p.resolved_string), arena_);
    auto* svar = ctx_.CreateVariable(full, chars.width);
    svar->value = chars;
    ctx_.RegisterStringVariable(full);
    ctx_.Vcd().SetVcdVarKind(full, DataTypeKind::kString);
    return;
  }
  ParamStorageShape shape = ParamStorageShapeOf(p);
  uint32_t width = shape.width;
  auto* var = ctx_.CreateVariable(full, width);
  BindParamLayout(p, full, width, ctx_, arena_);
  RecordPackedRange(ParamValueType(p), var, ctx_, arena_);
  var->value = FoldedParamBits(p, width, arena_);
  var->is_signed = shape.is_signed;
  FillParamValue(p, [this, &mod, &p, full, var, shape] {
    const bool kHeld = HoldStructParamValue(p, full, var, ctx_, arena_);
    const bool kNamesOwnConstant = p.override_expr == nullptr &&
                                   NamesOwnEnumConstant(p.default_value, mod);
    if (!kHeld && !kNamesOwnConstant)
      ReevaluateParamValue(p, var, ctx_, arena_);
    if (!kHeld && kNamesOwnConstant && p.defparam_module == nullptr) {
      enum_constant_param_fills_.emplace_back([this, &p, var, shape] {
        const InBlocks kInOwn(BlocksAround(p), ctx_);
        ReevaluateParamValue(p, var, ctx_, arena_);
        var->value.is_signed = shape.is_signed;
      });
    }
    var->value.is_signed = shape.is_signed;
  });
}

}  // namespace delta
