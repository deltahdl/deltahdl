#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "elaborator/let_construct.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/evaluation.h"
#include "simulator/process.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

static thread_local std::unordered_set<const ModuleItem*> expanding_lets;
static thread_local std::vector<const Expr*> let_instances;
static thread_local std::unordered_set<const ModuleItem*> block_lets;

static thread_local uint32_t call_context_width = 0;

uint32_t CallContextWidth() { return call_context_width; }

uint32_t SetCallContextWidth(uint32_t width) {
  return std::exchange(call_context_width, width);
}

uint64_t CurrentLetInstance() {
  return let_instances.empty()
             ? 0
             : reinterpret_cast<uint64_t>(let_instances.back());
}

static const Expr* GivenLetActual(const FunctionArg& formal, size_t i,
                                  const Expr* call) {
  const size_t kPositional = call->args.size() - call->arg_names.size();
  if (i < kPositional) return call->args[i];
  const auto kNamed = std::ranges::find(call->arg_names, formal.name);
  return kNamed == call->arg_names.end()
             ? nullptr
             : call->args[kPositional + static_cast<size_t>(std::distance(
                                            call->arg_names.begin(), kNamed))];
}

static std::vector<std::optional<Logic4Vec>> EvalGivenLetActuals(
    const ModuleItem* decl, const Expr* call, SimContext& ctx, Arena& arena) {
  std::vector<std::optional<Logic4Vec>> given(decl->func_args.size());
  for (size_t i = 0; i < given.size(); ++i) {
    const Expr* actual = GivenLetActual(decl->func_args[i], i, call);
    if (actual != nullptr) given[i] = EvalExpr(actual, ctx, arena);
  }
  return given;
}

static Logic4Vec EvalLetDefault(const FunctionArg& formal, SimContext& ctx,
                                Arena& arena) {
  return formal.default_value != nullptr
             ? EvalExpr(formal.default_value, ctx, arena)
             : MakeLogic4Vec(arena, 32);
}

static bool IsLetFormalTwoState(DataTypeKind kind) {
  switch (kind) {
    case DataTypeKind::kBit:
    case DataTypeKind::kByte:
    case DataTypeKind::kShortint:
    case DataTypeKind::kInt:
    case DataTypeKind::kLongint:
      return true;
    default:
      return false;
  }
}

static Logic4Vec ResizeLetActualToFormal(Logic4Vec val,
                                         const DataType& formal_type,
                                         SimContext& ctx, Arena& arena) {
  const DataType* resolved = ctx.PackedTypeBehind(formal_type);
  const auto& dt = resolved != nullptr ? *resolved : formal_type;
  uint32_t formal_width = EvalTypeWidth(dt);
  if (!val.is_real && formal_width > 0 && formal_width != val.width) {
    val = ResizeToWidth(val, formal_width, arena);
  }
  if (!val.is_real) val.is_signed = DeclaredTypeIsSigned(dt, ctx);
  if (IsLetFormalTwoState(dt.kind)) {
    Logic4Vec coerced = ExtractBitField(arena, val, 0, val.width);
    coerced.is_signed = val.is_signed;
    for (uint32_t i = 0; i < coerced.nwords; ++i) {
      coerced.words[i].aval &= ~coerced.words[i].bval;
      coerced.words[i].bval = 0;
    }
    val = coerced;
  }
  return val;
}

static std::vector<Logic4Vec> ValuesOfLetFormals(
    const ModuleItem* decl, const std::vector<std::optional<Logic4Vec>>& given,
    SimContext& ctx, Arena& arena) {
  auto& formals = decl->func_args;
  std::vector<Logic4Vec> vals;
  vals.reserve(formals.size());
  std::vector<const DataType*> types = LetFormalTypes(formals);
  for (size_t i = 0; i < formals.size(); ++i) {
    const std::optional<Logic4Vec>& actual = given[i];
    Logic4Vec val =
        actual.has_value() ? *actual : EvalLetDefault(formals[i], ctx, arena);
    if (types[i] != nullptr) {
      val = ResizeLetActualToFormal(val, *types[i], ctx, arena);
    }
    vals.push_back(val);
  }
  return vals;
}

static void BindLetArgs(const ModuleItem* decl,
                        const std::vector<Logic4Vec>& vals, SimContext& ctx) {
  auto& formals = decl->func_args;
  for (size_t i = 0; i < formals.size(); ++i) {
    auto* var = ctx.CreateLocalVariable(formals[i].name, vals[i].width);
    var->value = vals[i];
    var->is_signed = vals[i].is_signed;
    var->is_real = vals[i].is_real;
    var->is_string = vals[i].is_string;
  }
}

namespace {

class ScopeOfLet {
 public:
  ScopeOfLet(const ModuleItem* decl, SimContext& ctx)
      : decl_(decl),
        ctx_(ctx),
        proc_(ctx.CurrentProcess()),
        of_block_(block_lets.contains(decl)),
        blocks_(ctx.ActiveGenBlocks()),
        lowering_(ctx.ExchangeLoweringGenPrefixes(&blocks_)) {
    const LetHome* home = ctx.FindLetHome(decl);
    if (home != nullptr)
      blocks_.resize(std::min(blocks_.size(), home->gen_depth));
    if (proc_ != nullptr) blocks_.swap(proc_->gen_prefixes);
    LeaveUse();
    ctx.PushScope(home != nullptr ? home->package : std::string_view());
  }
  ~ScopeOfLet() {
    ctx_.PopScope();
    ReturnToUse();
    if (proc_ != nullptr) blocks_.swap(proc_->gen_prefixes);
    ctx_.ExchangeLoweringGenPrefixes(lowering_);
  }
  ScopeOfLet(const ScopeOfLet&) = delete;
  ScopeOfLet& operator=(const ScopeOfLet&) = delete;

 private:
  void LeaveUse() {
    if (of_block_) {
      frames_ = ctx_.TakeFramesInsideThatOf(decl_);
      return;
    }
    frames_ = ctx_.SwapScopeStack({});
    ctx_.PushThis(nullptr);
    ctx_.PushMethodClass(nullptr);
  }
  void ReturnToUse() {
    ctx_.PutFramesBack(std::move(frames_));
    if (of_block_) return;
    ctx_.PopMethodClass();
    ctx_.PopThis();
  }

  const ModuleItem* decl_;
  SimContext& ctx_;
  Process* proc_;
  bool of_block_;
  std::vector<std::string> blocks_;
  const std::vector<std::string>* lowering_;
  std::vector<Scope> frames_;
};

}  // namespace

Logic4Vec EvalLetExpansion(const ModuleItem* decl, const Expr* call,
                           SimContext& ctx, Arena& arena,
                           uint32_t context_width) {
  if (expanding_lets.contains(decl)) {
    ctx.GetDiag().Error(call->range.start,
                        "recursive instantiation of let '" +
                            std::string(decl->name) + "' is not permitted",
                        Subclause("11.12"));
    return MakeAllX(arena, 32);
  }
  const auto kGiven = EvalGivenLetActuals(decl, call, ctx, arena);
  expanding_lets.insert(decl);

  const ScopeOfLet kInside(decl, ctx);
  BindLetArgs(decl, ValuesOfLetFormals(decl, kGiven, ctx, arena), ctx);
  let_instances.push_back(call);
  auto result = EvalExpr(decl->init_expr, ctx, arena, context_width);
  let_instances.pop_back();
  expanding_lets.erase(decl);
  return result;
}

static std::string InstanceLetKey(std::string_view prefix,
                                  std::string_view name) {
  return "let " + std::string(prefix) + std::string(name);
}

void RegisterInstanceLet(SimContext& ctx, std::string_view prefix,
                         ModuleItem* let) {
  ctx.RegisterLetDecl(
      *ctx.GetArena().Create<std::string>(InstanceLetKey(prefix, let->name)),
      let);
}

ModuleItem* FindVisibleLet(SimContext& ctx, std::string_view name) {
  if (ModuleItem* local = ctx.FindLocalLet(name)) return local;
  if (ModuleItem* own =
          ctx.FindLetDecl(InstanceLetKey(ctx.ActiveInstancePrefix(), name)))
    return own;
  return ctx.FindLetDecl(name);
}

void RegisterBlockLet(const Stmt* stmt, SimContext& ctx) {
  ModuleItem* let = stmt->decl_item;
  if (let == nullptr || let->kind != ModuleItemKind::kLetDecl) return;
  block_lets.insert(let);
  if (ctx.HasLocalScope()) {
    ctx.DeclareLocalLet(let->name, let);
  } else {
    ctx.RegisterLetDecl(let->name, let);
  }
}

}  // namespace delta
