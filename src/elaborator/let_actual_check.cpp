#include "elaborator/let_actual_check.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/bit_stream_width.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_classes_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/let_construct.h"
#include "elaborator/let_name_frames.h"
#include "elaborator/net_data_type.h"
#include "elaborator/queue_dim.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {
namespace {

bool IsIntegralOrRealLike(const DataType& t) {
  return t.kind == DataTypeKind::kStruct || t.kind == DataTypeKind::kUnion ||
         IsIntegralType(t.kind) || IsRealType(t.kind);
}

bool IsBitStreamKind(DataTypeKind kind) {
  return kind == DataTypeKind::kString || IsIntegralType(kind);
}

bool IsBitStreamType(const DataType& t, const TypedefMap& typedefs);

bool IsBitStreamMember(const StructMember& m, const TypedefMap& typedefs) {
  if (m.nested_type != nullptr)
    return IsBitStreamType(*m.nested_type, typedefs);
  if (m.type_kind != DataTypeKind::kNamed) return IsBitStreamKind(m.type_kind);
  const DataType* named = MemberNamedType(m, typedefs);
  const DataType* end =
      named != nullptr ? TypeAtChainEnd(*named, typedefs) : nullptr;
  return end == nullptr || IsBitStreamType(*end, typedefs);
}

bool IsBitStreamType(const DataType& t, const TypedefMap& typedefs) {
  if (t.kind != DataTypeKind::kStruct && t.kind != DataTypeKind::kUnion)
    return IsBitStreamKind(t.kind);
  if (t.is_packed || t.is_soft) return true;
  if (t.kind == DataTypeKind::kUnion) return false;
  return std::ranges::all_of(t.struct_members, [&](const StructMember& m) {
    return IsBitStreamMember(m, typedefs);
  });
}

bool ActualFitsFormal(const DataType& actual, const DataType& formal,
                      const TypedefMap& typedefs) {
  if (actual.kind == DataTypeKind::kString)
    return IsBitStreamType(formal, typedefs);
  if (formal.kind == DataTypeKind::kString)
    return IsBitStreamType(actual, typedefs);
  return IsCastCompatible(actual, formal) ||
         (IsIntegralOrRealLike(actual) && IsIntegralOrRealLike(formal));
}

struct SideDim {
  const Expr* dim;
  const NameFrame* scope;
};

struct TypeAt {
  const DataType* type;
  const NameFrame* scope;
};

struct ResolvedSide {
  const DataType* end = nullptr;
  const ClassDecl* cls = nullptr;
  std::vector<SideDim> dims;
};

enum class Verdict : std::uint8_t { kFits, kFails, kUnknown };

enum class DimKind : std::uint8_t { kFixed, kDynamic, kAssociative };

struct DimShape {
  DimKind kind = DimKind::kFixed;
  std::optional<uint32_t> count;
};

Verdict Both(Verdict a, Verdict b) {
  if (a == Verdict::kFails || b == Verdict::kFails) return Verdict::kFails;
  if (a == Verdict::kUnknown || b == Verdict::kUnknown)
    return Verdict::kUnknown;
  return Verdict::kFits;
}

Verdict FitsWhen(bool fits) { return fits ? Verdict::kFits : Verdict::kFails; }

const DataType* WithImplicitNetType(const DataType& type, Arena& arena) {
  if (!IsNetTypeKind(type.kind)) return &type;
  auto* logic = arena.Create<DataType>(type);
  logic->kind = DataTypeKind::kLogic;
  return logic;
}

bool DeclaresHiddenMember(const ClassDecl* cls, const CompilationUnit* unit) {
  for (; cls != nullptr; cls = FindBaseClass(cls, unit)) {
    for (const ClassMember* m : cls->members) {
      if (m->is_local || m->is_protected) return true;
    }
  }
  return false;
}

bool IsBlockLet(const Stmt* s) {
  return s->kind == StmtKind::kBlockItemDecl &&
         s->decl_item->kind == ModuleItemKind::kLetDecl;
}

void AddDims(ResolvedSide& side, const std::vector<Expr*>* dims,
             const NameFrame* scope) {
  if (dims == nullptr) return;
  for (const Expr* dim : *dims) side.dims.push_back({dim, scope});
}

Verdict SlowestDimensionsAssign(const DimShape& actual,
                                const DimShape& formal) {
  if (actual.kind == DimKind::kAssociative ||
      formal.kind == DimKind::kAssociative)
    return actual.kind == formal.kind ? Verdict::kUnknown : Verdict::kFails;
  if (formal.kind != DimKind::kFixed) return Verdict::kFits;
  if (actual.kind != DimKind::kFixed || !actual.count || !formal.count)
    return Verdict::kUnknown;
  return FitsWhen(*actual.count == *formal.count);
}

Verdict FasterDimensionsMatch(const DimShape& actual, const DimShape& formal) {
  if (actual.kind != DimKind::kFixed || formal.kind != DimKind::kFixed ||
      !actual.count || !formal.count)
    return Verdict::kUnknown;
  return FitsWhen(*actual.count == *formal.count);
}

struct BoundFormal {
  const FunctionArg& arg;
  const DataType* type;
  const NameFrame& scope;
};

class LetActualWalk {
 public:
  LetActualWalk(const LetActualContext& ctx, const PackageFrames& packages,
                ClassFrames& classes, const NameFrame& unit,
                const NameFrame& parameter_frame)
      : ctx_(ctx),
        packages_(packages),
        classes_(classes),
        unit_(unit),
        parameter_frame_(parameter_frame) {}

  void CheckItems(const std::vector<ModuleItem*>& items,
                  const NameFrame& frame) const {
    for (const ModuleItem* item : items) CheckItem(item, frame);
  }

  void DeclareImplicit(NameFrame& frame,
                       const std::vector<ModuleItem*>& items) const {
    if (ctx_.implicit_nets) DeclareImplicitNets(frame, items);
  }

 private:
  void CheckItem(const ModuleItem* item, const NameFrame& frame) const {
    switch (item->kind) {
      case ModuleItemKind::kGenerateIf:
      case ModuleItemKind::kGenerateFor:
      case ModuleItemKind::kGenerateCase:
        CheckGenerate(item, frame);
        return;
      case ModuleItemKind::kLetDecl:
        CheckLet(item, frame);
        return;
      case ModuleItemKind::kFunctionDecl:
      case ModuleItemKind::kTaskDecl:
        CheckSubroutine(item, frame);
        return;
      default:
        break;
    }
    CheckExpr(item->assign_lhs, frame);
    CheckExpr(item->assign_rhs, frame);
    CheckExpr(item->init_expr, frame);
    CheckStmt(item->body, frame);
    CheckBody(item->func_body_stmts, frame);
  }

  void CheckGenerate(const ModuleItem* item, const NameFrame& frame) const {
    if (item->kind == ModuleItemKind::kGenerateCase) {
      for (const GenerateCaseItem& choice : item->gen_case_items)
        CheckGenerateBlock(choice.body, frame, {});
      return;
    }
    const bool kLoop = item->kind == ModuleItemKind::kGenerateFor;
    CheckGenerateBlock(item->gen_body, frame,
                       kLoop ? item->gen_init->var_name : std::string_view{});
    if (item->gen_else != nullptr) CheckGenerate(item->gen_else, frame);
  }

  void CheckGenerateBlock(const std::vector<ModuleItem*>& items,
                          const NameFrame& frame,
                          std::string_view genvar) const {
    NameFrame block(&frame);
    DeclareOther(block, genvar);
    DeclareScope(block, items, packages_);
    DeclareImplicit(block, items);
    CheckItems(items, block);
  }

  void CheckSubroutine(const ModuleItem* item, const NameFrame& frame) const {
    if (!item->method_class.empty()) return;
    NameFrame formals(&frame);
    DeclareOther(formals, item->name);
    for (const FunctionArg& arg : item->func_args)
      DeclareOther(formals, arg.name);
    CheckBody(item->func_body_stmts, formals);
  }

  void CheckBody(const std::vector<Stmt*>& stmts,
                 const NameFrame& frame) const {
    std::vector<Stmt*> present = stmts;
    std::erase(present, nullptr);
    if (present.empty()) return;
    NameFrame body(&frame);
    DeclareStatements(body, present, packages_);
    for (const Stmt* s : present) CheckStmt(s, body);
  }

  void CheckLet(const ModuleItem* let, const NameFrame& frame) const {
    const std::vector<const DataType*> kTypes = LetFormalTypes(let->func_args);
    for (size_t i = 0; i < kTypes.size(); ++i) {
      const FunctionArg& formal = let->func_args[i];
      CheckActual(formal.default_value, {formal, kTypes[i], frame}, frame);
    }
    NameFrame body(&frame);
    for (const FunctionArg& arg : let->func_args) DeclareOther(body, arg.name);
    CheckExpr(let->init_expr, body);
  }

  void CheckStmt(const Stmt* s, const NameFrame& frame) const {
    if (s == nullptr) return;
    if (IsBlockLet(s)) {
      CheckLet(s->decl_item, frame);
      return;
    }
    NameFrame own(&frame);
    DeclareStatementScope(own, s, packages_);
    ForEachChildExpr(s, [&](Expr* const& e) { CheckExpr(e, own); });
    ForEachChildStmt(s, [&](Stmt* const& sub) { CheckStmt(sub, own); });
  }

  void CheckExpr(const Expr* e, const NameFrame& frame) const {
    auto check = [this, &frame](const Expr* under) { CheckCall(under, frame); };
    ForEachExprUnder(e, check);
  }

  void CheckCall(const Expr* e, const NameFrame& frame) const {
    if (e->kind != ExprKind::kCall || e->lhs == nullptr) return;
    const NameBinding* callee = Callee(*e->lhs, frame);
    if (callee == nullptr || callee->kind != NameKind::kLet) return;
    const auto& formals = callee->item->func_args;
    const std::vector<const DataType*> kTypes = LetFormalTypes(formals);
    const size_t kPositional = e->args.size() - e->arg_names.size();
    for (size_t i = 0; i < formals.size(); ++i) {
      const int kAt = ResolveActualArgIndex(e, i, formals[i].name, kPositional);
      if (kAt >= 0)
        CheckActual(e->args[static_cast<size_t>(kAt)],
                    {formals[i], kTypes[i], *callee->scope}, frame);
    }
  }

  const NameBinding* Callee(const Expr& callee, const NameFrame& frame) const {
    if (callee.kind == ExprKind::kIdentifier) return Named(callee, frame);
    if (callee.kind != ExprKind::kMemberAccess || !callee.is_scope_resolution ||
        callee.lhs->kind != ExprKind::kIdentifier)
      return nullptr;
    const NameBinding* prefix = FindName(frame, callee.lhs->text);
    if (prefix != nullptr && (prefix->kind == NameKind::kClass ||
                              prefix->kind == NameKind::kTypedef))
      return nullptr;
    return FindOwnName(packages_.Find(callee.lhs->text), callee.rhs->text);
  }

  const NameBinding* Named(const Expr& id, const NameFrame& frame) const {
    if (id.scope_prefix == "$unit") return FindOwnName(&unit_, id.text);
    if (!id.scope_prefix.empty()) return nullptr;
    return FindName(frame, id.text);
  }

  void CheckActual(const Expr* actual, const BoundFormal& formal,
                   const NameFrame& call_scope) const {
    if (formal.type == nullptr || formal.type->kind == DataTypeKind::kEvent ||
        actual == nullptr || actual->kind != ExprKind::kIdentifier)
      return;
    const NameBinding* variable = Named(*actual, call_scope);
    if (variable == nullptr || variable->kind != NameKind::kVariable) return;
    const std::optional<ResolvedSide> kActual =
        Resolve(*variable->type, variable->dims, *variable->scope);
    const std::optional<ResolvedSide> kFormal =
        Resolve(*formal.type, &formal.arg.unpacked_dims, formal.scope);
    if (!kActual || !kFormal || Judge(*kActual, *kFormal) != Verdict::kFails)
      return;
    ctx_.diag.Error(
        actual->range.start,
        std::format("let actual argument '{}' is not cast compatible with the "
                    "type of formal '{}'",
                    actual->text, formal.arg.name),
        Subclause("11.12"));
  }

  std::optional<ResolvedSide> Resolve(const DataType& type,
                                      const std::vector<Expr*>* dims,
                                      const NameFrame& scope) const {
    ResolvedSide side;
    AddDims(side, dims, &scope);
    TypeAt at{&type, &scope};
    std::unordered_set<const DataType*> followed;
    while (followed.insert(at.type).second) {
      if (at.type->type_ref_expr != nullptr) return std::nullopt;
      if (at.type->kind != DataTypeKind::kNamed) {
        side.end = WithImplicitNetType(*at.type, ctx_.arena);
        return side;
      }
      const NameBinding* named = classes_.TypeName(*at.type, *at.scope);
      side.cls = ClassReached(*at.type, named);
      if (side.cls != nullptr) {
        side.end = at.type;
        return side;
      }
      const std::optional<TypeAt> kNext = NextInChain(side, at, named);
      if (!kNext) return std::nullopt;
      at = *kNext;
    }
    return std::nullopt;
  }

  const ClassDecl* ClassReached(const DataType& type,
                                const NameBinding* named) const {
    if (named != nullptr) return named->cls;
    return ClassOfDeclaredType(type, {}, ctx_.unit);
  }

  std::optional<TypeAt> NextInChain(ResolvedSide& side, const TypeAt& at,
                                    const NameBinding* named) const {
    if (named == nullptr) return Specialized(side, at);
    const DataType* type = TypedefTypeOf(named);
    if (type == nullptr) return std::nullopt;
    AddDims(side, &named->item->unpacked_dims, named->scope);
    return TypeAt{type, named->scope};
  }

  std::optional<TypeAt> Specialized(ResolvedSide& side,
                                    const TypeAt& at) const {
    const std::optional<SpecializedClassType> kSpecialized =
        SpecializeClassScopedType(*at.type, ctx_.unit, ctx_.parameters,
                                  ctx_.shapes.typedefs, ctx_.arena);
    if (!kSpecialized) return std::nullopt;
    AddDims(side, &kSpecialized->unpacked_dims, at.scope);
    const DataType* type = ctx_.arena.Create<DataType>(kSpecialized->type);
    if (type->kind != DataTypeKind::kNamed || kSpecialized->names_argument)
      return TypeAt{type, at.scope};
    const NameFrame* written = classes_.PrefixClassMembers(*at.type, *at.scope);
    if (written == nullptr) return std::nullopt;
    return TypeAt{type, written};
  }

  Verdict Judge(const ResolvedSide& actual, const ResolvedSide& formal) const {
    if (actual.cls != nullptr || formal.cls != nullptr)
      return ClassesFit(actual, formal);
    const bool kAggregate = !actual.dims.empty() || !formal.dims.empty() ||
                            IsUnpackedAggregate(actual.end) ||
                            IsUnpackedAggregate(formal.end);
    if (!kAggregate)
      return FitsWhen(
          ActualFitsFormal(*actual.end, *formal.end, ctx_.shapes.typedefs));
    const Verdict kAssigned = AssignmentRoute(actual, formal);
    return kAssigned == Verdict::kFails ? BitStreamRoute(actual, formal)
                                        : kAssigned;
  }

  Verdict ClassesFit(const ResolvedSide& actual,
                     const ResolvedSide& formal) const {
    if (formal.cls == nullptr) return HandlesAsBitStream(actual, formal);
    if (actual.cls == nullptr) return Verdict::kFails;
    if (actual.dims.empty() && formal.dims.empty())
      return FitsWhen(actual.cls == formal.cls ||
                      SideDerivesFrom(actual, formal) ||
                      SideDerivesFrom(formal, actual));
    if (actual.cls != formal.cls) return Verdict::kFails;
    return DimensionsAssign(actual, formal);
  }

  bool SideDerivesFrom(const ResolvedSide& side,
                       const ResolvedSide& base) const {
    return SpecializationDerivesFrom(side.cls, &side.end->type_params,
                                     base.cls->name,
                                     {ctx_.unit, &ctx_.shapes.typedefs});
  }

  Verdict HandlesAsBitStream(const ResolvedSide& actual,
                             const ResolvedSide& formal) const {
    const bool kAssociative =
        !formal.dims.empty() &&
        Shape(formal.dims.front()).kind == DimKind::kAssociative;
    if (kAssociative || !IsBitStreamType(*formal.end, ctx_.shapes.typedefs) ||
        DeclaresHiddenMember(actual.cls, ctx_.unit))
      return Verdict::kFails;
    return Verdict::kUnknown;
  }

  Verdict AssignmentRoute(const ResolvedSide& actual,
                          const ResolvedSide& formal) const {
    if (!TypesEquivalent(*actual.end, *formal.end)) return Verdict::kFails;
    return DimensionsAssign(actual, formal);
  }

  Verdict DimensionsAssign(const ResolvedSide& actual,
                           const ResolvedSide& formal) const {
    if (actual.dims.size() != formal.dims.size()) return Verdict::kFails;
    if (actual.dims.empty()) return Verdict::kFits;
    Verdict verdict = SlowestDimensionsAssign(Shape(actual.dims.front()),
                                              Shape(formal.dims.front()));
    for (size_t i = 1; i < actual.dims.size(); ++i)
      verdict = Both(verdict, FasterDimensionsMatch(Shape(actual.dims[i]),
                                                    Shape(formal.dims[i])));
    return verdict;
  }

  Verdict BitStreamRoute(const ResolvedSide& actual,
                         const ResolvedSide& formal) const {
    if (!formal.dims.empty() &&
        Shape(formal.dims.front()).kind == DimKind::kAssociative)
      return Verdict::kFails;
    const TypedefMap& typedefs = ctx_.shapes.typedefs;
    if (!IsBitStreamType(*actual.end, typedefs) ||
        !IsBitStreamType(*formal.end, typedefs))
      return Verdict::kFails;
    const std::optional<uint64_t> kActualBits = BitSize(actual);
    const std::optional<uint64_t> kFormalBits = BitSize(formal);
    if (!kActualBits || !kFormalBits) return Verdict::kUnknown;
    return FitsWhen(*kActualBits == *kFormalBits);
  }

  std::optional<uint64_t> BitSize(const ResolvedSide& side) const {
    if (side.end->kind == DataTypeKind::kString) return std::nullopt;
    const uint32_t kWidth = BitStreamTypeWidth(*side.end, ctx_.shapes.typedefs);
    if (kWidth == 0) return std::nullopt;
    uint64_t bits = kWidth;
    for (const SideDim& dim : side.dims) {
      const DimShape kShape = Shape(dim);
      if (kShape.kind != DimKind::kFixed || !kShape.count) return std::nullopt;
      bits *= *kShape.count;
    }
    return bits;
  }

  DimShape Shape(const SideDim& dim) const {
    if (dim.dim == nullptr || IsQueueDim(dim.dim))
      return {DimKind::kDynamic, std::nullopt};
    if (!IsFixedSizeUnpackedDim(dim.dim, ctx_.shapes))
      return {DimKind::kAssociative, std::nullopt};
    return {DimKind::kFixed, FoldedCount(dim)};
  }

  std::optional<uint32_t> FoldedCount(const SideDim& dim) const {
    bool folds = true;
    auto check = [&](const Expr* e) {
      if (e->kind != ExprKind::kIdentifier) return;
      const NameBinding* named =
          e->scope_prefix.empty() ? FindName(*dim.scope, e->text) : nullptr;
      if (named == nullptr || named->scope != &parameter_frame_) folds = false;
    };
    ForEachExprUnder(dim.dim, check);
    if (!folds) return std::nullopt;
    return FixedDimElementCount(dim.dim, ctx_.parameters);
  }

  const LetActualContext& ctx_;
  const PackageFrames& packages_;
  ClassFrames& classes_;
  const NameFrame& unit_;
  const NameFrame& parameter_frame_;
};

}  // namespace

void CheckLetActualsOfDesignElement(const ModuleDecl& decl,
                                    const std::vector<ModuleItem*>& unit_items,
                                    const LetActualContext& ctx) {
  const PackageFrames kPackages(ctx.unit);
  NameFrame unit(nullptr);
  DeclareUnitScope(unit, unit_items, *ctx.unit, kPackages);
  NameFrame element(&unit);
  DeclareHeader(element, decl);
  DeclareScope(element, decl.items, kPackages);
  ClassFrames classes(kPackages, unit);
  const LetActualWalk kWalk(ctx, kPackages, classes, unit, element);
  kWalk.DeclareImplicit(element, decl.items);
  kWalk.CheckItems(decl.items, element);
}

void CheckLetActualsOfUnitAndPackages(const LetActualContext& ctx) {
  const PackageFrames kPackages(ctx.unit);
  NameFrame unit(nullptr);
  DeclareUnitScope(unit, ctx.unit->cu_items, *ctx.unit, kPackages);
  ClassFrames classes(kPackages, unit);
  const LetActualWalk kUnitWalk(ctx, kPackages, classes, unit, unit);
  kUnitWalk.CheckItems(ctx.unit->cu_items, unit);
  const ScopeMap kNoParameters;
  const LetActualContext kPackageCtx{ctx.unit, ctx.shapes, kNoParameters,
                                     ctx.diag, ctx.arena,  false};
  for (const auto& [kPkg, kFrame] : kPackages.All()) {
    const LetActualWalk kWalk(kPackageCtx, kPackages, classes, unit, *kFrame);
    kWalk.CheckItems(kPkg->items, *kFrame);
  }
}

}  // namespace delta
