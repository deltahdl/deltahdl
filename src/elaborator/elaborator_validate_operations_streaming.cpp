#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/bit_stream_width.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/elaborator_validate_operations.h"
#include "elaborator/net_data_type.h"
#include "elaborator/scoped_array_shape.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "lexer/token.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

bool ElaboratorOperationRules::ConcatContainsStringElement(const Expr* expr) {
  if (!expr) return false;
  if (expr->kind == ExprKind::kIdentifier) {
    auto it = var_types_.find(expr->text);
    return it != var_types_.end() && it->second == DataTypeKind::kString;
  }
  if (expr->kind == ExprKind::kStringLiteral) return true;
  if (expr->kind == ExprKind::kConcatenation) {
    for (const auto* elem : expr->elements) {
      if (ConcatContainsStringElement(elem)) return true;
    }
  }
  return false;
}

void ElaboratorOperationRules::CheckStringConcatLvalue(const Expr* lhs) {
  if (lhs->kind != ExprKind::kConcatenation) return;
  if (ConcatContainsStringElement(lhs)) {
    diag_.Error(lhs->range.start,
                "string concatenation is not allowed on the left-hand side "
                "of an assignment",
                Subclause("11.4.12.2"));
  }
}

void ElaboratorOperationRules::WalkStmtsForStringConcatLvalue(const Stmt* s) {
  if (!s) return;
  if (s->kind == StmtKind::kBlockingAssign ||
      s->kind == StmtKind::kNonblockingAssign || s->kind == StmtKind::kAssign ||
      s->kind == StmtKind::kForce) {
    CheckStringConcatLvalue(s->lhs);
  }
  ForEachChildStmt(
      s, [&](Stmt* const& sub) { WalkStmtsForStringConcatLvalue(sub); });
}

void ElaboratorOperationRules::ValidateStringConcatLvalue(
    const ModuleDecl* decl) {
  for (const auto* item : decl->items) {
    bool is_proc = IsProceduralItemKind(item->kind);
    if (is_proc) {
      WalkStmtsForStringConcatLvalue(item->body);
    }
    if (item->kind == ModuleItemKind::kContAssign) {
      CheckStringConcatLvalue(item->assign_lhs);
    }
  }
}

static bool ClassHasHiddenMember(const ClassDecl* cls);

namespace {

void CheckStreamingConcatOperand(
    const Expr* elem, DiagEngine& diag,
    const std::unordered_map<std::string_view, std::string_view>&
        class_var_types,
    const std::unordered_map<std::string_view, DataTypeKind>& var_types,
    CompilationUnit* unit) {
  if (elem && elem->kind == ExprKind::kIdentifier && elem->text != "this") {
    auto it = class_var_types.find(elem->text);
    if (it != class_var_types.end() &&
        ClassHasHiddenMember(FindClassDecl(it->second, unit))) {
      diag.Error(elem->range.start,
                 std::format("class handle '{}' is illegal as a streaming "
                             "concatenation operand: its class has local "
                             "or protected members",
                             elem->text),
                 Subclause("11.4.14.1"));
    }
  }
  if (elem && elem->kind == ExprKind::kIdentifier) {
    auto vt = var_types.find(elem->text);
    if (vt != var_types.end()) {
      auto k = vt->second;
      if (IsRealType(k) || k == DataTypeKind::kEvent ||
          k == DataTypeKind::kChandle || k == DataTypeKind::kVirtualInterface) {
        diag.Error(elem->range.start,
                   std::format("'{}' is not a bit-stream type and cannot "
                               "be a streaming concatenation operand",
                               elem->text),
                   Subclause("11.4.14.1"));
      }
    }
  }
}

void CheckStreamingSliceSize(const Expr* slice, DiagEngine& diag,
                             const ScopeMap& param_scope) {
  if (!slice) return;
  std::optional<int64_t> value = ConstEvalInt(slice, param_scope);
  if (value && *value <= 0) {
    diag.Error(slice->range.start,
               "streaming slice_size shall be a positive constant",
               Subclause("11.4.14.2"));
  }
}

bool IsUnpackedTaggedUnion(const DataType* type, const TypedefMap& typedefs) {
  if (type->kind == DataTypeKind::kNamed) {
    auto it = typedefs.find(type->type_name);
    if (it == typedefs.end()) return false;
    type = &it->second;
  }
  return type->kind == DataTypeKind::kUnion && type->is_tagged &&
         !type->is_packed;
}

void CheckTaggedUnionStreamOperand(
    const Expr* elem,
    const std::unordered_map<std::string_view, const DataType*>& types,
    const TypedefMap& typedefs, DiagEngine& diag) {
  if (elem->kind != ExprKind::kIdentifier) return;
  auto it = types.find(elem->text);
  if (it == types.end() || !IsUnpackedTaggedUnion(it->second, typedefs)) return;
  diag.Error(elem->range.start,
             std::format("'{}' is not a bit-stream type and cannot be a "
                         "streaming concatenation operand",
                         elem->text),
             Subclause("11.4.14.1"));
}

void ReportStreamsNestedInTarget(const Expr* target, DiagEngine& diag) {
  if (target->kind != ExprKind::kStreamingConcat) return;
  for (const Expr* elem : target->elements) {
    if (elem->kind != ExprKind::kStreamingConcat) continue;
    diag.Error(elem->range.start,
               "a streaming concatenation written as a target holds no "
               "streaming concatenation among its stream expressions",
               Subclause("A.8.5"));
    ReportStreamsNestedInTarget(elem, diag);
  }
}

}  // namespace

void ElaboratorOperationRules::WalkExprForStreamingContext(
    const Expr* expr, bool is_valid_context) {
  if (!expr) return;
  if (expr->kind == ExprKind::kStreamingConcat) {
    if (!is_valid_context) {
      diag_.Error(expr->range.start,
                  "streaming concatenation shall not be used as an operand "
                  "of an expression other than an assignment or bit-stream "
                  "cast",
                  Subclause("11.4.14"));
    }

    for (auto* elem : expr->elements) {
      CheckStreamingConcatOperand(elem, diag_, class_var_types_, var_types_,
                                  unit_);
      CheckTaggedUnionStreamOperand(elem, stream_operand_types_, typedefs_,
                                    diag_);
      WalkExprForStreamingContext(elem, true);
    }

    CheckStreamingSliceSize(expr->lhs, diag_, streaming_slice_size_scope_);

    WalkExprForStreamingContext(expr->lhs, false);
    return;
  }
  if (expr->kind == ExprKind::kCast) {
    WalkExprForStreamingContext(expr->lhs, true);
    return;
  }
  if (expr->kind == ExprKind::kBinary && expr->op == TokenKind::kEq) {
    ReportStreamsNestedInTarget(expr->lhs, diag_);
    WalkExprForStreamingContext(expr->lhs, true);
    WalkExprForStreamingContext(expr->rhs, true);
    return;
  }

  WalkExprForStreamingContext(expr->lhs, false);
  WalkExprForStreamingContext(expr->rhs, false);
  WalkExprForStreamingContext(expr->condition, false);
  WalkExprForStreamingContext(expr->true_expr, false);
  WalkExprForStreamingContext(expr->false_expr, false);
  for (auto* elem : expr->elements) WalkExprForStreamingContext(elem, false);
  for (auto* arg : expr->args) WalkExprForStreamingContext(arg, false);
}

const DataType* ElaboratorOperationRules::StreamNameType(
    std::string_view name) const {
  for (auto it = stream_scope_names_.rbegin(); it != stream_scope_names_.rend();
       ++it) {
    if (it->name == name) return it->type;
  }
  auto found = stream_operand_types_.find(name);
  return found == stream_operand_types_.end() ? nullptr : found->second;
}

bool ElaboratorOperationRules::StreamNameIsAssoc(std::string_view name) const {
  for (auto it = stream_scope_names_.rbegin(); it != stream_scope_names_.rend();
       ++it) {
    if (it->name == name) return DeclaresAssocArray(*it->dims);
  }
  auto found = var_array_info_.find(name);
  return found != var_array_info_.end() && found->second.is_assoc;
}

void ElaboratorOperationRules::ReportAssocTakesStream(std::string_view name,
                                                      SourceLoc loc) {
  diag_.Error(
      loc,
      std::format("associative array '{}' cannot take the bits of a stream",
                  name),
      Subclause("6.24.3"));
}

void ElaboratorOperationRules::CheckStreamedAssocTarget(const Expr* target) {
  if (target->kind != ExprKind::kIdentifier) return;
  const DataType* element = StreamNameType(target->text);
  if (element != nullptr &&
      ResolvedTypeKind(*element, typedefs_) != DataTypeKind::kNamed &&
      StreamNameIsAssoc(target->text)) {
    ReportAssocTakesStream(target->text, target->range.start);
  }
}

bool ElaboratorOperationRules::IsNonBitStreamType(const DataType& type) const {
  const DataTypeKind kKind = ResolvedTypeKind(type, typedefs_);
  return IsRealType(kKind) || kKind == DataTypeKind::kEvent ||
         kKind == DataTypeKind::kChandle ||
         kKind == DataTypeKind::kVirtualInterface;
}

void ElaboratorOperationRules::ReportStreamIntoNonBitStream(
    const Expr* rhs, const DataType& target, SourceLoc loc) {
  if (rhs == nullptr || rhs->kind != ExprKind::kStreamingConcat ||
      !IsNonBitStreamType(target))
    return;
  diag_.Error(loc,
              "target of a streaming concatenation source assignment must "
              "be a bit-stream type",
              Subclause("11.4.14"));
}

void ElaboratorOperationRules::CheckStreamingSourceTargetType(const Expr* lhs,
                                                              const Expr* rhs) {
  if (lhs->kind != ExprKind::kIdentifier) return;
  const DataType* type = StreamNameType(lhs->text);
  if (type != nullptr)
    ReportStreamIntoNonBitStream(rhs, *type, lhs->range.start);
  if (rhs->kind == ExprKind::kStreamingConcat && StreamNameIsAssoc(lhs->text))
    ReportAssocTakesStream(lhs->text, lhs->range.start);
}

void ElaboratorOperationRules::CheckStreamInitializer(
    const StreamScopeName& declared, const Expr* init, SourceLoc loc) {
  ReportStreamIntoNonBitStream(init, *declared.type, loc);
  if (init != nullptr && init->kind == ExprKind::kStreamingConcat &&
      DeclaresAssocArray(*declared.dims)) {
    ReportAssocTakesStream(declared.name, loc);
  }
}

static bool IsNonBitStreamKind(DataTypeKind kind) {
  return kind == DataTypeKind::kEvent || kind == DataTypeKind::kChandle ||
         kind == DataTypeKind::kVirtualInterface;
}

static std::string_view NonBitStreamKindName(DataTypeKind kind) {
  switch (kind) {
    case DataTypeKind::kEvent:
      return "an event";
    case DataTypeKind::kChandle:
      return "a chandle";
    default:
      return "a virtual interface";
  }
}

static const DataType* MemberAggregateType(const StructMember& m,
                                           const TypedefMap& typedefs) {
  return m.nested_type != nullptr ? m.nested_type
                                  : MemberNamedType(m, typedefs);
}

static std::optional<DataTypeKind> MemberNonBitStreamKind(
    const StructMember& m, const TypedefMap& typedefs);

static std::optional<DataTypeKind> NonBitStreamKindIn(
    const DataType* type, const TypedefMap& typedefs) {
  if (type == nullptr) return std::nullopt;
  const DataType& resolved = LastTypeInChain(*type, typedefs);
  if (IsNonBitStreamKind(resolved.kind)) return resolved.kind;
  for (const StructMember& m : resolved.struct_members) {
    if (std::optional<DataTypeKind> kind = MemberNonBitStreamKind(m, typedefs))
      return kind;
  }
  return std::nullopt;
}

static std::optional<DataTypeKind> MemberNonBitStreamKind(
    const StructMember& m, const TypedefMap& typedefs) {
  if (IsNonBitStreamKind(m.type_kind)) return m.type_kind;
  return NonBitStreamKindIn(MemberAggregateType(m, typedefs), typedefs);
}

const DataType* ElaboratorOperationRules::TypeNamed(
    std::string_view name) const {
  if (const DataType* type = StreamNameType(name)) return type;
  auto it = typedefs_.find(name);
  return it == typedefs_.end() ? nullptr : &it->second;
}

const StructMember* ElaboratorOperationRules::SelectedMember(
    const Expr* access) const {
  const DataType* base = OperandType(access->lhs);
  if (base == nullptr) return nullptr;
  const std::vector<StructMember>& members =
      LastTypeInChain(*base, typedefs_).struct_members;
  auto it = std::ranges::find(members, access->rhs->text, &StructMember::name);
  return it == members.end() ? nullptr : &*it;
}

const DataType* ElaboratorOperationRules::SelectedMemberType(
    const Expr* access) const {
  const StructMember* m = SelectedMember(access);
  return m == nullptr ? nullptr : MemberAggregateType(*m, typedefs_);
}

const DataType* ElaboratorOperationRules::OperandType(const Expr* e) const {
  switch (e->kind) {
    case ExprKind::kSelect:
      return OperandType(e->base);
    case ExprKind::kMemberAccess:
      return SelectedMemberType(e);
    default:
      return e->kind == ExprKind::kIdentifier ? TypeNamed(e->text) : nullptr;
  }
}

std::optional<DataTypeKind> ElaboratorOperationRules::TypeRefNonBitStreamKind(
    const Expr& ref) const {
  if (ref.lhs != nullptr) return OperandNonBitStreamKind(ref.lhs);
  const DataType* named = StreamNameType(ref.type_value->type_name);
  return NonBitStreamKindIn(named != nullptr ? named : ref.type_value,
                            typedefs_);
}

std::optional<DataTypeKind>
ElaboratorOperationRules::MemberAccessNonBitStreamKind(
    const Expr* access) const {
  const StructMember* m = SelectedMember(access);
  if (m == nullptr) return std::nullopt;
  return MemberNonBitStreamKind(*m, typedefs_);
}

std::optional<DataTypeKind> ElaboratorOperationRules::OperandNonBitStreamKind(
    const Expr* operand) const {
  switch (operand->kind) {
    case ExprKind::kTypeRef:
      return TypeRefNonBitStreamKind(*operand);
    case ExprKind::kSelect:
      return OperandNonBitStreamKind(operand->base);
    case ExprKind::kMemberAccess:
      return MemberAccessNonBitStreamKind(operand);
    default:
      return NonBitStreamKindIn(OperandType(operand), typedefs_);
  }
}

void ElaboratorOperationRules::ReportBitsOfNonBitStream(const Expr* expr) {
  if (expr->kind != ExprKind::kSystemCall || expr->callee != "$bits") return;
  for (const Expr* operand : expr->args | std::views::filter(std::identity{})) {
    std::optional<DataTypeKind> kind = OperandNonBitStreamKind(operand);
    if (!kind) continue;
    diag_.Error(expr->range.start,
                std::format("'$bits' takes only an operand of a bit-stream "
                            "type, and this one is or holds {}",
                            NonBitStreamKindName(*kind)),
                Subclause("20.6.2"));
  }
}

void ElaboratorOperationRules::WalkBitsOperands(const Expr* expr) {
  if (expr == nullptr) return;
  ReportBitsOfNonBitStream(expr);
  ForEachExprChild(expr, [&](const Expr* child) {
    if (child != expr->with_expr) WalkBitsOperands(child);
  });
  if (expr->with_expr == nullptr) return;
  static const DataType kElement = {};
  static const std::vector<Expr*> kNoDims;
  stream_scope_names_.push_back({.name = NameGiven(*expr, 0, "item"),
                                 .type = &kElement,
                                 .dims = &kNoDims});
  WalkBitsOperands(expr->with_expr);
  stream_scope_names_.pop_back();
}

void ElaboratorOperationRules::CheckStreamingUnpackSourceType(const Expr* lhs,
                                                              const Expr* rhs) {
  if (lhs->kind != ExprKind::kStreamingConcat) return;
  for (const Expr* target : lhs->elements) CheckStreamedAssocTarget(target);
  if (rhs->kind != ExprKind::kIdentifier) return;
  const DataType* type = StreamNameType(rhs->text);
  if (type == nullptr || !IsNonBitStreamType(*type)) return;
  diag_.Error(rhs->range.start,
              "source of a streaming concatenation unpack must be a "
              "bit-stream type or another streaming concatenation",
              Subclause("11.4.14.3"));
}

void ElaboratorOperationRules::WalkStmtsForStreamingContext(const Stmt* s) {
  if (!s) return;
  bool is_assign = s->kind == StmtKind::kBlockingAssign ||
                   s->kind == StmtKind::kNonblockingAssign ||
                   s->kind == StmtKind::kAssign || s->kind == StmtKind::kForce;
  if (is_assign) {
    CheckStreamingSourceTargetType(s->lhs, s->rhs);
    CheckStreamingUnpackSourceType(s->lhs, s->rhs);
    ReportStreamsNestedInTarget(s->lhs, diag_);
  }
  ForEachChildExpr(s, [&](const Expr* e) {
    bool assigned = (is_assign && (e == s->lhs || e == s->rhs)) ||
                    (s->kind == StmtKind::kReturn && e == s->expr) ||
                    (s->kind == StmtKind::kVarDecl && e == s->var_init);
    WalkExprForStreamingContext(e, assigned);
    WalkBitsOperands(e);
  });
  const size_t kMark = stream_scope_names_.size();
  ForEachChildStmt(
      s, [&](Stmt* const& sub) { WalkStmtsForStreamingContext(sub); });
  stream_scope_names_.resize(kMark);
  if (s->kind == StmtKind::kVarDecl) {
    const StreamScopeName kDeclared{.name = s->var_name,
                                    .type = &s->var_decl_type,
                                    .dims = &s->var_unpacked_dims};
    CheckStreamInitializer(kDeclared, s->var_init, s->range.start);
    stream_scope_names_.push_back(kDeclared);
  }
}

void ElaboratorOperationRules::ValidateStreamingConcatContext(
    const ModuleDecl* decl) {
  stream_operand_types_.clear();
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kVarDecl)
      stream_operand_types_[item->name] = &item->data_type;
  }
  for (const auto* item : decl->items) ValidateStreamingItem(item);
}

void ElaboratorOperationRules::ValidateStreamingItem(const ModuleItem* item) {
  WalkBitsOperands(item->init_expr);
  if (IsProceduralItemKind(item->kind))
    WalkStmtsForStreamingContext(item->body);
  if (item->kind == ModuleItemKind::kVarDecl ||
      item->kind == ModuleItemKind::kNetDecl)
    WalkExprForStreamingContext(item->init_expr, true);
  if (item->kind == ModuleItemKind::kVarDecl) {
    CheckStreamInitializer({.name = item->name,
                            .type = &item->data_type,
                            .dims = &item->unpacked_dims},
                           item->init_expr, item->loc);
  }
  for (const FunctionArg& formal : item->func_args) {
    stream_scope_names_.push_back({.name = formal.name,
                                   .type = &formal.data_type,
                                   .dims = &formal.unpacked_dims});
  }
  for (const Stmt* s : item->func_body_stmts) WalkStmtsForStreamingContext(s);
  stream_scope_names_.clear();
  if (item->kind == ModuleItemKind::kContAssign) {
    WalkExprForStreamingContext(item->assign_lhs, true);
    WalkExprForStreamingContext(item->assign_rhs, true);
    WalkBitsOperands(item->assign_lhs);
    WalkBitsOperands(item->assign_rhs);
    CheckStreamingSourceTargetType(item->assign_lhs, item->assign_rhs);
    CheckStreamingUnpackSourceType(item->assign_lhs, item->assign_rhs);
    ReportStreamsNestedInTarget(item->assign_lhs, diag_);
  }
}

static bool ClassHasHiddenMember(const ClassDecl* cls) {
  if (!cls) return false;
  for (const auto* m : cls->members) {
    if (m->is_local || m->is_protected) return true;
  }
  return false;
}

static uint32_t CastTargetSimpleWidth(std::string_view t) {
  if (t == "byte") return 8;
  if (t == "shortint") return 16;
  if (t == "int" || t == "integer") return 32;
  if (t == "longint") return 64;
  if (t == "bit" || t == "logic" || t == "reg") return 1;
  return 0;
}

namespace {

struct BitStreamCast {
  const Expr* expr;
  std::string_view target;
  std::optional<uint64_t> array_width;
};

struct BitStreamCastCtx {
  DiagEngine& diag;
  const std::unordered_set<std::string_view>& class_names;
  const std::unordered_map<std::string_view, std::string_view>& class_var_types;
  const std::unordered_map<std::string_view, Elaborator::VarArrayInfo>&
      var_array_info;
  const TypedefMap& typedefs;
  const std::unordered_map<std::string_view, const DataType*>& var_decl_types;
  CompilationUnit* unit;
};

std::vector<Expr*> ArrayTypeDims(std::string_view name,
                                 const TypeShapeTables& tables) {
  DataType named;
  named.kind = DataTypeKind::kNamed;
  named.type_name = name;
  return WithTypedefDims(named, {}, tables).dims;
}

uint64_t BitStreamDestinationWidth(const BitStreamCast& cast,
                                   const BitStreamCastCtx& ctx) {
  if (cast.array_width) return *cast.array_width;
  if (uint32_t simple = CastTargetSimpleWidth(cast.target)) return simple;
  auto td = ctx.typedefs.find(cast.target);
  if (td == ctx.typedefs.end()) return 0;
  return BitStreamTypeWidth(td->second, ctx.typedefs);
}

uint64_t ElementCount(const Elaborator::VarArrayInfo& info) {
  uint64_t count = 1;
  for (const auto* shape :
       {&info.own_unpacked_shape, &info.elem_unpacked_shape}) {
    for (const std::optional<uint32_t>& size : *shape)
      count *= size.value_or(0);
  }
  return count;
}

uint64_t UnpackedOperandWidth(std::string_view name,
                              const BitStreamCastCtx& ctx) {
  auto var_it = ctx.var_array_info.find(name);
  if (var_it != ctx.var_array_info.end()) {
    const auto& info = var_it->second;
    if (info.is_dynamic || info.is_assoc || info.elements_are_queues) return 0;
    const uint32_t kElement =
        info.elem_is_unpacked_aggregate
            ? BitStreamTypeWidth(*info.elem_data_type, ctx.typedefs)
            : info.elem_width;
    return ElementCount(info) * kElement;
  }
  auto decl = ctx.var_decl_types.find(name);
  if (decl == ctx.var_decl_types.end()) return 0;
  const DataType* type = &LastTypeInChain(*decl->second, ctx.typedefs);
  if (type->kind != DataTypeKind::kStruct || type->is_packed) return 0;
  return BitStreamTypeWidth(*type, ctx.typedefs);
}

bool CheckBitStreamCastClassSource(const BitStreamCast& cast,
                                   const BitStreamCastCtx& ctx) {
  const Expr* expr = cast.expr;
  if (expr->lhs && expr->lhs->kind == ExprKind::kIdentifier &&
      expr->lhs->text != "this" && ctx.class_names.count(cast.target) == 0) {
    auto it = ctx.class_var_types.find(expr->lhs->text);
    if (it != ctx.class_var_types.end()) {
      const auto* cls = FindClassDecl(it->second, ctx.unit);
      if (ClassHasHiddenMember(cls)) {
        ctx.diag.Error(expr->range.start,
                       std::format("class handle '{}' is illegal as a "
                                   "bit-stream cast source: its class has "
                                   "local or protected members",
                                   expr->lhs->text),
                       Subclause("6.24.3"));
        return true;
      }
    }
  }
  return false;
}

bool CheckBitStreamCastArrayDestination(const BitStreamCast& cast,
                                        const BitStreamCastCtx& ctx) {
  const Expr* expr = cast.expr;
  const uint64_t kArrayWidth = cast.array_width.value_or(0);
  if (kArrayWidth == 0) return false;
  uint64_t src_width = expr->lhs->kind == ExprKind::kIdentifier
                           ? UnpackedOperandWidth(expr->lhs->text, ctx)
                           : 0;
  if (src_width == 0) src_width = InferExprWidth(expr->lhs, ctx.typedefs);
  if (src_width == 0 || src_width == kArrayWidth) return false;
  ctx.diag.Error(expr->range.start,
                 std::format("bit-stream cast between fixed-size types of "
                             "different sizes ({} bits to {} bits) with an "
                             "unpacked destination is illegal",
                             src_width, kArrayWidth),
                 Subclause("6.24.3"));
  return true;
}

void CheckBitStreamCastUnpackedOperand(const BitStreamCast& cast,
                                       const BitStreamCastCtx& ctx) {
  const Expr* expr = cast.expr;
  if (expr->lhs->kind != ExprKind::kIdentifier) return;
  uint64_t src_width = UnpackedOperandWidth(expr->lhs->text, ctx);
  if (src_width == 0) return;
  uint64_t dst_width = BitStreamDestinationWidth(cast, ctx);
  if (dst_width == 0) return;
  if (src_width == dst_width) return;
  ctx.diag.Error(expr->range.start,
                 std::format("bit-stream cast between fixed-size types of "
                             "different sizes ({} bits to {} bits) with an "
                             "unpacked operand is illegal",
                             src_width, dst_width),
                 Subclause("6.24.3"));
}

}  // namespace

void ElaboratorOperationRules::CheckBitStreamCastExpr(const Expr* expr) {
  if (expr->kind != ExprKind::kCast) return;
  auto target = expr->text;
  if (target.empty()) return;
  if (expr->lhs->kind == ExprKind::kAssignmentPattern) return;

  const std::vector<Expr*> kDims = ArrayTypeDims(target, ArrayTables());
  if (!kDims.empty() && assoc_typedef_dims_.contains(kDims.front())) {
    diag_.Error(expr->range.start,
                std::format("associative array type '{}' is illegal as a "
                            "bit-stream cast destination",
                            target),
                Subclause("6.24.3"));
    return;
  }

  BitStreamCast cast{expr, target, std::nullopt};
  if (!kDims.empty()) {
    auto fixed = fixed_typedef_dim_widths_.find(kDims.front());
    cast.array_width =
        fixed == fixed_typedef_dim_widths_.end() ? 0 : fixed->second;
  }
  BitStreamCastCtx ctx{.diag = diag_,
                       .class_names = class_names_,
                       .class_var_types = class_var_types_,
                       .var_array_info = var_array_info_,
                       .typedefs = typedefs_,
                       .var_decl_types = bit_stream_var_types_,
                       .unit = unit_};

  if (CheckBitStreamCastClassSource(cast, ctx) ||
      CheckBitStreamCastArrayDestination(cast, ctx)) {
    return;
  }
  CheckBitStreamCastUnpackedOperand(cast, ctx);
}

void ElaboratorOperationRules::WalkExprForBitStreamCast(const Expr* expr) {
  if (!expr) return;
  CheckBitStreamCastExpr(expr);
  WalkExprForBitStreamCast(expr->lhs);
  WalkExprForBitStreamCast(expr->rhs);
  WalkExprForBitStreamCast(expr->base);
  WalkExprForBitStreamCast(expr->index);
  WalkExprForBitStreamCast(expr->index_end);
  WalkExprForBitStreamCast(expr->condition);
  WalkExprForBitStreamCast(expr->true_expr);
  WalkExprForBitStreamCast(expr->false_expr);
  for (const auto* elem : expr->elements) WalkExprForBitStreamCast(elem);
  for (const auto* arg : expr->args) WalkExprForBitStreamCast(arg);
}

void ElaboratorOperationRules::WalkStmtsForBitStreamCast(const Stmt* s) {
  if (!s) return;
  WalkExprForBitStreamCast(s->lhs);
  WalkExprForBitStreamCast(s->rhs);
  WalkExprForBitStreamCast(s->expr);
  WalkExprForBitStreamCast(s->condition);
  ForEachChildStmt(s,
                   [&](Stmt* const& sub) { WalkStmtsForBitStreamCast(sub); });
}

void ElaboratorOperationRules::ValidateBitStreamCast(const ModuleDecl* decl) {
  bit_stream_var_types_.clear();
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kVarDecl && item->unpacked_dims.empty())
      bit_stream_var_types_[item->name] = &item->data_type;
  }
  for (const auto* item : decl->items) {
    bool is_proc = IsProceduralItemKind(item->kind);
    if (is_proc) {
      WalkStmtsForBitStreamCast(item->body);
    }
    if (item->kind == ModuleItemKind::kContAssign) {
      WalkExprForBitStreamCast(item->assign_lhs);
      WalkExprForBitStreamCast(item->assign_rhs);
    }
    if (item->kind == ModuleItemKind::kVarDecl) {
      WalkExprForBitStreamCast(item->init_expr);
    }
  }
}

}  // namespace delta
