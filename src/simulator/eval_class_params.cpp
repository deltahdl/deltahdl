#include "simulator/eval_class_params.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/assertion_walk.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_items_params.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/class_typedef_layout.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_function_args_internal.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_package_param.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"
#include "simulator/variable.h"

namespace delta {

uint32_t SimParamTypeWidth(const DataType& type, const ScopeMap& scope,
                           const SimContext& ctx) {
  uint32_t width = DeclaredParamTypeWidth(type, scope);
  if (width != 0 || type.kind != DataTypeKind::kNamed) return width;
  std::string key = TypeChainKey(type);
  const StructTypeInfo* aggregate = ctx.FindStructType(key);
  bool packed_aggregate = aggregate != nullptr && aggregate->is_packed;
  if (!packed_aggregate && !IsIntegralType(ctx.FindTypeKind(key))) return 0;
  uint32_t base = ctx.FindTypeWidth(key);
  uint32_t outer = PackedDimProduct(type, scope);
  return outer > 0 ? base * outer : base;
}

bool SimParamTypeIsSigned(const DataType& type, const SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed || type.packed_dim_left != nullptr)
    return type.is_signed;
  return ctx.FindTypeSigned(TypeChainKey(type));
}

static const DataType* ParamType(const ClassDecl& decl, size_t i) {
  if (i >= decl.param_types.size() ||
      decl.type_param_names.contains(decl.params[i].first))
    return nullptr;
  return &decl.param_types[i];
}

static void ShapeParamLocal(const DataType* type, Variable* local,
                            SimContext& ctx, Arena& arena) {
  RecordPackedRange(type, local, ctx, arena);
  if (type == nullptr) return;
  local->local_layout = DeclaredTypeLayout(*type, ctx);
  local->is_string |= DeclaredTypeIsString(*type, ctx);
}

static void CreateParamLocal(std::string_view name, const DataType* type,
                             const Logic4Vec& value, SimContext& ctx,
                             Arena& arena) {
  Variable* local = ctx.CreateLocalVariable(name, value.width, value.is_signed);
  local->is_real = value.is_real;
  local->is_string = value.is_string;
  local->value = value;
  ShapeParamLocal(type, local, ctx, arena);
}

void CreateClassParamLocal(const ClassDecl& decl, size_t i,
                           const Logic4Vec& value, SimContext& ctx) {
  CreateParamLocal(decl.params[i].first, ParamType(decl, i), value, ctx,
                   ctx.GetArena());
}

static void BindTypeParam(const ClassTypeInfo& cls, size_t i, SimContext& ctx) {
  const std::string_view kName = cls.decl->params[i].first;
  const DataType* actual = cls.param_actuals != nullptr
                               ? ActualForParam(*cls.param_actuals, i, kName)
                               : nullptr;
  if (actual == nullptr || actual->kind == DataTypeKind::kImplicit)
    actual = TypeParamActual(nullptr, cls.decl, kName);
  ctx.BindScopeTypeActual(kName, actual);
}

static std::vector<size_t> ParamsWithAValue(const ClassTypeInfo& cls) {
  std::vector<size_t> held;
  held.reserve(cls.decl->params.size());
  for (size_t i = 0; i < cls.decl->params.size(); ++i) held.push_back(i);
  std::erase_if(held, [&cls](size_t i) {
    return !cls.static_properties.contains(
        std::string(cls.decl->params[i].first));
  });
  return held;
}

void BindClassParams(const ClassTypeInfo& cls, SimContext& ctx) {
  const ClassDecl& decl = *cls.decl;
  for (size_t i : ParamsWithAValue(cls)) {
    const std::string_view kName = decl.params[i].first;
    if (decl.type_param_names.contains(kName)) {
      BindTypeParam(cls, i, ctx);
      continue;
    }
    if (decl.param_port_unpacked_dims.contains(kName)) continue;
    CreateClassParamLocal(decl, i, cls.static_properties.at(std::string(kName)),
                          ctx);
  }
}

Logic4Vec ClassParamSizer::Value(size_t i, const Expr* expr, SimContext& ctx,
                                 Arena& arena) {
  return Value(decl_->params[i].first, ParamType(*decl_, i), expr, ctx, arena);
}

static bool TryEnumLiteralDefault(const Expr* expr, SimContext& ctx,
                                  uint64_t& value) {
  if (expr->kind != ExprKind::kIdentifier || !expr->scope_prefix.empty() ||
      ctx.FindVariable(expr->text) != nullptr) {
    return false;
  }
  const EnumTypeInfo* info = ctx.FindEnumTypeDeclaringMember(expr->text, {});
  if (info == nullptr) return false;
  value = std::ranges::find(info->members, expr->text, &EnumMemberInfo::name)
              ->value;
  return true;
}

static Logic4Vec ParamDefaultValue(const Expr* expr, uint32_t width,
                                   SimContext& ctx, Arena& arena) {
  uint64_t literal = 0;
  if (TryEnumLiteralDefault(expr, ctx, literal))
    return MakeLogic4VecVal(arena, width == 0 ? 32 : width, literal);
  if (width == 0) return EvalExpr(expr, ctx, arena);
  Logic4Vec val = ConvertRealForKnownLhs(EvalExpr(expr, ctx, arena, width),
                                         false, width, arena);
  return ResizeToWidth(val, width, arena);
}

static Logic4Vec ParamValueOfType(const DataType& type, const Expr* expr,
                                  uint32_t width, SimContext& ctx,
                                  Arena& arena) {
  const Expr* pattern = UnwrapTypedPattern(expr);
  const StructTypeInfo* layout = pattern->kind == ExprKind::kAssignmentPattern
                                     ? NamedLayout(type, ctx)
                                     : nullptr;
  if (layout != nullptr)
    return EvalStructPatternValue(pattern, layout, ctx, arena);
  return ParamDefaultValue(expr, width, ctx, arena);
}

static DataType SizedParamType(std::string_view name, const DataType& type,
                               const ClassDecl& decl, std::string_view scope,
                               SimContext& ctx) {
  std::string_view in_place =
      InPlaceAggregateLayoutKey(decl.name, name, type, ctx);
  if (in_place.empty()) return InClassScope(type, decl, scope);
  DataType named;
  named.kind = DataTypeKind::kNamed;
  named.type_name = in_place;
  return named;
}

static uint32_t SizedParamWidth(const DataType& type, const ClassDecl& decl,
                                const ScopeMap& scope, SimContext& ctx) {
  uint32_t width = OuterParamPartsWidth(type, decl, ctx);
  return width != 0 ? width : SimParamTypeWidth(type, scope, ctx);
}

static bool DeclaredSigning(const DataType& written, const DataType& scoped,
                            const Logic4Vec& value, const SimContext& ctx) {
  if (TakesItsRangeFromItsValue(written))
    return written.is_signed || value.is_signed;
  return DeclaredTypeIsSigned(scoped, ctx);
}

static DataType UnderEnclosingTypes(const DataType& type,
                                    const SimContext& ctx) {
  const ClassTypeInfo* cls = ctx.CurrentMethodClass();
  if (cls == nullptr || cls->enclosing == nullptr ||
      type.kind != DataTypeKind::kNamed || !type.scope_name.empty())
    return type;
  const TypedefMap kOuter = EnclosingClassTypes(cls, ctx);
  auto found = kOuter.find(type.type_name);
  return found == kOuter.end() ? type : WithElementType(type, found->second);
}

Logic4Vec ClassParamSizer::Value(std::string_view name, const DataType* type,
                                 const Expr* expr, SimContext& ctx,
                                 Arena& arena) {
  const ConstantEvaluation kConstant(ctx, true);
  Logic4Vec val =
      type == nullptr
          ? ParamValueOfType(DataType(), expr, 0, ctx, arena)
          : TypedValue(name, UnderEnclosingTypes(BoundType(*type, name), ctx),
                       expr, ctx, arena);
  if (!val.is_real) scope_[name] = static_cast<int64_t>(val.ToUint64());
  return val;
}

DataType ClassParamSizer::BoundType(const DataType& type,
                                    std::string_view name) const {
  const auto& params = decl_->params;
  const auto& members = decl_->members;
  const auto kParam = std::ranges::find_if(
      params, [name](const auto& param) { return param.first == name; });
  const auto kMember = std::ranges::find_if(
      members, [name](const ClassMember* m) { return m->name == name; });
  const bool kInHeader = kParam != params.end();
  const auto kParamLimit =
      static_cast<size_t>(kInHeader ? kParam - params.begin() : params.size());
  const auto kMemberLimit =
      static_cast<size_t>(kInHeader ? 0 : kMember - members.begin());
  return Bound(type, kParamLimit, kMemberLimit).value_or(type);
}

std::optional<DataType> ClassParamSizer::Bound(const DataType& type,
                                               size_t param_limit,
                                               size_t member_limit) const {
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty())
    return std::nullopt;
  std::optional<DataType> element =
      ElementBound(type.type_name, param_limit, member_limit);
  if (!element) return std::nullopt;
  return WithElementType(type, *element);
}

std::optional<DataType> ClassParamSizer::TypeParamBound(size_t i) const {
  std::string_view name = decl_->params[i].first;
  const DataType* written = type_actuals_ == nullptr
                                ? nullptr
                                : ActualForParam(*type_actuals_, i, name);
  if (written != nullptr) {
    if (written->kind == DataTypeKind::kImplicit) return std::nullopt;
    return *written;
  }
  const DataType& fallback = decl_->param_types[i];
  if (fallback.kind == DataTypeKind::kImplicit &&
      fallback.type_ref_expr == nullptr)
    return std::nullopt;
  return Bound(fallback, i, 0).value_or(fallback);
}

std::optional<DataType> ClassParamSizer::ElementBound(
    std::string_view name, size_t param_limit, size_t member_limit) const {
  for (size_t i = 0; i < param_limit; ++i) {
    if (decl_->params[i].first == name) return TypeParamBound(i);
  }
  for (size_t k = 0; k < member_limit; ++k) {
    const ClassMember* m = decl_->members[k];
    if (m->kind == ClassMemberKind::kTypedef && m->name == name)
      return Bound(m->typedef_item->typedef_type, decl_->params.size(), k);
  }
  return std::nullopt;
}

Logic4Vec ClassParamSizer::TypedValue(std::string_view name,
                                      const DataType& type, const Expr* expr,
                                      SimContext& ctx, Arena& arena) {
  const DataType kScoped = SizedParamType(
      name, type, *decl_, type_scope_.empty() ? decl_->name : type_scope_, ctx);
  const bool kIsReal = DeclaredTypeIsReal(kScoped, ctx);
  const uint32_t kWidth =
      kIsReal ? 0 : SizedParamWidth(kScoped, *decl_, scope_, ctx);
  Logic4Vec val = ParamValueOfType(kScoped, expr, kWidth, ctx, arena);
  if (kWidth != 0 && !DeclaredTypeIs4State(kScoped, ctx)) {
    val = OwnRhsWords(val, arena);
    CoerceTo2State(val);
  }
  if (kIsReal) val = ToDeclaredReal(val, &kScoped, ctx, arena);
  val = RoundedUnderASignAlone(val, type, arena);
  if (!val.is_real) val.is_signed = DeclaredSigning(type, kScoped, val, ctx);
  return val;
}

const DataType* ClassParamSizer::TypeParamType(size_t i) const {
  const DataType* actual =
      type_actuals_ == nullptr
          ? nullptr
          : ActualForParam(*type_actuals_, i, decl_->params[i].first);
  if (actual == nullptr) actual = &decl_->param_types[i];
  return actual->kind == DataTypeKind::kImplicit ? nullptr : actual;
}

void ClassParamSizer::BindTypeParam(size_t i, SimContext& ctx) const {
  if (const DataType* type = TypeParamType(i))
    ctx.BindScopeTypeActual(decl_->params[i].first, type);
}

void ClassParamSizer::BindLabels(const DataType& enumeration, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  const uint32_t kWidth =
      EvalTypeWidth(EnumArrayElement(enumeration), TypedefMap{}, scope_);
  for (const RtlirEnumMember& label :
       FoldEnumMembers(enumeration.enum_members, scope_, arena)) {
    BindDeclaredConstant(scope_, label.name, label.value);
    const EnumMemberInfo kHeld = EnumMemberInfoOf(label, kWidth, ctx, arena);
    Logic4Vec value = MakeLogic4VecVal(arena, kWidth, kHeld.value);
    value.words[0].bval = kHeld.xz;
    value.is_signed = IsSignedType(enumeration, TypedefMap{});
    CreateParamLocal(label.name, nullptr, value, ctx, arena);
  }
}

EnumTypeVisitor ClassParamSizer::BindingLabels(SimContext& ctx) {
  return [this, &ctx](std::string_view, const DataType& enumeration) {
    BindLabels(enumeration, ctx);
  };
}

void ClassParamSizer::Record(size_t i, const Logic4Vec& val) {
  if (val.is_real) return;
  scope_[decl_->params[i].first] = static_cast<int64_t>(val.ToUint64());
}

const DataType* ActualForParam(const std::vector<DataType>& actuals, size_t i,
                               std::string_view pname) {
  for (const auto& actual : actuals) {
    if (actual.param_arg_name != pname) continue;
    const bool kLeftEmpty = actual.kind == DataTypeKind::kImplicit &&
                            actual.type_ref_expr == nullptr;
    return kLeftEmpty ? nullptr : &actual;
  }
  if (i < actuals.size() && actuals[i].param_arg_name.empty())
    return &actuals[i];
  return nullptr;
}

static void BindTypeParamActuals(ClassObject* obj,
                                 const std::vector<DataType>* actuals) {
  if (actuals == nullptr) return;
  const ClassDecl& decl = *obj->type->decl;
  for (size_t i = 0; i < decl.params.size(); ++i) {
    std::string_view pname = decl.params[i].first;
    if (decl.type_param_names.count(pname) == 0) continue;
    if (const DataType* actual = ActualForParam(*actuals, i, pname))
      obj->type_param_actuals[std::string(pname)] = actual;
  }
}

void BindSpecializationTypeParams(ClassObject* obj) {
  BindTypeParamActuals(obj, obj->type->param_actuals);
}

static bool IsDollarValue(const Expr* e) {
  return e != nullptr && e->kind == ExprKind::kIdentifier && e->text == "$";
}

static void MarkIfUnbounded(ClassObject* obj, std::string_view pname,
                            const Expr* value, bool names_unbounded) {
  bool unbounded = IsDollarValue(value) ||
                   (value != nullptr && value->kind == ExprKind::kIdentifier &&
                    names_unbounded);
  if (unbounded) {
    obj->unbounded_params.insert(std::string(pname));
  } else {
    obj->unbounded_params.erase(std::string(pname));
  }
}

static bool NamesMarkedParam(const ClassObject* obj, const Expr* value) {
  return value != nullptr &&
         obj->unbounded_params.count(std::string(value->text)) != 0;
}

static void MarkUnboundedBodyParams(ClassObject* obj, const ClassDecl* decl) {
  for (const auto* m : decl->members) {
    if (m->kind != ClassMemberKind::kProperty || !m->is_param) continue;
    MarkIfUnbounded(obj, m->name, m->init_expr,
                    NamesMarkedParam(obj, m->init_expr));
  }
}

void MarkUnboundedClassParams(ClassObject* obj, const ClassDecl* decl) {
  for (const auto& [kPname, kPexpr] : decl->params) {
    MarkIfUnbounded(obj, kPname, kPexpr, NamesMarkedParam(obj, kPexpr));
  }
  MarkUnboundedBodyParams(obj, decl);
}

void EnterClassDeclaration(const ClassTypeInfo& cls, SimContext& ctx) {
  const ClassTypeInfo* outermost = &cls;
  while (outermost->enclosing != nullptr) outermost = outermost->enclosing;
  if (!outermost->in_generate_block) ctx.EnterDeclarationScope(cls.package);
}

static bool NamesATypeOfItsUnit(std::string_view name, const std::string& unit,
                                const SimContext& ctx) {
  return !unit.empty() && ctx.FindTypeParamActual(name) == nullptr &&
         ctx.FindTypedefItem(unit + "::" + std::string(name)) != nullptr;
}

std::vector<DataType> TypesOfTheReader(const std::vector<DataType>& written,
                                       SimContext& ctx) {
  const std::string kUnit = ctx.ActiveUnitScope();
  std::vector<DataType> types = written;
  for (DataType& type : types) {
    if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty()) continue;
    const std::string_view kParam = type.param_arg_name;
    if (const DataType* bound = RunningTypeActual(type.type_name, ctx))
      type = WithElementType(type, *bound);
    else if (NamesATypeOfItsUnit(type.type_name, kUnit, ctx))
      type.scope_name = *ctx.GetArena().Create<std::string>(kUnit);
    type.param_arg_name = kParam;
  }
  return types;
}

void ApplyClassParamOverrides(std::string_view var_name, uint64_t handle,
                              SimContext& ctx, Arena& arena) {
  auto* obj = ctx.GetClassObject(handle);
  if (obj == nullptr) return;
  const std::vector<DataType>* actuals = ctx.VariableClassActuals(var_name);
  if (actuals == nullptr) actuals = obj->type->param_actuals;
  BindTypeParamActuals(obj, actuals);
  if (actuals == nullptr) return;
  const auto& params = obj->type->decl->params;
  ClassParamSizer sizer(obj->type->decl);
  sizer.UseTypeActuals(actuals);
  for (size_t i = 0; i < params.size(); ++i) {
    const DataType* actual = ActualForParam(*actuals, i, params[i].first);
    if (actual == nullptr || actual->type_ref_expr == nullptr) {
      sizer.Record(i, obj->properties.at(std::string(params[i].first)));
      MarkIfUnbounded(obj, params[i].first, params[i].second,
                      NamesMarkedParam(obj, params[i].second));
      continue;
    }
    const Expr* written = actual->type_ref_expr;
    MarkIfUnbounded(obj, params[i].first, written,
                    ctx.IsUnboundedParam(written->text));
    auto val = OwnRhsWords(sizer.Value(i, written, ctx, arena), arena);
    obj->properties[std::string(params[i].first)] = val;
    std::string scoped =
        std::string(obj->type->name) + "::" + std::string(params[i].first);
    obj->properties[scoped] = val;
  }
  MarkUnboundedBodyParams(obj, obj->type->decl);
  std::string_view cls = obj->type->name;
  const std::vector<DataType> kTypes =
      WithWrittenBoundsFolded(TypesOfTheReader(*actuals, ctx), ctx, arena);
  ClassParamSizer body_sizer(obj->type->decl);
  body_sizer.UseTypeActuals(&kTypes);
  ClassParamStorage storage{
      [obj](std::string_view name) -> const Logic4Vec& {
        return obj->properties.at(std::string(name));
      },
      [obj, cls](std::string_view name, const Logic4Vec& value) {
        obj->properties[std::string(name)] = value;
        obj->properties[std::string(cls) + "::" + std::string(name)] = value;
      },
      nullptr, obj->type};
  ctx.PushMethodClass(obj->type);
  FoldClassBodyParams(body_sizer, storage, ctx, arena);
  ctx.PopMethodClass();
}

ClassParamStorage ClassStaticStorage(ClassTypeInfo* info) {
  return {[info](std::string_view name) -> const Logic4Vec& {
            return info->static_properties.at(std::string(name));
          },
          [info](std::string_view name, const Logic4Vec& value) {
            info->static_properties[std::string(name)] = value;
          },
          info};
}

static bool IsPartRead(const Expr* e) {
  return e->kind == ExprKind::kSelect ||
         (e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution);
}

static const Expr* PartReadRoot(const Expr* e) {
  while (IsPartRead(e)) e = e->kind == ExprKind::kSelect ? e->base : e->lhs;
  return e;
}

static bool IsOwnParam(const ClassDecl& decl, std::string_view name) {
  return std::ranges::any_of(
             decl.params, [name](const auto& p) { return p.first == name; }) ||
         std::ranges::any_of(decl.members, [name](const ClassMember* m) {
           return m->is_param && m->name == name;
         });
}

static bool ReadsParamPart(const Expr* e, const ClassDecl& decl, bool own) {
  if (e == nullptr) return false;
  if (IsPartRead(e)) {
    const Expr* root = PartReadRoot(e);
    bool is_own = root->kind == ExprKind::kIdentifier &&
                  root->scope_prefix.empty() && IsOwnParam(decl, root->text);
    return is_own == own;
  }
  return ReadsParamPart(e->lhs, decl, own) || ReadsParamPart(e->rhs, decl, own);
}

static bool PackedDimsReadParamParts(const DataType& type,
                                     const ClassDecl& decl, bool own) {
  std::vector<const Expr*> bounds{type.packed_dim_left, type.packed_dim_right};
  for (const auto& [kLeft, kRight] : type.extra_packed_dims) {
    bounds.push_back(kLeft);
    bounds.push_back(kRight);
  }
  return std::ranges::any_of(bounds, [&decl, own](const Expr* bound) {
    return ReadsParamPart(bound, decl, own);
  });
}

uint32_t OuterParamPartsWidth(const DataType& type, const ClassDecl& decl,
                              SimContext& ctx) {
  return PackedDimsReadParamParts(type, decl, false)
             ? RunningDimsWidth(type, ctx)
             : 0;
}

static uint32_t WidthReadingParamParts(const ClassMember& m,
                                       const ClassDecl& decl, SimContext& ctx) {
  if (m.kind != ClassMemberKind::kProperty || m.is_param ||
      !m.unpacked_dims.empty() ||
      !PackedDimsReadParamParts(m.data_type, decl, true))
    return 0;
  return DeclaredTypeWidth(m.data_type, ctx);
}

static void ResizeProperty(ClassTypeInfo& info, std::string_view name,
                           uint32_t width, Arena& arena) {
  for (auto& prop : info.properties) {
    if (prop.name != name) continue;
    prop.width = width;
    if (prop.is_static)
      info.static_properties[std::string(prop.name)] =
          prop.is_4state ? MakeAllX(arena, width)
                         : MakeLogic4VecVal(arena, width, 0);
  }
}

static void SizePropertiesReadingParamParts(ClassTypeInfo* info,
                                            SimContext& ctx, Arena& arena) {
  for (const auto* m : info->decl->members) {
    uint32_t width = WidthReadingParamParts(*m, *info->decl, ctx);
    if (width != 0) ResizeProperty(*info, m->name, width, arena);
  }
}

static ArrayInfo ParamArrayShape(const ClassTypeInfo::PropertyInfo& prop) {
  ArrayInfo shape;
  shape.lo = static_cast<uint32_t>(prop.array_lo);
  shape.size = prop.array_size;
  shape.is_descending = prop.array_descending;
  shape.elem_width = prop.width;
  shape.is_4state = prop.is_4state;
  shape.elem_is_signed = prop.is_signed;
  shape.dim_los = prop.dim_los;
  shape.dim_sizes = prop.dim_sizes;
  shape.dim_descending = prop.dim_descending;
  return shape;
}

static bool HasNoSize(const ArrayInfo& shape) {
  return shape.size == 0 && shape.dim_sizes.empty();
}

static ArrayInfo FoldedParamShape(const ClassTypeInfo::PropertyInfo& prop,
                                  SimContext& ctx, Arena& arena) {
  ArrayInfo shape = ParamArrayShape(prop);
  if (HasNoSize(shape)) {
    const Expr* pattern = UnwrapTypedPattern(prop.init_expr);
    shape.lo = 0;
    shape.size =
        static_cast<uint32_t>(SpreadPatternItems(pattern, ctx, arena).size());
    shape.is_descending = false;
  }
  return shape;
}

static void FillParamArrayLocal(std::string_view name, const ArrayInfo& shape,
                                const Expr* init, SimContext& ctx,
                                Arena& arena) {
  const ArrayInfo* source = init->kind == ExprKind::kIdentifier
                                ? ctx.FindArrayInfo(init->text)
                                : nullptr;
  if (source != nullptr) {
    CopyArrayElements(name, shape, init->text, *source, ctx);
    return;
  }
  DistributePatternToArray(name, shape, UnwrapTypedPattern(init), ctx, arena);
}

static bool SetByAnActual(const ClassTypeInfo& cls, const Expr* value) {
  return value != nullptr && cls.param_actuals != nullptr &&
         std::ranges::any_of(*cls.param_actuals,
                             [value](const DataType& actual) {
                               return actual.type_ref_expr == value;
                             });
}

ActualReaderScope::ActualReaderScope(const ClassTypeInfo& cls,
                                     std::string_view property, SimContext& ctx)
    : left_(SetByAnActual(cls, cls.FindProperty(property)->init_expr)
                ? &cls
                : nullptr),
      ctx_(ctx) {
  if (left_ != nullptr) ctx_.PopMethodClass();
}

ActualReaderScope::~ActualReaderScope() {
  if (left_ != nullptr) ctx_.PushMethodClass(left_);
}

namespace {

struct BoundParam {
  std::string_view name;
  const DataType* type = nullptr;
  const std::vector<Expr*>* dims = nullptr;
};

struct ParamArrayValue {
  ArrayInfo shape;
  std::vector<Logic4Vec> elements;
  bool takes_array = false;
};

}  // namespace

static ParamArrayValue ValueOfParamArray(
    const ClassTypeInfo& cls, const ClassTypeInfo::PropertyInfo& prop,
    SimContext& ctx, Arena& arena) {
  const ActualReaderScope kReader(cls, prop.name, ctx);
  ParamArrayValue value;
  value.shape = FoldedParamShape(prop, ctx, arena);
  value.takes_array = HasNoSize(value.shape);
  if (value.takes_array) {
    value.elements = ElementsForUnsized(prop, prop.init_expr, ctx, arena);
    value.shape.size = static_cast<uint32_t>(value.elements.size());
  }
  return value;
}

static HeldParamArray BindParamArrayLocal(
    const BoundParam& param, const ClassTypeInfo& cls,
    const ClassTypeInfo::PropertyInfo& prop, SimContext& ctx, Arena& arena) {
  const ParamArrayValue kValue = ValueOfParamArray(cls, prop, ctx, arena);
  const ArrayInfo& shape = kValue.shape;
  HeldParamArray held{
      .name = param.name, .shape = shape, .elements = {}, .entries = nullptr};
  held.elements.reserve(ArrayElementCount(shape));
  ctx.RegisterLocalArray(param.name, shape);
  for (uint32_t k = 0; k < ArrayElementCount(shape); ++k) {
    auto* key = arena.Create<std::string>(std::string(param.name) +
                                          ArrayElementSuffixAt(shape, k));
    Variable* leaf =
        ctx.CreateLocalVariable(*key, shape.elem_width, prop.is_signed);
    leaf->is_real = DeclaredTypeIsReal(*param.type, ctx);
    ShapeParamLocal(param.type, leaf, ctx, arena);
    if (k < kValue.elements.size())
      StoreArrayElement(leaf, kValue.elements[k], arena);
    held.elements.push_back(leaf);
  }
  if (kValue.takes_array) return held;
  const ActualReaderScope kReader(cls, prop.name, ctx);
  FillParamArrayLocal(param.name, shape, prop.init_expr, ctx, arena);
  return held;
}

static HeldParamArray BindParamAssocLocal(
    const BoundParam& param, const ClassTypeInfo::PropertyInfo& prop,
    const ClassTypeInfo* sized, SimContext& ctx, Arena& arena) {
  const Expr* dim = param.dims->front();
  AssocArrayObject* aa =
      ctx.CreateAssocArray(param.name, prop.width, IsStringIndexDim(dim, ctx),
                           AssocIndexSpec(dim, prop.is_4state, ctx));
  aa->is_signed = prop.is_signed;
  const DataType& type = ClassDeclaredType(*param.type, sized, ctx);
  RecordAssocElementType(aa, AssocConstantKindOf(type, ctx),
                         ctx.FindStructType(prop.type_name));
  ShapePackedElements(&type, aa, ctx, arena);
  InitAssocFromDeclInit(prop.init_expr, aa, ctx, arena);
  return {.name = param.name, .shape = {}, .elements = {}, .entries = aa};
}

static HeldParamArray BindUnpackedParamLocal(
    const BoundParam& param, const ClassTypeInfo& cls,
    const ClassTypeInfo::PropertyInfo& prop, SimContext& ctx, Arena& arena) {
  return param.dims->size() == 1 && IsAssocIndexDim(param.dims->front(), ctx)
             ? BindParamAssocLocal(param, prop, &cls, ctx, arena)
             : BindParamArrayLocal(param, cls, prop, ctx, arena);
}

static void BindParamLocal(const BoundParam& param, const Logic4Vec& value,
                           const ClassTypeInfo* sized, SimContext& ctx,
                           Arena& arena) {
  const bool kUnpacked = param.dims != nullptr && !param.dims->empty();
  const ClassTypeInfo::PropertyInfo* prop =
      kUnpacked && sized != nullptr ? sized->FindProperty(param.name) : nullptr;
  if (prop != nullptr) {
    BindUnpackedParamLocal(param, *sized, *prop, ctx, arena);
    return;
  }
  CreateParamLocal(param.name, param.type, value, ctx, arena);
}

static const std::vector<Expr*>* PortParamDims(const ClassDecl& decl,
                                               std::string_view name) {
  auto dims = decl.param_port_unpacked_dims.find(name);
  return dims != decl.param_port_unpacked_dims.end() ? &dims->second : nullptr;
}

static BoundParam HeaderArrayParam(const ClassDecl& decl, size_t i,
                                   std::string_view bound_as) {
  return {bound_as, ParamType(decl, i),
          PortParamDims(decl, decl.params[i].first)};
}

static HeldParamArray HoldWrittenHeaderArray(const ClassTypeInfo& cls, size_t i,
                                             Expr* written, SimContext& ctx,
                                             Arena& arena) {
  static constexpr std::string_view kStandIn = "header array";
  const std::string_view kName = cls.decl->params[i].first;
  ClassTypeInfo::PropertyInfo prop = *cls.FindProperty(kName);
  prop.init_expr = written;
  ctx.PushScope();
  HeldParamArray held = BindUnpackedParamLocal(
      HeaderArrayParam(*cls.decl, i, kStandIn), cls, prop, ctx, arena);
  ctx.PopScope();
  held.name = kName;
  return held;
}

static void BindHeldHeaderArray(const HeldParamArray& held, SimContext& ctx,
                                Arena& arena) {
  if (held.entries != nullptr) {
    *ctx.CreateAssocArray(held.name, held.entries->elem_width,
                          held.entries->is_string_key) = *held.entries;
    return;
  }
  ctx.RegisterLocalArray(held.name, held.shape);
  for (uint32_t k = 0; k < held.elements.size(); ++k) {
    const auto* key = arena.Create<std::string>(
        std::string(held.name) + ArrayElementSuffixAt(held.shape, k));
    ctx.BindLocalVariable(*key, held.elements[k]);
  }
}

void BindDefaultHeaderArray(const ClassTypeInfo& cls, size_t i, SimContext& ctx,
                            Arena& arena) {
  const std::string_view kName = cls.decl->params[i].first;
  BindUnpackedParamLocal(HeaderArrayParam(*cls.decl, i, kName), cls,
                         *cls.FindProperty(kName), ctx, arena);
}

static bool ReadsAHeaderArray(const Expr* value, const ClassDecl& decl) {
  return AnySubExpr(value, [&decl](const Expr* e) {
    return e->kind == ExprKind::kIdentifier &&
           decl.param_port_unpacked_dims.contains(e->text);
  });
}

Expr* OverrideExprOf(const std::vector<DataType>& actuals, size_t i,
                     std::string_view name) {
  const DataType* actual = ActualForParam(actuals, i, name);
  return actual == nullptr ? nullptr : actual->type_ref_expr;
}

std::vector<EarlierHeaderArray> HeaderArraysReadByDefault(
    const ClassTypeInfo& cls, size_t i, const std::vector<DataType>& actuals,
    SimContext& ctx, Arena& arena) {
  std::vector<EarlierHeaderArray> arrays;
  const ClassDecl& decl = *cls.decl;
  if (!ReadsAHeaderArray(decl.params[i].second, decl)) return arrays;
  arrays.reserve(i);
  for (size_t j = 0; j < i; ++j) {
    const std::string_view kName = decl.params[j].first;
    if (!decl.param_port_unpacked_dims.contains(kName)) continue;
    EarlierHeaderArray earlier{.index = j, .written = std::nullopt};
    if (Expr* written = OverrideExprOf(actuals, j, kName))
      earlier.written = HoldWrittenHeaderArray(cls, j, written, ctx, arena);
    arrays.push_back(std::move(earlier));
  }
  return arrays;
}

void BindHeaderArrays(const ClassTypeInfo& cls,
                      const std::vector<EarlierHeaderArray>& arrays,
                      SimContext& ctx, Arena& arena) {
  for (const EarlierHeaderArray& earlier : arrays) {
    if (earlier.written.has_value()) {
      BindHeldHeaderArray(*earlier.written, ctx, arena);
    } else {
      BindDefaultHeaderArray(cls, earlier.index, ctx, arena);
    }
  }
}

void FoldClassBodyParams(ClassParamSizer sizer,
                         const ClassParamStorage& storage, SimContext& ctx,
                         Arena& arena) {
  const ClassDecl* decl = sizer.Decl();
  ctx.PushScope();
  const EnumTypeVisitor kBindLabels = sizer.BindingLabels(ctx);
  for (size_t i = 0; i < decl->params.size(); ++i) {
    std::string_view pname = decl->params[i].first;
    if (decl->type_param_names.count(pname) != 0) {
      sizer.BindTypeParam(i, ctx);
      continue;
    }
    if (const DataType* type = ParamType(*decl, i))
      ForEachEnumTypeIn(*type, kBindLabels);
    const Logic4Vec& value = storage.header(pname);
    sizer.Record(i, value);
    BindParamLocal({pname, ParamType(*decl, i), PortParamDims(*decl, pname)},
                   value, storage.sized, ctx, arena);
  }
  if (storage.declared_by != nullptr)
    EnterClassDeclaration(*storage.declared_by, ctx);
  for (const auto* m : decl->members) {
    ForEachEnumTypeOfMember(*m, kBindLabels);
    if (!m->is_param) continue;
    Logic4Vec value = OwnRhsWords(
        sizer.Value(m->name, &m->data_type, m->init_expr, ctx, arena), arena);
    storage.store(m->name, value);
    BindParamLocal({m->name, &m->data_type, &m->unpacked_dims}, value,
                   storage.sized, ctx, arena);
  }
  if (storage.sized != nullptr)
    SizePropertiesReadingParamParts(storage.sized, ctx, arena);
  ctx.PopScope();
}

static bool IsSecondNameOfAParameter(const ModuleItem& item) {
  return item.is_second_name && item.typedef_type.scope_name.empty() &&
         !item.typedef_type.names_class;
}

static void AddNamedTypedefs(const DataType& type, const SimContext& ctx,
                             TypedefMap& types) {
  const DataType* named = &type;
  while (named->kind == DataTypeKind::kNamed &&
         types.count(named->type_name) == 0) {
    const ModuleItem* item = ctx.FindTypedefItem(named->type_name);
    if (item == nullptr || IsSecondNameOfAParameter(*item)) return;
    types.emplace(named->type_name, item->typedef_type);
    named = &item->typedef_type;
  }
}

TypedefMap TypeParamTypes(const ClassDecl* decl,
                          const std::vector<DataType>& actuals,
                          const SimContext& ctx) {
  TypedefMap types;
  for (size_t i = 0; i < decl->params.size(); ++i) {
    std::string_view pname = decl->params[i].first;
    if (decl->type_param_names.count(pname) == 0) continue;
    const DataType* type = ActualForParam(actuals, i, pname);
    if (type == nullptr) type = &decl->param_types[i];
    if (type->kind == DataTypeKind::kImplicit) continue;
    types.emplace(pname, *type);
    AddNamedTypedefs(*type, ctx, types);
  }
  return types;
}

static DataType FirstNamedType(const ModuleItem& item,
                               const TypedefMap& types) {
  const DataType& type = item.typedef_type;
  if (!item.is_second_name || !type.scope_name.empty()) return type;
  const auto kFirst = types.find(type.type_name);
  return kFirst == types.end() ? type : kFirst->second;
}

TypedefMap ClassNamedTypes(const ClassDecl* decl, TypedefMap types,
                           const SimContext& ctx) {
  for (const ClassMember* m : decl->members) {
    if (m->kind != ClassMemberKind::kTypedef) continue;
    const DataType kType = FirstNamedType(*m->typedef_item, types);
    types.emplace(m->name, kType);
    AddNamedTypedefs(kType, ctx, types);
  }
  return types;
}

TypedefMap EnclosingClassTypes(const ClassTypeInfo* info,
                               const SimContext& ctx) {
  TypedefMap types;
  const std::vector<DataType> kWritten;
  for (const ClassTypeInfo* outer = info->enclosing; outer != nullptr;
       outer = outer->enclosing) {
    const TypedefMap kOuter = ClassNamedTypes(
        outer->decl,
        TypeParamTypes(
            outer->decl,
            outer->param_actuals != nullptr ? *outer->param_actuals : kWritten,
            ctx),
        ctx);
    types.insert(kOuter.begin(), kOuter.end());
  }
  return types;
}

}  // namespace delta
