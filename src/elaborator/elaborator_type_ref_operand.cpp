#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <format>
#include <functional>
#include <optional>
#include <span>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_operations.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/net_data_type.h"
#include "elaborator/net_or_variable_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/scope_value_type.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_param_scope_prefix.h"
#include "elaborator/type_ref_compare_fold.h"
#include "elaborator/type_ref_walks.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/unit_param_values.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/unpacked_array_type.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

static const DataType* DeclaredTypeRefType(const DataType& dt,
                                           const TypedefMap& typedefs,
                                           const CompilationUnit* unit) {
  const auto kFound = typedefs.find(TypeChainKey(dt));
  if (kFound != typedefs.end()) return &kFound->second;
  return dt.scope_name.empty()
             ? nullptr
             : FindClassScopedTypedefType(dt.scope_name, dt.type_name, unit);
}

static bool IsScopedTypeName(const Expr* e) {
  return e != nullptr && e->kind == ExprKind::kMemberAccess &&
         e->is_scope_resolution;
}

static bool IsScopedName(const Expr* e) {
  return IsScopedTypeName(e) ||
         (e != nullptr && e->kind == ExprKind::kIdentifier &&
          !e->scope_prefix.empty());
}

static std::optional<DataType> TypeRefWrittenType(const Expr* op) {
  if (op->type_value != nullptr) {
    return *op->type_value;
  }
  if (op->lhs->kind == ExprKind::kIdentifier)
    return TypeNameToDataType(op->lhs->text);
  if (op->lhs->kind != ExprKind::kMemberAccess) return std::nullopt;
  DataType spelled = TypeSpelledBy(op->lhs);
  if (spelled.kind != DataTypeKind::kNamed) return std::nullopt;
  return spelled;
}

static bool IsBareName(const DataType& dt) {
  return dt.kind == DataTypeKind::kNamed && dt.scope_name.empty() &&
         dt.packed_dim_left == nullptr;
}

static std::optional<DataType> ThroughTypeNames(const DataType& written,
                                                const TypedefMap& typedefs,
                                                const CompilationUnit* unit,
                                                Arena& arena) {
  std::deque<DataType> specialized;
  const std::vector<const DataType*> kChain =
      ChainOfTypes(written, [&](const DataType& named) -> const DataType* {
        auto spec = SpecializeClassScopedType(named, unit, {}, typedefs, arena);
        if (!spec) return DeclaredTypeRefType(named, typedefs, unit);
        if (!spec->unpacked_dims.empty()) return nullptr;
        return &specialized.emplace_back(std::move(spec->type));
      });
  if (kChain.back()->kind == DataTypeKind::kNamed) return std::nullopt;
  DataType type = written;
  for (const DataType* declared : std::span(kChain).subspan(1))
    type = WithElementType(type, *declared);
  return type;
}

static std::optional<DataType> PackedArrayOfScopedType(
    const Expr* written, const TypedefMap& typedefs,
    const CompilationUnit* unit, Arena& arena) {
  DataType spelled = TypeSpelledBy(written);
  if (spelled.scope_name.empty() ||
      !ThroughTypeNames(spelled, typedefs, unit, arena)) {
    return std::nullopt;
  }
  return spelled;
}

static std::optional<DataType> TypeRefOperandType(const Expr* op,
                                                  const TypedefMap& typedefs,
                                                  const CompilationUnit* unit,
                                                  Arena& arena) {
  if (std::optional<DataType> written = TypeRefWrittenType(op)) return written;
  return PackedArrayOfScopedType(op->lhs, typedefs, unit, arena);
}

static const ModuleItem* FunctionAmong(const std::vector<ModuleItem*>& items,
                                       std::string_view name) {
  auto it = std::ranges::find_if(items, [&](const ModuleItem* item) {
    if (item->name != name) return false;
    if (item->kind == ModuleItemKind::kDpiImport) return !item->dpi_is_task;
    return item->kind == ModuleItemKind::kFunctionDecl &&
           item->method_class.empty();
  });
  return it != items.end() ? *it : nullptr;
}

static const ModuleItem* PackageFunction(const Expr* scoped,
                                         const CompilationUnit* unit) {
  if (scoped->kind != ExprKind::kMemberAccess || !scoped->is_scope_resolution ||
      scoped->lhs->kind != ExprKind::kIdentifier) {
    return nullptr;
  }
  auto pkg = std::ranges::find_if(unit->packages, [&](const PackageDecl* p) {
    return p->name == scoped->lhs->text;
  });
  if (pkg == unit->packages.end()) return nullptr;
  return FunctionAmong((*pkg)->items, scoped->rhs->text);
}

const ModuleItem* ElaboratorOperationRules::BareNamedFunction(
    std::string_view name) const {
  auto it = func_decls_.find(name);
  if (it != func_decls_.end()) return it->second;
  if (!module_decl_path_.empty()) {
    if (const ModuleItem* fn =
            FunctionAmong(module_decl_path_.back()->items, name))
      return fn;
  }
  return FunctionAmong(unit_->cu_items, name);
}

DeclaringScope ElaboratorOperationRules::ScopeOfUnit() const {
  return {.unit = *unit_,
          .package = nullptr,
          .items = unit_->cu_items,
          .constants = cu_param_scope_};
}

DataType ElaboratorOperationRules::ReturnTypeOf(const ModuleItem& fn) const {
  for (const PackageDecl* pkg : unit_->packages) {
    if (std::ranges::contains(pkg->items, &fn)) {
      return TypeBehindScope(fn.return_type,
                             ScopeOfPackage(*pkg, *unit_, cu_param_scope_),
                             arena_);
    }
  }
  return std::ranges::contains(unit_->cu_items, &fn)
             ? TypeBehindScope(fn.return_type, ScopeOfUnit(), arena_)
             : fn.return_type;
}

DeclaredValue ElaboratorOperationRules::ReturnValueOf(
    const ModuleItem& fn) const {
  DeclaredValue value{ReturnTypeOf(fn)};
  if (WithTypedefDims(value.type, {}, ArrayTables()).dims.empty())
    value.dims = fn.return_array_dims;
  return value;
}

std::optional<DeclaredValue> ElaboratorOperationRules::CalledFunctionValue(
    const Expr* e) const {
  if (e->kind != ExprKind::kCall) return std::nullopt;
  if (const ModuleItem* fn = RegisteredConstFunc(e)) return ReturnValueOf(*fn);
  const ModuleItem* fn = nullptr;
  if (e->lhs == nullptr || e->lhs->kind == ExprKind::kIdentifier) {
    fn = BareNamedFunction(e->callee);
  } else {
    fn = PackageFunction(e->lhs, unit_);
  }
  if (fn != nullptr) return ReturnValueOf(*fn);
  std::optional<DataType> method = ClassScopedCallType(e->lhs);
  if (!method) return std::nullopt;
  return DeclaredValue{std::move(*method)};
}

std::optional<DataType> ElaboratorOperationRules::CalledFunctionType(
    const Expr* e) const {
  std::optional<DeclaredValue> value = CalledFunctionValue(e);
  if (!value) return std::nullopt;
  return std::move(value->type);
}

static const std::vector<DataType>& NoArguments() {
  static const std::vector<DataType> kNone;
  return kNone;
}

std::optional<DataType> ElaboratorOperationRules::ClassScopedCallType(
    const Expr* scoped) const {
  if (unit_ == nullptr || scoped == nullptr ||
      scoped->kind != ExprKind::kMemberAccess || !scoped->is_scope_resolution ||
      scoped->rhs == nullptr) {
    return std::nullopt;
  }
  std::vector<const ClassDecl*> chain =
      ClassChainOfScopePrefix(scoped->lhs, unit_);
  if (chain.empty()) return std::nullopt;
  std::optional<UnpackedArrayType> method = MemberTypeOf(
      {chain.back(), &NoArguments()}, scoped->rhs->text, InstantiatingScope());
  if (!method || !method->dims.empty()) return std::nullopt;
  return std::move(method->element);
}

std::optional<ClassSpecialization> ElaboratorOperationRules::ClassTypeOf(
    const DataType& type) const {
  const std::vector<const DataType*> kChain = TypesInChain(type, typedefs_);
  const auto kClass = std::ranges::find_if(kChain, [this](const DataType* at) {
    return at->scope_name.empty()
               ? class_names_.contains(at->type_name)
               : ClassOfDeclaredType(*at, {}, unit_) != nullptr;
  });
  const DataType& at = kClass == kChain.end() ? *kChain.back() : **kClass;
  if (at.kind != DataTypeKind::kNamed) return std::nullopt;
  const ClassDecl* cls = ClassOfDeclaredType(at, {}, unit_);
  const auto kInModule = module_classes_.find(at.type_name);
  if (cls == nullptr && at.scope_name.empty() &&
      kInModule != module_classes_.end())
    cls = kInModule->second;
  if (cls == nullptr) return std::nullopt;
  return ClassSpecialization{cls, &at.type_params};
}

DataType ElaboratorOperationRules::InPackage(const DataType& type,
                                             const PackageDecl& pkg) const {
  return NamedBehindScope(type, ScopeOfPackage(pkg, *unit_, cu_param_scope_),
                          arena_);
}

DeclaredValue ElaboratorOperationRules::ValueInPackage(
    DeclaredValue value, const PackageDecl* pkg) const {
  if (pkg != nullptr) value.type = InPackage(value.type, *pkg);
  return value;
}

static std::optional<DeclaredValue> UnitScopeValue(const DeclaringScope& scope,
                                                   std::string_view name,
                                                   const OuterScope& outer) {
  std::optional<DeclaredValue> value = ScopeValue(scope, name, outer);
  return value ? value : ImportedValue(scope.items, name, outer);
}

static const ModuleItem* PackageTypedefNamed(const PackageDecl& pkg,
                                             const DataType& type) {
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty())
    return nullptr;
  auto found = std::ranges::find_if(pkg.items, [&](const ModuleItem* item) {
    return item->kind == ModuleItemKind::kTypedef &&
           item->name == type.type_name;
  });
  return found == pkg.items.end() ? nullptr : *found;
}

UnpackedArrayType ElaboratorOperationRules::InProcedurePackage(
    DataType written, const PackageDecl* pkg) const {
  if (pkg == nullptr) return UnpackedArrayType{std::move(written), {}};
  const ModuleItem* typedef_item = PackageTypedefNamed(*pkg, written);
  if (typedef_item != nullptr && !typedef_item->unpacked_dims.empty()) {
    return UnpackedArrayType{InPackage(typedef_item->typedef_type, *pkg),
                             typedef_item->unpacked_dims};
  }
  return UnpackedArrayType{InPackage(written, *pkg), {}};
}

static const PackageDecl* PackageDeclaring(const ClassDecl* cls,
                                           const CompilationUnit& unit) {
  for (const PackageDecl* pkg : unit.packages) {
    if (std::ranges::any_of(pkg->items, [&](const ModuleItem* item) {
          return item->kind == ModuleItemKind::kClassDecl &&
                 item->class_decl == cls;
        })) {
      return pkg;
    }
  }
  return nullptr;
}

static std::optional<SpecializedClassType> WrittenMemberType(
    const ClassMember& member) {
  if (member.kind == ClassMemberKind::kProperty)
    return SpecializedClassType{member.data_type, member.unpacked_dims};
  if (member.kind == ClassMemberKind::kMethod &&
      member.method->kind == ModuleItemKind::kFunctionDecl)
    return SpecializedClassType{member.method->return_type, {}};
  return std::nullopt;
}

static std::optional<SpecializedClassType> WrittenValueType(
    const OwnedClassValue& value) {
  if (value.enumeration != nullptr)
    return SpecializedClassType{*value.enumeration, {}};
  if (value.member == nullptr) return std::nullopt;
  return WrittenMemberType(*value.member);
}

std::optional<UnpackedArrayType> ElaboratorOperationRules::MemberTypeOf(
    const ClassSpecialization& handle, std::string_view name,
    const ScopeMap& constants) const {
  const OwnedClassValue kOwned =
      FindClassValue(handle.cls, name, constants, unit_);
  std::optional<SpecializedClassType> written = WrittenValueType(kOwned);
  if (!written) return std::nullopt;
  if (const PackageDecl* pkg = PackageDeclaring(kOwned.owner, *unit_))
    written->type = InPackage(written->type, *pkg);
  ClassSpecialization owner = handle;
  while (owner.cls != kOwned.owner && owner.args != nullptr) {
    owner = {FindBaseClass(owner.cls, unit_),
             SpecializedExtendsArguments(owner, constants, typedefs_, arena_)};
  }
  if (owner.args == nullptr) return std::nullopt;
  std::optional<SpecializedClassType> typed =
      SpecializedMemberType(owner, *written, constants, typedefs_, arena_);
  if (!typed) return std::nullopt;
  return UnpackedArrayType{std::move(typed->type),
                           std::move(typed->unpacked_dims)};
}

std::optional<UnpackedArrayType> ElaboratorOperationRules::ClassMemberType(
    const DataType& handle, std::string_view name,
    const ScopeMap& constants) const {
  std::optional<ClassSpecialization> cls = ClassTypeOf(handle);
  if (!cls) return std::nullopt;
  return MemberTypeOf(*cls, name, constants);
}

std::optional<bool> ElaboratorOperationRules::DataTypesMatch(
    const DataType& a, const DataType& b, const ScopeMap& constants) const {
  std::optional<ClassSpecialization> class_a = ClassTypeOf(a);
  std::optional<ClassSpecialization> class_b = ClassTypeOf(b);
  if (class_a && class_b)
    return SameSpecialization(*class_a, *class_b, constants, typedefs_);
  if (class_a || class_b) {
    if (!ThroughTypeNames(class_a ? b : a, typedefs_, unit_, arena_))
      return std::nullopt;
    return false;
  }
  std::optional<DataType> type_a =
      ThroughTypeNames(a, typedefs_, unit_, arena_);
  std::optional<DataType> type_b =
      ThroughTypeNames(b, typedefs_, unit_, arena_);
  if (!type_a || !type_b) return std::nullopt;
  return TypesMatch(*type_a, *type_b, constants);
}

std::optional<UnpackedArrayType> ElaboratorOperationRules::TypeRefOperandArray(
    const Expr* op, const RtlirModule* mod) const {
  if (IsScopedName(op->lhs)) {
    if (std::optional<UnpackedArrayType> value = TypeRefArrayType(op->lhs, mod))
      return value;
  }
  std::optional<DataType> written =
      TypeRefOperandType(op, typedefs_, unit_, arena_);
  if (written && IsBareName(*written)) {
    std::optional<UnpackedArrayType> value;
    InOperandScope(mod, [&](const ExprTypeScope& scope) {
      if (std::optional<DeclaredValue> declared =
              scope.value_named(written->type_name)) {
        value = UnpackedArrayType{declared->type, declared->dims};
      }
    });
    if (value) return value;
  }
  if (written) {
    return InProcedurePackage(std::move(*written),
                              mod == nullptr && type_ref_in_unit_procedure_
                                  ? type_ref_package_
                                  : nullptr);
  }
  if (std::optional<DataType> returned = CalledFunctionType(op->lhs))
    return UnpackedArrayType{std::move(*returned), {}};
  return TypeRefArrayType(op->lhs, mod);
}

TypeShapeTables ElaboratorOperationRules::ArrayTables() const {
  return TypeShapeTables{typedefs_, td_array_dims_, class_names_};
}

std::optional<UnpackedArrayType>
ElaboratorOperationRules::ResolveTypeRefOperandArray(
    const Expr* op, const RtlirModule* mod) const {
  if (op->kind != ExprKind::kTypeRef) return std::nullopt;
  std::optional<UnpackedArrayType> written = TypeRefOperandArray(op, mod);
  if (!written) return std::nullopt;
  UnpackedArrayType array = WithTypedefDims(
      written->element, std::move(written->dims), ArrayTables());
  if (ClassTypeOf(array.element)) return array;
  std::optional<DataType> element =
      ThroughTypeNames(array.element, typedefs_, unit_, arena_);
  if (!element) return std::nullopt;
  array.element = std::move(*element);
  return array;
}

std::optional<DataType> ElaboratorOperationRules::ResolveTypeRefOperandType(
    const Expr* op, const RtlirModule* mod) const {
  std::optional<UnpackedArrayType> array = ResolveTypeRefOperandArray(op, mod);
  if (!array || !array->dims.empty()) return std::nullopt;
  return std::move(array->element);
}

static DataType ParamValueType(const RtlirParamDecl& param, Arena& arena) {
  if (!param.decl_type_implicit) {
    return *param.decl_type;
  }
  if (param.is_real_value)
    return TypeNameToDataType(param.value_is_shortreal ? "shortreal" : "real");
  ParamStorageShape shape = ParamStorageShapeOf(param);
  return VectorType(shape.width, shape.is_signed, true, arena);
}

namespace {
struct ValueLookup {
  const RtlirModule& mod;
  const GenBlockPrefixes& blocks;
  const TypedefMap& typedefs;
  Arena& arena;
  const OuterScope& outer;
};
}  // namespace

static DataType EnumConstantType(const RtlirVariable& constant,
                                 const ValueLookup& lookup) {
  if (lookup.typedefs.contains(constant.constant_of_enum))
    return TypeNameToDataType(constant.constant_of_enum);
  const std::vector<RtlirEnumMember>& members =
      lookup.mod.enum_types.at(constant.constant_of_enum);
  return *members.front().enumeration;
}

static DeclaredValue ParamValueOf(const RtlirParamDecl& param, Arena& arena) {
  DeclaredValue value{ParamValueType(param, arena)};
  if (param.unpacked_dims != nullptr) value.dims = *param.unpacked_dims;
  return value;
}

static std::optional<DeclaredValue> ValueIn(std::string_view name,
                                            const ValueLookup& lookup) {
  const NearestDeclaration kNamed =
      NearestDeclarationOf(name, lookup.mod, lookup.blocks);
  if (kNamed.loop_index != nullptr)
    return DeclaredValue{TypeNameToDataType("integer")};
  if (NamesAType(kNamed)) return std::nullopt;
  if (kNamed.param != nullptr) return ParamValueOf(*kNamed.param, lookup.arena);
  if (kNamed.variable != nullptr && kNamed.variable->is_enum_constant)
    return DeclaredValue{EnumConstantType(*kNamed.variable, lookup)};
  if (kNamed.imported != nullptr)
    return ScopedValue(kNamed.imported->package, name, lookup.outer);
  if (std::optional<DeclaredValue> value =
          NetOrVariableValue(lookup.mod, StoredName(kNamed, name))) {
    return value;
  }
  if (lookup.typedefs.contains(name)) return std::nullopt;
  return OuterValue(lookup.mod, name, lookup.outer);
}

static ScopeMap WithEveryConstantOf(const RtlirModule& mod,
                                    ScopeMap constants) {
  for (const RtlirParamDecl& param : mod.params) {
    if (param.is_resolved && !param.is_type_param && !param.is_real_value) {
      constants.try_emplace(param.name, param.resolved_value);
    }
  }
  for (const auto& enumeration : mod.enum_types) {
    for (const RtlirEnumMember& constant : enumeration.second) {
      if (!constant.is_hidden)
        constants.try_emplace(constant.name, constant.value);
    }
  }
  return constants;
}

ScopeMap ElaboratorOperationRules::ConstantsAmongLocals(
    const RtlirModule& mod) const {
  ScopeMap constants = WithEveryConstantOf(mod, BuildParamScope(&mod));
  for (const BlockValue& local : type_ref_block_vars_)
    constants.erase(local.name);
  return constants;
}

void ElaboratorOperationRules::InExprTypeScope(
    const RtlirModule& mod,
    const std::function<void(const ExprTypeScope&)>& use) const {
  const ScopeMap kConstants = ConstantsAmongLocals(mod);
  const TypeShapeTables kTables = ArrayTables();
  const OuterScope kOuter{.unit = unit_,
                          .reference = module_decl_path_.empty()
                                           ? nullptr
                                           : module_decl_path_.back(),
                          .arena = arena_,
                          .constants = cu_param_scope_};
  ValueLookup lookup{mod, gen_prefix_scopes_, typedefs_, arena_, kOuter};
  ExprTypeScope scope{
      {},
      [this](const Expr* call) { return CalledFunctionValue(call); },
      [&](const Expr* ref) { return ResolveTypeRefOperandType(ref, &mod); },
      typedefs_,
      kConstants,
      arena_};
  scope.array_tables = &kTables;
  scope.value_named =
      [&](std::string_view name) -> std::optional<DeclaredValue> {
    if (const BlockValue* local = InnermostBlockValue(name))
      return DeclaredValue{*local->type, *local->dims};
    return ValueIn(name, lookup);
  };
  scope.class_member = [this, &kConstants](const DataType& handle,
                                           std::string_view name) {
    return ClassMemberType(handle, name, kConstants);
  };
  scope.scoped_value = [&kOuter](std::string_view prefix,
                                 std::string_view name) {
    return ScopedValue(prefix, name, kOuter);
  };
  use(scope);
}

std::optional<DeclaredValue> ElaboratorOperationRules::UnitCallValue(
    const Expr* call) const {
  const PackageDecl* pkg = type_ref_package_;
  const bool kBare = call->lhs->kind == ExprKind::kIdentifier;
  const ModuleItem* fn = pkg != nullptr && kBare
                             ? FunctionAmong(pkg->items, call->callee)
                             : nullptr;
  if (fn == nullptr) return CalledFunctionValue(call);
  return ReturnValueOf(*fn);
}

ScopeMap ElaboratorOperationRules::UnitProcedureConstants() const {
  return ConstantsVisibleIn(
      type_ref_package_ != nullptr
          ? ScopeOfPackage(*type_ref_package_, *unit_, cu_param_scope_)
          : ScopeOfUnit());
}

void ElaboratorOperationRules::InUnitExprTypeScope(
    const std::function<void(const ExprTypeScope&)>& use) const {
  const TypeShapeTables kTables = ArrayTables();
  const OuterScope kOuter{.unit = unit_,
                          .reference = nullptr,
                          .arena = arena_,
                          .constants = cu_param_scope_};
  const PackageDecl* pkg = type_ref_package_;
  const ScopeMap kConstants = UnitProcedureConstants();
  ExprTypeScope scope{
      {},         [this](const Expr* call) { return UnitCallValue(call); },
      {},         typedefs_,
      kConstants, arena_};
  scope.array_tables = &kTables;
  const DeclaringScope kUnit = ScopeOfUnit();
  const DeclaringScope kDeclaring =
      pkg != nullptr ? ScopeOfPackage(*pkg, *unit_, cu_param_scope_) : kUnit;
  scope.value_named =
      [&](std::string_view name) -> std::optional<DeclaredValue> {
    if (const BlockValue* local = InnermostBlockValue(name))
      return ValueInPackage(DeclaredValue{*local->type, *local->dims}, pkg);
    return UnitScopeValue(kDeclaring, name, kOuter);
  };
  scope.scoped_value =
      [&](std::string_view prefix,
          std::string_view name) -> std::optional<DeclaredValue> {
    if (prefix != "$unit") return ScopedValue(prefix, name, kOuter);
    if (pkg != nullptr) return std::nullopt;
    return ScopeValue(kUnit, name, kOuter);
  };
  scope.class_member = [this](const DataType& handle, std::string_view name) {
    return ClassMemberType(handle, name, cu_param_scope_);
  };
  use(scope);
}

static bool DeclaresEnumConstant(const DataType& type, std::string_view name) {
  return std::ranges::any_of(
      EnumMembersWrittenIn(type),
      [&](const EnumMember& member) { return member.name == name; });
}

static bool ClassDeclaresName(const ClassDecl& cls, std::string_view name,
                              const CompilationUnit* unit) {
  if (FindMemberAndOwner(&cls, name, unit).member != nullptr) return true;
  return std::ranges::any_of(cls.members, [&](const ClassMember* member) {
    return DeclaresEnumConstant(member->data_type, name) ||
           (member->typedef_item != nullptr &&
            DeclaresEnumConstant(member->typedef_item->typedef_type, name));
  });
}

static void ReportUndeclaredClassMember(const Expr* written, SourceLoc loc,
                                        const CompilationUnit* unit,
                                        DiagEngine& diag) {
  const Expr* operand = written != nullptr ? TypeRefOperand(written) : nullptr;
  if (operand == nullptr || operand->kind != ExprKind::kMemberAccess ||
      !operand->is_scope_resolution ||
      operand->lhs->kind != ExprKind::kIdentifier ||
      operand->lhs->has_param_spec ||
      PackageNamed(*unit, operand->lhs->text) != nullptr) {
    return;
  }
  const ClassDecl* cls = FindClassDecl(operand->lhs->text, unit);
  if (cls == nullptr || !cls->params.empty() || !cls->base_class.empty() ||
      !cls->extends_interfaces.empty() ||
      ClassDeclaresName(*cls, operand->rhs->text, unit)) {
    return;
  }
  diag.Error(loc,
             std::format("class '{}' declares no member '{}'", cls->name,
                         operand->rhs->text),
             Subclause("8.23"));
}

void ElaboratorOperationRules::ValidateUnitScopeTypeRefArgs() {
  for (const UnitScopeTypeRef& ref : unit_scope_type_refs_) {
    type_ref_package_ = ref.package;
    InLocals(ref.locals,
             [&] { CheckTypeRefArgInner(ref.operand, ref.loc, nullptr); });
    ReportUndeclaredClassMember(ref.operand, ref.loc, unit_, diag_);
  }
  type_ref_package_ = nullptr;
}

const ElaboratorOperationRules::BlockValue*
ElaboratorOperationRules::InnermostBlockValue(std::string_view name) const {
  auto local = std::ranges::find_if(
      type_ref_block_vars_.rbegin(), type_ref_block_vars_.rend(),
      [&](const BlockValue& value) { return value.name == name; });
  return local == type_ref_block_vars_.rend() ? nullptr : &*local;
}

void ElaboratorOperationRules::InLocals(std::span<const ProceduralLocal> locals,
                                        const std::function<void()>& use) {
  const size_t kMark = type_ref_block_vars_.size();
  for (const ProceduralLocal& local : locals) {
    type_ref_block_vars_.push_back({local.name,
                                    DeclaresSelectableType(*local.type),
                                    local.type, local.unpacked_dims});
  }
  use();
  type_ref_block_vars_.resize(kMark);
}

bool ElaboratorOperationRules::InOperandScope(
    const RtlirModule* mod,
    const std::function<void(const ExprTypeScope&)>& use) const {
  if (mod != nullptr) {
    InExprTypeScope(*mod, use);
    return true;
  }
  if (!type_ref_in_unit_procedure_) return false;
  InUnitExprTypeScope(use);
  return true;
}

std::optional<DataType> ElaboratorOperationRules::TypeRefExprType(
    const Expr* expr, const RtlirModule* mod) const {
  if (expr->kind == ExprKind::kTypeRef) {
    std::optional<UnpackedArrayType> operand = TypeRefOperandArray(expr, mod);
    if (!operand) return std::nullopt;
    return std::move(operand->element);
  }
  std::optional<DataType> type;
  InOperandScope(mod, [&](const ExprTypeScope& scope) {
    type = ExprSelfType(expr, scope);
  });
  return type;
}

std::optional<UnpackedArrayType> ElaboratorOperationRules::TypeRefArrayType(
    const Expr* expr, const RtlirModule* mod) const {
  if (expr == nullptr) return std::nullopt;
  std::optional<UnpackedArrayType> array;
  InOperandScope(mod, [&](const ExprTypeScope& scope) {
    array = ExprSelfArrayType(expr, scope);
  });
  return array;
}

std::optional<UnpackedArrayType> ElaboratorOperationRules::TypeRefValueArray(
    const Expr* ref, const RtlirModule* mod) const {
  std::optional<UnpackedArrayType> array =
      ref != nullptr && ref->kind == ExprKind::kTypeRef
          ? TypeRefOperandArray(ref, mod)
          : TypeRefArrayType(ref, mod);
  if (!array) return std::nullopt;
  UnpackedArrayType whole =
      WithTypedefDims(array->element, std::move(array->dims), ArrayTables());
  if (whole.dims.empty()) return std::nullopt;
  return whole;
}

std::vector<Expr*> ElaboratorOperationRules::TypeRefUnpackedDims(
    const Expr* ref, const RtlirModule* mod) const {
  std::optional<UnpackedArrayType> array = TypeRefValueArray(ref, mod);
  if (!array) return ScopedTypedefUnpackedDims(ref, ArrayTables(), unit_);
  return std::move(array->dims);
}

std::optional<bool> ElaboratorOperationRules::TypeRefsMatch(
    const Expr* a, const Expr* b, const RtlirModule* mod) const {
  std::optional<UnpackedArrayType> type_a = ResolveTypeRefOperandArray(a, mod);
  std::optional<UnpackedArrayType> type_b = ResolveTypeRefOperandArray(b, mod);
  if (!type_a || !type_b) return std::nullopt;
  const ScopeMap kConstants =
      mod != nullptr ? WithEveryConstantOf(*mod, BuildParamScope(mod))
      : type_ref_in_unit_procedure_ ? UnitProcedureConstants()
                                    : InstantiatingScope();
  return UnpackedArrayTypesMatch(*type_a, *type_b, ArrayTables(), kConstants,
                                 [&](const DataType& x, const DataType& y) {
                                   return DataTypesMatch(x, y, kConstants);
                                 });
}

std::optional<int64_t> ElaboratorOperationRules::EvalConstTypeRefCompare(
    const Expr* expr, const RtlirModule* mod) const {
  if (!IsTypeRefComparison(expr)) return std::nullopt;
  std::optional<bool> matched = TypeRefsMatch(expr->lhs, expr->rhs, mod);
  if (!matched) return std::nullopt;
  bool is_negated =
      expr->op == TokenKind::kBangEq || expr->op == TokenKind::kBangEqEq;
  return (*matched != is_negated) ? 1 : 0;
}

std::optional<int64_t> ElaboratorOperationRules::EvalUnitConstTypeRefCompare(
    const Expr* expr) {
  const std::string_view kPrefix = CurrentUnitNamePrefix();
  auto pkg = std::ranges::find(unit_->packages, kPrefix, &PackageDecl::name);
  if (!kPrefix.empty() && pkg == unit_->packages.end())
    return EvalConstTypeRefCompare(expr, nullptr);
  type_ref_in_unit_procedure_ = true;
  type_ref_package_ = pkg == unit_->packages.end() ? nullptr : *pkg;
  std::optional<int64_t> holds = EvalConstTypeRefCompare(expr, nullptr);
  type_ref_package_ = nullptr;
  type_ref_in_unit_procedure_ = false;
  if (holds.has_value()) {
    unit_type_ref_compares_.push_back(
        {.expr = expr, .gen_prefix = {}, .holds = *holds != 0});
  }
  return holds;
}

static std::optional<DataType> SpecializationTypedefNamedBy(
    const Expr& ref, const CompilationUnit* unit) {
  if (ref.kind != ExprKind::kMemberAccess || !ref.is_scope_resolution ||
      ref.lhs->kind != ExprKind::kIdentifier || !ref.lhs->has_param_spec) {
    return std::nullopt;
  }
  DataType spelled = TypeSpelledBy(&ref);
  if (!ResolveParameterizedType(spelled, unit)) return std::nullopt;
  return spelled;
}

static bool NamesALaterScopeItem(const Expr& ref,
                                 std::span<const ProceduralLocal> locals,
                                 const std::vector<ModuleItem*>& items) {
  if (ref.kind != ExprKind::kIdentifier) return false;
  if (std::ranges::any_of(locals, [&](const ProceduralLocal& local) {
        return local.name == ref.text;
      })) {
    return false;
  }
  const ModuleItem* item = ItemNamed(items, ref.text);
  return item != nullptr && !PrecedesInText(item->loc, ref.range.start);
}

std::vector<Expr*> ElaboratorOperationRules::ResolveUnitScopeTypeRef(
    DataType& dt, std::span<const ProceduralLocal> locals) {
  std::vector<Expr*> taken;
  const Expr* ref = dt.type_ref_expr;
  if (NamesALaterScopeItem(*ref, locals,
                           type_ref_package_ != nullptr
                               ? type_ref_package_->items
                               : unit_->cu_items)) {
    return taken;
  }
  if (NamesPackageType(*ref, unit_)) {
    AdoptReferencedType(dt, TypeSpelledBy(ref));
    return taken;
  }
  if (const DataType* class_typedef = ClassTypedefNamedBy(*ref, unit_)) {
    AdoptReferencedType(dt, *class_typedef);
    return taken;
  }
  if (std::optional<DataType> specialized =
          SpecializationTypedefNamedBy(*ref, unit_)) {
    AdoptReferencedType(dt, *specialized);
    return taken;
  }
  InLocals(locals, [&] {
    if (std::optional<UnpackedArrayType> array =
            TypeRefValueArray(ref, nullptr)) {
      taken = std::move(array->dims);
      AdoptReferencedType(dt, array->element);
    } else if (std::optional<DataType> type = TypeRefExprType(ref, nullptr)) {
      AdoptExpressionType(dt, type, arena_);
    } else {
      dt.type_ref_expr->asks_for_object_member = false;
    }
  });
  return taken;
}

void ElaboratorOperationRules::TypeUnitScopeNames(
    const std::function<void()>& register_names) {
  type_ref_in_unit_procedure_ = true;
  ResolveUnitScopeTypeNames(
      unit_, arena_,
      [this](const PackageDecl* pkg) { type_ref_package_ = pkg; },
      [&](DataType& dt, SourceLoc,
          std::span<const ProceduralLocal> locals) -> std::vector<Expr*> {
        register_names();
        return ResolveUnitScopeTypeRef(dt, locals);
      });
  type_ref_package_ = nullptr;
  type_ref_in_unit_procedure_ = false;
}

void ElaboratorOperationRules::ElaborateUnitScopeProcedures() {
  type_ref_in_unit_procedure_ = true;
  const TypeRefResolver kResolve =
      [this](DataType& dt, SourceLoc, std::span<const ProceduralLocal> locals) {
        return ResolveUnitScopeTypeRef(dt, locals);
      };
  const TypeRefCompareFolder kFold = [this](const Expr* e,
                                            const Expr* recorded_as) {
    std::optional<int64_t> holds = EvalConstTypeRefCompare(e, nullptr);
    if (holds.has_value()) {
      unit_type_ref_compares_.push_back(
          {.expr = recorded_as, .gen_prefix = {}, .holds = *holds != 0});
    }
    return holds;
  };
  const ProceduralStmtVisitor kVisit =
      [&](Stmt* s, std::span<const ProceduralLocal> locals) {
        InLocals(locals, [&] { FoldTypeRefComparesOfStmt(s, kFold); });
      };
  ResolveUnitScopeProcedureTypeRefs(
      unit_, arena_,
      [this](const PackageDecl* pkg) { type_ref_package_ = pkg; }, kResolve,
      kVisit);
  type_ref_package_ = nullptr;
  type_ref_in_unit_procedure_ = false;
  ReportUnitScopeTypeParamErrors({typedefs_, unit_, class_names_}, diag_);
}

}  // namespace delta
