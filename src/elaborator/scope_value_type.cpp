#include "elaborator/scope_value_type.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <numeric>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/assertion_body_slots.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_scope_rules_names.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/net_or_variable_type.h"
#include "elaborator/outer_scope_order.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static uint32_t InferTypeRefExprWidth(const Expr* expr,
                                      const ValueShapeOf& shape_of) {
  if (!expr) return 0;
  switch (expr->kind) {
    case ExprKind::kIdentifier:
      return shape_of(expr->text).value_or(ValueShape{}).width;
    case ExprKind::kIntegerLiteral:
      return ConstLiteralWidth(expr);
    case ExprKind::kBinary:
      return std::max(InferTypeRefExprWidth(expr->lhs, shape_of),
                      InferTypeRefExprWidth(expr->rhs, shape_of));
    case ExprKind::kTernary:
      return std::max(InferTypeRefExprWidth(expr->true_expr, shape_of),
                      InferTypeRefExprWidth(expr->false_expr, shape_of));
    case ExprKind::kConcatenation:
      return std::accumulate(expr->elements.begin(), expr->elements.end(), 0U,
                             [&](uint32_t total, const Expr* element) {
                               return total +
                                      InferTypeRefExprWidth(element, shape_of);
                             });
    case ExprKind::kUnary:
      return InferTypeRefExprWidth(expr->lhs, shape_of);
    default:
      return 0;
  }
}

static bool InferTypeRefExprSigned(const Expr* expr,
                                   const ValueShapeOf& shape_of) {
  if (!expr) return false;
  switch (expr->kind) {
    case ExprKind::kIdentifier:
      return shape_of(expr->text).value_or(ValueShape{}).is_signed;
    case ExprKind::kIntegerLiteral:
      return IsSignedLiteral(expr->text);
    case ExprKind::kBinary:
      return InferTypeRefExprSigned(expr->lhs, shape_of) &&
             InferTypeRefExprSigned(expr->rhs, shape_of);
    case ExprKind::kTernary:
      return InferTypeRefExprSigned(expr->true_expr, shape_of) &&
             InferTypeRefExprSigned(expr->false_expr, shape_of);
    case ExprKind::kConcatenation:
      return false;
    case ExprKind::kUnary:
      return InferTypeRefExprSigned(expr->lhs, shape_of);
    default:
      return false;
  }
}

static void SetTypeRefPackedDims(DataType& dt, uint32_t width, Arena& arena) {
  if (width <= 1) return;
  auto* left = arena.Create<Expr>();
  left->kind = ExprKind::kIntegerLiteral;
  left->int_val = static_cast<int64_t>(width - 1);
  auto* right = arena.Create<Expr>();
  right->kind = ExprKind::kIntegerLiteral;
  right->int_val = 0;
  dt.packed_dim_left = left;
  dt.packed_dim_right = right;
}

void AdoptLogicVector(DataType& dt, ValueShape shape, Arena& arena) {
  dt.kind = DataTypeKind::kLogic;
  dt.is_signed = shape.is_signed;
  SetTypeRefPackedDims(dt, shape.width, arena);
  dt.type_ref_expr = nullptr;
}

const ModuleItem* ItemNamed(std::span<ModuleItem* const> items,
                            std::string_view name) {
  auto it = std::ranges::find(items, name, &ModuleItem::name);
  return it == items.end() ? nullptr : *it;
}

const PackageDecl* PackageDeclaring(
    const CompilationUnit* unit, std::string_view name,
    const std::function<bool(std::string_view)>& reaches) {
  for (const PackageDecl* pkg : unit->packages) {
    if (reaches(pkg->name) && ItemNamed(pkg->items, name) != nullptr) {
      return pkg;
    }
  }
  return nullptr;
}

DataType DeclaredValueType(const ModuleItem& item, const ValueShapeOf& shape_of,
                           Arena& arena) {
  DataType type = item.data_type;
  if (type.type_ref_expr != nullptr) return type;
  if (item.kind != ModuleItemKind::kParamDecl ||
      type.kind != DataTypeKind::kImplicit || type.packed_dim_left != nullptr) {
    return OfLogicWhereImplicit(std::move(type));
  }
  AdoptLogicVector(type,
                   {InferTypeRefExprWidth(item.init_expr, shape_of),
                    InferTypeRefExprSigned(item.init_expr, shape_of)},
                   arena);
  return type;
}

DataType ScopeValueType(const ModuleItem& item,
                        std::span<ModuleItem* const> items, Arena& arena) {
  auto at = std::ranges::find(items, &item);
  std::span<ModuleItem* const> ahead =
      items.first(static_cast<size_t>(at - items.begin()));
  return DeclaredValueType(
      item,
      [&](std::string_view name) {
        return ScopeValueShape(name, ahead, arena);
      },
      arena);
}

static ScopeMap ConstantsOfScope(const ScopeMap& all,
                                 std::span<ModuleItem* const> items,
                                 std::string_view prefix) {
  ScopeMap constants = all;
  for (const ModuleItem* item : items)
    BindImportConstants(items, item, all, constants);
  for (const auto& [kName, kValue] : all) {
    if (kName.starts_with(prefix))
      constants[kName.substr(prefix.size())] = kValue;
  }
  return constants;
}

ScopeMap PackageConstants(const ScopeMap& all, const PackageDecl& pkg) {
  return ConstantsOfScope(all, pkg.items, std::string(pkg.name) + ".");
}

ScopeMap UnitConstants(const ScopeMap& all,
                       std::span<ModuleItem* const> items) {
  return ConstantsOfScope(all, items, "$unit::");
}

std::string_view DeclaringScope::Name() const {
  return package != nullptr ? package->name : "$unit";
}

DeclaringScope ScopeOfPackage(const PackageDecl& package,
                              const CompilationUnit& unit,
                              const ScopeMap& constants) {
  return {.unit = unit,
          .package = &package,
          .items = package.items,
          .constants = constants};
}

static void NameTypesOf(std::span<ModuleItem* const> items,
                        std::string_view only, std::string_view scope,
                        TypedefScopes& visible) {
  for (const ModuleItem* item : items) {
    const bool kIsClass = item->kind == ModuleItemKind::kClassDecl;
    if (!kIsClass && item->kind != ModuleItemKind::kTypedef) continue;
    const std::string_view kName =
        kIsClass ? item->class_decl->name : item->name;
    if (only.empty() || only == kName) visible[kName] = scope;
  }
}

static void NameImportedTypes(const DeclaringScope& scope, bool wildcard,
                              TypedefScopes& visible) {
  for (const ModuleItem* item : scope.items) {
    const ImportItem& imported = item->import_item;
    if (item->kind != ModuleItemKind::kImportDecl ||
        imported.is_wildcard != wildcard)
      continue;
    const PackageDecl* from = PackageNamed(scope.unit, imported.package_name);
    if (from != nullptr)
      NameTypesOf(from->items, imported.item_name, from->name, visible);
  }
}

static TypedefScopes TypesVisibleIn(const DeclaringScope& scope) {
  TypedefScopes visible;
  NameImportedTypes(scope, true, visible);
  NameImportedTypes(scope, false, visible);
  NameTypesOf(scope.items, {}, scope.Name(), visible);
  return visible;
}

ScopeMap ConstantsVisibleIn(const DeclaringScope& scope) {
  return scope.package != nullptr
             ? PackageConstants(scope.constants, *scope.package)
             : UnitConstants(scope.constants, scope.items);
}

DataType NamedBehindScope(const DataType& type, const DeclaringScope& scope,
                          Arena& arena) {
  return InTypedefScopes(type, TypesVisibleIn(scope), arena);
}

static bool WritesAConstant(const DataType& type) {
  return type.packed_dim_left != nullptr || !type.struct_members.empty() ||
         !type.enum_array_dims.empty() || !type.enum_members.empty();
}

DataType TypeBehindScope(const DataType& type, const DeclaringScope& scope,
                         Arena& arena) {
  DataType behind = NamedBehindScope(type, scope, arena);
  if (!WritesAConstant(behind)) return behind;
  const ScopeMap kConstants = ConstantsVisibleIn(scope);
  FoldTypeDims(behind, kConstants, arena);
  FoldEnumValues(behind, kConstants, arena);
  return behind;
}

static std::vector<Expr*> DimsBehindScope(std::vector<Expr*> dims,
                                          const DeclaringScope& scope,
                                          Arena& arena) {
  const TypedefScopes kTypes = TypesVisibleIn(scope);
  for (Expr*& dim : dims) {
    if (dim == nullptr || dim->kind != ExprKind::kIdentifier) continue;
    auto index = kTypes.find(dim->text);
    if (index == kTypes.end()) continue;
    dim = MemberOf(index->second, index->first, dim->range.start, arena);
    dim->is_scope_resolution = true;
  }
  FoldUnpackedDims(dims, ConstantsVisibleIn(scope), arena);
  return dims;
}

DataType ValueTypeBehindScope(const ModuleItem& item,
                              const DeclaringScope& scope, Arena& arena) {
  return TypeBehindScope(ScopeValueType(item, scope.items, arena), scope,
                         arena);
}

using EnumDeclaringVisitor = std::function<void(
    const ModuleItem& item, std::string_view path, const DataType& type)>;

static void ForEachEnumDeclaring(std::string_view name,
                                 std::span<ModuleItem* const> items,
                                 const EnumDeclaringVisitor& fn) {
  for (const ModuleItem* item : items) {
    ForEachEnumTypeOfItem(
        item, [&](std::string_view path, const DataType& type) {
          for (const EnumMember& member : type.enum_members) {
            const std::vector<std::string> kNames =
                EnumMemberDeclaredNames(member, {});
            if (std::ranges::find(kNames, name) != kNames.end())
              fn(*item, path, type);
          }
        });
  }
}

std::optional<ValueShape> EnumConstantShape(
    std::string_view name, std::span<ModuleItem* const> items) {
  std::optional<ValueShape> shape;
  ForEachEnumDeclaring(
      name, items,
      [&](const ModuleItem&, std::string_view, const DataType& type) {
        shape = ValueShape{EvalTypeWidth(type), IsSignedType(type, {})};
      });
  return shape;
}

std::optional<ValueShape> ScopeValueShape(std::string_view name,
                                          std::span<ModuleItem* const> items,
                                          Arena& arena) {
  auto param = std::ranges::find_if(items, [&](const ModuleItem* i) {
    return i->kind == ModuleItemKind::kParamDecl && i->name == name;
  });
  if (param == items.end()) return EnumConstantShape(name, items);
  DataType type = ScopeValueType(**param, items, arena);
  ResolveScopeTypeRef(type, items, arena);
  return ValueShape{EvalTypeWidth(type), type.is_signed};
}

static DataType NamedBehind(std::string_view scope,
                            std::string_view type_name) {
  DataType named;
  named.kind = DataTypeKind::kNamed;
  named.scope_name = scope;
  named.type_name = type_name;
  return named;
}

static std::optional<DataType> ScopeEnumConstantType(
    std::string_view name, const DeclaringScope& scope, Arena& arena) {
  std::optional<DataType> type;
  ForEachEnumDeclaring(
      name, scope.items,
      [&](const ModuleItem& item, std::string_view path,
          const DataType& enumeration) {
        type = item.kind == ModuleItemKind::kTypedef && path.empty()
                   ? NamedBehind(scope.Name(), item.name)
                   : TypeBehindScope(enumeration, scope, arena);
      });
  return type;
}

std::optional<DataType> PackageValueType(std::string_view package,
                                         std::string_view name,
                                         const TypeRefScope& scope) {
  const PackageDecl* pkg = PackageNamed(*scope.unit, package);
  if (pkg == nullptr) return std::nullopt;
  const DeclaringScope kPackage =
      ScopeOfPackage(*pkg, *scope.unit, scope.constants);
  if (const ModuleItem* item = ItemNamed(pkg->items, name))
    return ValueTypeBehindScope(*item, kPackage, scope.arena);
  return ScopeEnumConstantType(name, kPackage, scope.arena);
}

static std::optional<DataType> UnitValueType(std::string_view name,
                                             const TypeRefScope& scope) {
  const std::vector<ModuleItem*> kItems =
      UnitItemsBefore(scope.unit, scope.reference);
  const ModuleItem* item = ItemNamed(kItems, name);
  if (item == nullptr) return std::nullopt;
  return ValueTypeBehindScope(*item,
                              {.unit = *scope.unit,
                               .package = nullptr,
                               .items = kItems,
                               .constants = scope.constants},
                              scope.arena);
}

std::optional<DataType> OuterValueType(std::string_view name,
                                       const TypeRefScope& scope) {
  for (const RtlirImport* place : PlacesOutside(name, *scope.mod)) {
    std::optional<DataType> type =
        place == nullptr ? UnitValueType(name, scope)
                         : PackageValueType(place->package_name, name, scope);
    if (type) return type;
  }
  return std::nullopt;
}

const PackageDecl* PackageNamed(const CompilationUnit& unit,
                                std::string_view name) {
  auto it = std::ranges::find_if(
      unit.packages, [&](const PackageDecl* p) { return p->name == name; });
  return it != unit.packages.end() ? *it : nullptr;
}

static bool DeclaresValue(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kVarDecl ||
         item.kind == ModuleItemKind::kNetDecl ||
         (item.kind == ModuleItemKind::kParamDecl &&
          item.data_type.kind != DataTypeKind::kVoid);
}

std::optional<DeclaredValue> ScopeValue(const DeclaringScope& scope,
                                        std::string_view name,
                                        const OuterScope& outer) {
  const ModuleItem* item = ItemNamed(scope.items, name);
  if (item == nullptr) {
    std::optional<DataType> constant =
        ScopeEnumConstantType(name, scope, outer.arena);
    if (!constant) return std::nullopt;
    return DeclaredValue{std::move(*constant)};
  }
  if (!DeclaresValue(*item)) return std::nullopt;
  return DeclaredValue{
      .type = ValueTypeBehindScope(*item, scope, outer.arena),
      .dims = DimsBehindScope(item->unpacked_dims, scope, outer.arena),
      .outer_item = item};
}

static std::vector<ModuleItem*> UnitItemsSearched(const OuterScope& outer) {
  if (outer.reference == nullptr) return {};
  return UnitItemsBefore(outer.unit, outer.reference->range.start);
}

static std::optional<DeclaredValue> PackageValue(const PackageDecl& pkg,
                                                 std::string_view name,
                                                 const OuterScope& outer) {
  return ScopeValue(ScopeOfPackage(pkg, *outer.unit, outer.constants), name,
                    outer);
}

static std::optional<DeclaredValue> UnitValue(std::string_view name,
                                              const OuterScope& outer) {
  const std::vector<ModuleItem*> kItems = UnitItemsSearched(outer);
  return ScopeValue({.unit = *outer.unit,
                     .package = nullptr,
                     .items = kItems,
                     .constants = outer.constants},
                    name, outer);
}

std::optional<DeclaredValue> ScopedValue(std::string_view prefix,
                                         std::string_view name,
                                         const OuterScope& outer) {
  if (prefix == "$unit") return UnitValue(name, outer);
  const PackageDecl* pkg = PackageNamed(*outer.unit, prefix);
  if (pkg == nullptr) return std::nullopt;
  if (std::optional<DeclaredValue> own = PackageValue(*pkg, name, outer))
    return own;
  ProvidedNames provided;
  PopulatePackageProvidedNames(outer.unit, prefix, provided);
  const auto kExported = provided.find(name);
  if (kExported == provided.end() || kExported->second == prefix)
    return std::nullopt;
  return ScopedValue(kExported->second, name, outer);
}

static std::optional<DeclaredValue> ValueImportedAs(
    const ImportItem& wanted, std::span<ModuleItem* const> items,
    const OuterScope& outer) {
  for (const ModuleItem* item : items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& import = item->import_item;
    if (import.is_wildcard != wanted.is_wildcard) continue;
    if (!import.is_wildcard && import.item_name != wanted.item_name) continue;
    if (std::optional<DeclaredValue> value =
            ScopedValue(import.package_name, wanted.item_name, outer)) {
      return value;
    }
  }
  return std::nullopt;
}

std::optional<DeclaredValue> ImportedValue(std::span<ModuleItem* const> items,
                                           std::string_view name,
                                           const OuterScope& outer) {
  ImportItem wanted;
  wanted.item_name = name;
  std::optional<DeclaredValue> value = ValueImportedAs(wanted, items, outer);
  if (value) return value;
  wanted.is_wildcard = true;
  return ValueImportedAs(wanted, items, outer);
}

std::optional<DeclaredValue> OuterValue(const RtlirModule& mod,
                                        std::string_view name,
                                        const OuterScope& outer) {
  for (const RtlirImport* place : PlacesOutside(name, mod)) {
    const std::string_view kScope =
        place == nullptr ? "$unit" : place->package_name;
    if (std::optional<DeclaredValue> value = ScopedValue(kScope, name, outer)) {
      return value;
    }
  }
  return std::nullopt;
}

}  // namespace delta
