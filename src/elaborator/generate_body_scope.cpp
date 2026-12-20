#include "elaborator/generate_body_scope.h"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/nearest_declaration.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static std::vector<const ModuleItem*> g_unbuilt;

namespace {

struct UnbuiltDeclaration {
  const ModuleItem* item = nullptr;
  std::size_t at = 0;
};

UnbuiltDeclaration UnbuiltNamed(std::string_view name, std::size_t end) {
  for (std::size_t at = end; at > 0; --at) {
    const ModuleItem* item = g_unbuilt[at - 1];
    if (item->name == name) return {.item = item, .at = at - 1};
  }
  return {};
}

const DataType* TypeImportedInto(std::string_view name, std::size_t end) {
  for (std::size_t at = end; at > 0; --at) {
    const ModuleItem& item = *g_unbuilt[at - 1];
    if (item.kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& import = item.import_item;
    if (!import.is_wildcard && import.item_name != name) continue;
    std::string key(import.package_name);
    key += "::";
    key += name;
    auto type = RegisteredTypedefsOrNone().find(key);
    if (type != RegisteredTypedefsOrNone().end()) return &type->second;
  }
  return nullptr;
}

DataTypeKind KindOfType(const DataType& type, std::size_t end);

DataTypeKind KindOfUnbuilt(const UnbuiltDeclaration& declaration) {
  const ModuleItem& item = *declaration.item;
  if (!item.unpacked_dims.empty()) return DataTypeKind::kImplicit;
  return KindOfType(item.kind == ModuleItemKind::kTypedef ? item.typedef_type
                                                          : item.data_type,
                    declaration.at);
}

DataTypeKind KindOfBuilt(std::string_view name) {
  const NearestDeclaration kNamed = RegisteredDeclarationNamed(name);
  const RtlirVariable* var = kNamed.variable;
  if (var != nullptr && var->num_unpacked_dims == 0 &&
      !var->enum_type_name.empty())
    return DataTypeKind::kEnum;
  const DataType* type =
      NamesAValue(kNamed) ? nullptr : RegisteredTypedef(name);
  return type == nullptr ? DataTypeKind::kImplicit
                         : ResolvedTypeKind(*type, RegisteredTypedefsOrNone());
}

DataTypeKind KindNamed(std::string_view name, std::size_t end) {
  const UnbuiltDeclaration kOwn = UnbuiltNamed(name, end);
  if (kOwn.item != nullptr) return KindOfUnbuilt(kOwn);
  if (const DataType* imported = TypeImportedInto(name, end))
    return ResolvedTypeKind(*imported, RegisteredTypedefsOrNone());
  return KindOfBuilt(name);
}

DataTypeKind KindOfType(const DataType& type, std::size_t end) {
  if (const Expr* operand = type.type_ref_expr)
    return operand->kind == ExprKind::kIdentifier
               ? KindNamed(operand->text, end)
               : DataTypeKind::kImplicit;
  if (type.kind == DataTypeKind::kNamed && type.scope_name.empty())
    return KindNamed(type.type_name, end);
  return ResolvedTypeKind(type, RegisteredTypedefsOrNone());
}

bool EnumMethodIsConstant(std::string_view method, std::size_t args) {
  return args == 0 &&
         (method == "num" || method == "first" || method == "last");
}

bool StringMethodIsConstant(std::string_view method, std::size_t args) {
  return method == "len" ? args == 0 : method == "getc" && args == 1;
}

GenBlockPrefixes BlocksAround(const std::vector<ModuleItem*>& items,
                              const RtlirModule& mod) {
  auto instance = mod.instantiated_gen_bodies.find(&items);
  return instance == mod.instantiated_gen_bodies.end() ? RegisteredGenPrefixes()
                                                       : instance->second;
}

}  // namespace

GenerateBodyScope::GenerateBodyScope(const std::vector<ModuleItem*>& items,
                                     const RtlirModule& mod)
    : built_(mod.instantiated_gen_bodies.contains(&items)),
      blocks_(BlocksAround(items, mod)),
      enclosing_(g_unbuilt.size()) {}

GenerateBodyScope::~GenerateBodyScope() { g_unbuilt.resize(enclosing_); }

void GenerateBodyScope::Declare(const ModuleItem& item) {
  if (!built_) g_unbuilt.push_back(&item);
}

std::optional<bool> UnbuiltMethodIsConstant(const Expr& call) {
  const Expr& member = *BuiltinMethodMember(&call);
  const Expr* object = member.lhs;
  if (object == nullptr || object->kind != ExprKind::kIdentifier ||
      !object->scope_prefix.empty())
    return std::nullopt;
  const UnbuiltDeclaration kObject =
      UnbuiltNamed(object->text, g_unbuilt.size());
  if (kObject.item == nullptr) return std::nullopt;
  const std::string_view kMethod = member.rhs->text;
  const DataTypeKind kKind = KindOfUnbuilt(kObject);
  if (kKind == DataTypeKind::kEnum)
    return kObject.item->kind != ModuleItemKind::kTypedef &&
           EnumMethodIsConstant(kMethod, call.args.size());
  return kKind == DataTypeKind::kString &&
         kObject.item->kind == ModuleItemKind::kParamDecl &&
         StringMethodIsConstant(kMethod, call.args.size());
}

}  // namespace delta
