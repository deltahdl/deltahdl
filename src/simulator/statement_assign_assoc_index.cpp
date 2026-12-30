#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <string_view>
#include <utility>

#include "common/arena.h"
#include "common/types.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/type_eval.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/declared_class_key.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

static bool NamesIndexTypedef(std::string_view name, const SimContext& ctx) {
  return ctx.FindTypeWidth(name) != 0 ||
         ctx.FindTypeKind(name) == DataTypeKind::kString;
}

static bool NamesIndexType(std::string_view key, const SimContext& ctx) {
  return NamesIndexTypedef(key, ctx) || ctx.FindClassType(key) != nullptr;
}

static std::string DeclaredTypedefKey(std::string_view name,
                                      const SimContext& ctx) {
  if (ctx.FindTypedefItem(name) != nullptr) return std::string(name);
  return std::string(ctx.FindImportedTypeName(name));
}

static std::string KeyBehindTypedef(std::string_view name,
                                    std::string_view rest,
                                    const SimContext& ctx) {
  const std::string kDeclared = DeclaredTypedefKey(name, ctx);
  const ModuleItem* item =
      kDeclared.empty() ? nullptr : ctx.FindTypedefItem(kDeclared);
  if (item == nullptr || item->typedef_type.kind != DataTypeKind::kNamed ||
      !item->typedef_type.type_params.empty()) {
    return {};
  }
  std::string bound = TypeChainKey(item->typedef_type);
  const std::size_t kCut = kDeclared.rfind("::");
  if (!item->typedef_type.scope_name.empty() || kCut == std::string::npos)
    return bound;
  std::string inner = kDeclared.substr(0, kCut + 2) + bound;
  const bool kDeclaredThere = ctx.FindClassType(inner) != nullptr ||
                              ctx.FindTypedefItem(inner) != nullptr ||
                              NamesIndexType(inner + std::string(rest), ctx);
  return kDeclaredThere ? inner : bound;
}

std::string IndexTypeKey(const Expr* dim, const SimContext& ctx) {
  std::string key = ScopedTypeKey(dim);
  for (std::size_t hop = 0; hop <= ctx.TypeDeclarationCount() && !key.empty() &&
                            !NamesIndexType(key, ctx);
       ++hop) {
    const std::size_t kCut = key.rfind("::");
    if (kCut == std::string::npos) return key;
    const std::string kBehind =
        KeyBehindTypedef(std::string_view(key).substr(0, kCut),
                         std::string_view(key).substr(kCut), ctx);
    if (kBehind.empty()) return key;
    std::string through = kBehind + key.substr(kCut);
    if (through == key) return key;
    key = std::move(through);
  }
  return key;
}

bool IsAssocIndexDim(const Expr* dim, SimContext& ctx) {
  if (!dim) return false;
  if (dim->kind == ExprKind::kTypeRef) return true;
  if (const std::string kKey = IndexTypeKey(dim, ctx); !kKey.empty()) {
    return NamesIndexType(kKey, ctx);
  }
  if (dim->kind != ExprKind::kIdentifier) return false;
  if (dim->text == "*") return true;
  if (TypeNameToDataType(dim->text).kind != DataTypeKind::kNamed) return true;
  if (ctx.FindClassType(dim->text) != nullptr) return true;
  return NamesIndexTypedef(dim->text, ctx);
}

bool IndexTypeIsString(const DataType& index_type, const SimContext& ctx) {
  if (index_type.kind == DataTypeKind::kString) return true;
  return index_type.kind == DataTypeKind::kNamed &&
         ctx.FindTypeKind(index_type.type_name) == DataTypeKind::kString;
}

AssocArraySpec AssocIndexSpecOfType(const DataType& index_type,
                                    bool elem_4state, SimContext& ctx) {
  AssocArraySpec spec;
  spec.is_4state = elem_4state;
  if (index_type.kind != DataTypeKind::kNamed) {
    if (uint32_t width = EvalTypeWidth(index_type); width != 0)
      spec.index_width = width;
    spec.is_index_signed = IsSignedType(index_type, {});
  } else if (ctx.FindClassType(index_type.type_name) != nullptr) {
    spec.index_width = 64;
    spec.index_class = DeclaredClassKey(index_type, ctx, ctx.GetArena());
  } else {
    spec.index_type_name = index_type.type_name;
    if (uint32_t named = ctx.FindTypeWidth(index_type.type_name); named != 0) {
      spec.index_width = named;
      spec.is_index_signed = ctx.FindTypeSigned(index_type.type_name);
    }
  }
  return spec;
}

DataType AssocIndexType(const Expr* dim, SimContext& ctx) {
  if (dim->kind == ExprKind::kTypeRef) return *dim->type_value;
  std::string key = IndexTypeKey(dim, ctx);
  if (key.empty()) return TypeNameToDataType(dim->text);
  DataType named;
  named.kind = DataTypeKind::kNamed;
  named.type_name = *ctx.GetArena().Create<std::string>(std::move(key));
  return named;
}

bool IsStringIndexDim(const Expr* dim, SimContext& ctx) {
  return IndexTypeIsString(AssocIndexType(dim, ctx), ctx);
}

AssocArraySpec AssocIndexSpec(const Expr* dim, bool elem_4state,
                              SimContext& ctx) {
  AssocArraySpec spec =
      AssocIndexSpecOfType(AssocIndexType(dim, ctx), elem_4state, ctx);
  spec.is_wildcard = dim->text == "*";
  if (dim->op == TokenKind::kKwUnsigned) spec.is_index_signed = false;
  if (dim->op == TokenKind::kKwSigned) spec.is_index_signed = true;
  if (!dim->elements.empty()) {
    uint32_t width = 1;
    for (const Expr* packed : dim->elements) {
      auto msb = static_cast<int64_t>(
          EvalExpr(packed->lhs, ctx, ctx.GetArena()).ToUint64());
      auto lsb = static_cast<int64_t>(
          EvalExpr(packed->rhs, ctx, ctx.GetArena()).ToUint64());
      width *= static_cast<uint32_t>(std::abs(msb - lsb) + 1);
    }
    spec.index_width = width;
  }
  return spec;
}

}  // namespace delta
