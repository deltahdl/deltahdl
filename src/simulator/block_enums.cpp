#include "simulator/block_enums.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"

namespace delta {
namespace {

std::string BlockEnumKey(const ModuleItem* td, std::string_view path) {
  return std::format("$block::{}{}{}@{:x}", td->name, path.empty() ? "" : ".",
                     path, reinterpret_cast<std::uintptr_t>(td));
}

std::string BlockVarEnumKey(const Stmt* s) {
  return std::format("$block::@{:x}", reinterpret_cast<std::uintptr_t>(s));
}

const ModuleItem* BlockTypedefOf(const Stmt* s) {
  if (s == nullptr || s->kind != StmtKind::kBlockItemDecl) return nullptr;
  const ModuleItem* td = s->decl_item;
  if (td->kind != ModuleItemKind::kTypedef) return nullptr;
  return td;
}

const ModuleItem* BlockTypeParamOf(const Stmt* s) {
  if (s == nullptr || s->kind != StmtKind::kVarDecl || !s->var_is_param)
    return nullptr;
  const ModuleItem* param = s->decl_item;
  if (param->data_type.kind != DataTypeKind::kVoid) return nullptr;
  return param;
}

const ImportItem* BlockImportOf(const Stmt* s) {
  if (s == nullptr || s->kind != StmtKind::kBlockItemDecl) return nullptr;
  const ModuleItem* item = s->decl_item;
  return item->kind == ModuleItemKind::kImportDecl ? &item->import_item
                                                   : nullptr;
}

bool NamesThroughScope(const DataType& type) {
  return type.kind == DataTypeKind::kNamed && !type.scope_name.empty();
}

struct BlockTypeName {
  std::string_view key;
  const DataType* type = nullptr;
  const std::vector<Expr*>* unpacked_dims = nullptr;
  std::string_view array_key;
};

using BlockTypeNames = std::unordered_map<std::string_view, BlockTypeName>;
using ArrayTypeKeys = std::unordered_map<std::string_view, std::string_view>;
using ArrayKeyOf = std::function<std::string_view(std::string_view)>;

ArrayKeyOf AliasArrayKeys(const BlockTypeNames& aliases) {
  return [&aliases](std::string_view name) {
    auto it = aliases.find(name);
    return it == aliases.end() ? std::string_view() : it->second.array_key;
  };
}

ArrayKeyOf SeededArrayKeys(const ArrayTypeKeys& keys) {
  return [&keys](std::string_view name) {
    auto it = keys.find(name);
    return it == keys.end() ? std::string_view() : it->second;
  };
}

bool SameStep(const HierStep& a, const HierStep& b) {
  return a.name == b.name && a.index == b.index;
}

bool PathEncloses(const HierPath& outer, const HierPath& inner) {
  return outer.size() <= inner.size() &&
         std::equal(outer.begin(), outer.end(), inner.begin(), SameStep);
}

template <typename Declared>
size_t OwnPackedDimCount(const Declared& declared) {
  return declared.packed_dim_left == nullptr
             ? 0
             : 1 + declared.extra_packed_dims.size();
}

DataType TypeThroughName(const DataType& use, const BlockTypeName& name) {
  if (name.type != nullptr) return StackedOnNamedType(use, *name.type);
  DataType out = use;
  out.type_name = name.key;
  return out;
}

StructMember MemberThroughName(const StructMember& m,
                               const BlockTypeName& name) {
  StructMember out = m;
  out.nested_type = nullptr;
  out.resolved_width = 0;
  if (name.unpacked_dims != nullptr) {
    out.unpacked_dims.insert(out.unpacked_dims.end(),
                             name.unpacked_dims->begin(),
                             name.unpacked_dims->end());
  }
  if (name.type == nullptr) {
    out.type_name = name.key;
    return out;
  }
  DataType use;
  use.kind = DataTypeKind::kNamed;
  use.packed_dim_left = m.packed_dim_left;
  use.packed_dim_right = m.packed_dim_right;
  use.extra_packed_dims = m.extra_packed_dims;
  const DataType kStacked = StackedOnNamedType(use, *name.type);
  out.type_kind = kStacked.kind;
  out.type_name = kStacked.type_name;
  out.scope_name = kStacked.scope_name;
  out.is_signed = kStacked.is_signed;
  out.packed_dim_left = kStacked.packed_dim_left;
  out.packed_dim_right = kStacked.packed_dim_right;
  out.extra_packed_dims = kStacked.extra_packed_dims;
  return out;
}

struct BlockEnumWalk {
  const ScopeMap& scope;
  SimContext& ctx;
  Arena& arena;
  const std::vector<PackageDecl*>& packages;
  std::unordered_map<const ModuleItem*, std::string_view> array_keys;

  std::string_view RecordArrayTypedef(const ModuleItem* td,
                                      std::string_view base_key) {
    auto* key = arena.Create<std::string>(BlockEnumKey(td, {}));
    auto* declared = arena.Create<ModuleItem>(*td);
    if (base_key.empty()) {
      const DataType& type = td->typedef_type;
      ctx.RegisterTypeKind(*key, type.kind);
      ctx.RegisterTypeWidth(*key, EvalTypeWidth(type));
      ctx.RegisterTypeSigned(*key, IsSignedType(type, TypedefMap{}));
    } else {
      const size_t kSplit = base_key.find("::");
      declared->typedef_type.scope_name = base_key.substr(0, kSplit);
      declared->typedef_type.type_name = base_key.substr(kSplit + 2);
      ctx.RegisterTypeKind(*key, ctx.FindTypeKind(base_key));
      ctx.RegisterTypeWidth(*key, ctx.FindTypeWidth(base_key));
      ctx.RegisterTypeSigned(*key, ctx.FindTypeSigned(base_key));
    }
    ctx.RegisterTypeDeclaration(*key, declared);
    array_keys[td] = *key;
    return *key;
  }

  std::string_view ArrayTypedefKey(const ModuleItem* td,
                                   const ArrayKeyOf& key_of) {
    if (auto known = array_keys.find(td); known != array_keys.end())
      return known->second;
    const std::string_view kBase = BaseArrayKey(td->typedef_type, key_of);
    if (td->unpacked_dims.empty() && kBase.empty()) return {};
    return RecordArrayTypedef(td, kBase);
  }

  void SeedArrayTypedef(const ModuleItem* td, ArrayTypeKeys& keys) {
    keys.erase(td->name);
    const std::string_view kKey = ArrayTypedefKey(td, SeededArrayKeys(keys));
    if (!kKey.empty()) keys[td->name] = kKey;
  }

  std::optional<BlockTypeName> ImportedArrayName(std::string_view package,
                                                 std::string_view name) {
    auto* key = arena.Create<std::string>(std::format("{}::{}", package, name));
    auto* dims = arena.Create<std::vector<Expr*>>();
    const DataType* leaf = nullptr;
    std::string at = *key;
    for (const ModuleItem* item = ctx.FindTypedefItem(at); item != nullptr;
         item = ctx.FindTypedefItem(at)) {
      dims->insert(dims->end(), item->unpacked_dims.begin(),
                   item->unpacked_dims.end());
      leaf = &item->typedef_type;
      if (leaf->kind != DataTypeKind::kNamed) break;
      at = leaf->scope_name.empty()
               ? std::format("{}::{}", at.substr(0, at.find("::")),
                             leaf->type_name)
               : TypeChainKey(*leaf);
    }
    if (dims->empty()) return std::nullopt;
    return BlockTypeName{{}, leaf, dims, *key};
  }

  std::string_view BaseArrayKey(const DataType& type,
                                const ArrayKeyOf& key_of) {
    if (NamesThroughScope(type)) {
      std::optional<BlockTypeName> named =
          ImportedArrayName(type.scope_name, type.type_name);
      return named.has_value() ? named->array_key : std::string_view();
    }
    return type.kind == DataTypeKind::kNamed ? key_of(type.type_name)
                                             : std::string_view();
  }

  std::optional<BlockTypeName> NamedBase(const DataType& type,
                                         const BlockTypeNames& aliases) {
    if (NamesThroughScope(type))
      return ImportedArrayName(type.scope_name, type.type_name);
    auto it = type.kind == DataTypeKind::kNamed ? aliases.find(type.type_name)
                                                : aliases.end();
    if (it == aliases.end()) return std::nullopt;
    return it->second;
  }

  template <typename Fn>
  void ForEachImportedArray(const ImportItem& imp, const Fn& fn) {
    auto offer = [&](std::string_view name) {
      if (std::optional<BlockTypeName> named =
              ImportedArrayName(imp.package_name, name))
        fn(name, *named);
    };
    if (!imp.is_wildcard) {
      offer(imp.item_name);
      return;
    }
    for (const PackageDecl* pkg : packages) {
      if (pkg->name != imp.package_name) continue;
      for (const ModuleItem* item : pkg->items) {
        if (item->kind == ModuleItemKind::kTypedef) offer(item->name);
      }
    }
  }

  void SeedImport(const ImportItem& imp, BlockTypeNames& aliases,
                  const std::unordered_set<std::string_view>& declared) {
    ForEachImportedArray(
        imp, [&](std::string_view name, const BlockTypeName& named) {
          if (!imp.is_wildcard || !declared.contains(name))
            aliases[name] = named;
        });
  }

  ArrayTypeKeys GenBlockArrayKeys(const RtlirModule& mod,
                                  const HierPath& path) {
    ArrayTypeKeys keys;
    for (const RtlirGenBlockImport& imported : mod.gen_block_imports) {
      if (!PathEncloses(imported.gen_block_path, path)) continue;
      ForEachImportedArray(
          imported.item->import_item,
          [&keys](std::string_view name, const BlockTypeName& named) {
            keys[name] = named.array_key;
          });
    }
    for (const RtlirGenBlockTypedef& declared : mod.gen_block_typedefs) {
      if (PathEncloses(declared.gen_block_path, path))
        SeedArrayTypedef(declared.item, keys);
    }
    return keys;
  }

  void RecordArrayTypeName(const Expr* e, std::string_view name,
                           const ArrayKeyOf& key_of) {
    const std::string_view kKey = key_of(name);
    if (!kKey.empty()) ctx.RecordLocalArrayTypeKey(e, kKey);
  }

  void RecordArrayTypeNames(const Expr* e, const ArrayKeyOf& key_of) {
    if (e->kind == ExprKind::kCast) RecordArrayTypeName(e, e->text, key_of);
    for (const Expr* key : e->pattern_keys) {
      if (key->kind == ExprKind::kIdentifier && key->scope_prefix.empty())
        RecordArrayTypeName(key, key->text, key_of);
    }
  }

  void RecordArrayTypeNamesUnder(const Expr* e, const ArrayKeyOf& key_of) {
    auto record = [&](const Expr* sub) { RecordArrayTypeNames(sub, key_of); };
    ForEachExprUnder(e, record);
  }

  void RecordSeededNames(const Stmt* s, const ArrayKeyOf& key_of) {
    if (s == nullptr) return;
    ForEachChildExpr(
        s, [&](const Expr* e) { RecordArrayTypeNamesUnder(e, key_of); });
    ForEachChildStmt(s,
                     [&](Stmt* const& sub) { RecordSeededNames(sub, key_of); });
  }

  void RegisterTypedef(const ModuleItem* td, BlockTypeNames& aliases) {
    const EnumTypeVisitor kRegister = [&](std::string_view path,
                                          const DataType& t) {
      auto* key = arena.Create<std::string>(BlockEnumKey(td, path));
      if (ctx.FindEnumType(*key) == nullptr)
        Register(*key, t, TakesATypeDeclaredElsewhere(t));
      if (!path.empty()) return;
      aliases[td->name] = {*key, nullptr, nullptr, {}};
      ctx.RegisterTypeDeclaration(*key, td);
    };
    if (td->typedef_type.kind == DataTypeKind::kEnum) {
      kRegister({}, td->typedef_type);
    } else {
      ForEachEnumTypeOfItem(td, kRegister);
    }
  }

  const DataType* AggregateThroughNames(const DataType& type,
                                        const BlockTypeNames& aliases) {
    DataType* shaped = nullptr;
    for (size_t i = 0; i < type.struct_members.size(); ++i) {
      const StructMember& m = type.struct_members[i];
      if (m.type_kind != DataTypeKind::kNamed || !m.scope_name.empty())
        continue;
      auto it = aliases.find(m.type_name);
      if (it == aliases.end()) continue;
      if (shaped == nullptr) shaped = arena.Create<DataType>(type);
      StructMember& through = shaped->struct_members[i];
      through = MemberThroughName(m, it->second);
      if (auto depth = SignedDepthUnder(OwnPackedDimCount(m), it->second))
        ctx.SignedMemberParts()[&through] = *depth + 1;
    }
    return shaped != nullptr ? shaped : &type;
  }

  void RegisterAggregateTypedef(const ModuleItem* td, BlockTypeNames& aliases) {
    const DataType& written = td->typedef_type;
    if ((written.kind != DataTypeKind::kStruct &&
         written.kind != DataTypeKind::kUnion) ||
        !td->unpacked_dims.empty()) {
      return;
    }
    auto* key = arena.Create<std::string>(BlockEnumKey(td, {}));
    if (ctx.FindStructType(*key) == nullptr) {
      const DataType* type = AggregateThroughNames(written, aliases);
      RegisterTypeLayout(*key, type, ctx, arena);
      const StructTypeInfo* info = ctx.FindStructType(*key);
      if (info == nullptr) return;
      ctx.RegisterTypeWidth(*key, info->total_width);
      ctx.RegisterTypeKind(*key, type->kind);
      ctx.RegisterTypeSigned(*key, IsSignedType(*type, TypedefMap{}));
    }
    aliases[td->name] = {*key, nullptr, nullptr, {}};
  }

  const std::vector<Expr*>* AliasUnpackedDims(const ModuleItem* td,
                                              const BlockTypeNames& aliases) {
    const std::optional<BlockTypeName> kBase =
        NamedBase(td->typedef_type, aliases);
    const std::vector<Expr*>* inner =
        kBase.has_value() ? kBase->unpacked_dims : nullptr;
    if (inner == nullptr)
      return td->unpacked_dims.empty() ? nullptr : &td->unpacked_dims;
    if (td->unpacked_dims.empty()) return inner;
    auto* dims = arena.Create<std::vector<Expr*>>(td->unpacked_dims);
    dims->insert(dims->end(), inner->begin(), inner->end());
    return dims;
  }

  bool ReshapeArguments(DataType& type, const BlockTypeNames& aliases) {
    bool reshaped = false;
    for (DataType& argument : type.type_params) {
      if (ReshapeArguments(argument, aliases)) reshaped = true;
      auto it = argument.scope_name.empty() ? aliases.find(argument.type_name)
                                            : aliases.end();
      if (it == aliases.end() || it->second.unpacked_dims != nullptr) continue;
      const std::string_view kParameter = argument.param_arg_name;
      argument = TypeThroughName(argument, it->second);
      argument.param_arg_name = kParameter;
      reshaped = true;
    }
    return reshaped;
  }

  void RegisterPlainType(const ModuleItem* item, BlockTypeNames& aliases) {
    const DataType& type = item->typedef_type;
    const std::optional<BlockTypeName> kBase = NamedBase(type, aliases);
    const DataType* stands_for = &type;
    if (kBase.has_value()) {
      stands_for = arena.Create<DataType>(TypeThroughName(type, *kBase));
      RecordSignedElements(type, *kBase, *stands_for);
    } else if (DataType own = type; ReshapeArguments(own, aliases)) {
      stands_for = arena.Create<DataType>(std::move(own));
    }
    aliases[item->name] = {{}, stands_for, nullptr, {}};
  }

  void Register(std::string_view key, const DataType& type, bool is_reference) {
    EnumTypeInfo info;
    info.type_name = key;
    info.is_reference = is_reference;
    info.width = EvalTypeWidth(EnumArrayElement(type));
    info.is_4state = Is4stateType(type, TypedefMap{});
    info.is_signed = IsSignedType(type, TypedefMap{});
    for (const RtlirEnumMember& m :
         FoldEnumMembers(type.enum_members, scope, arena)) {
      info.members.push_back(EnumMemberInfoOf(m, info.width, ctx, arena));
    }
    ctx.RegisterEnumType(key, info);
    ctx.RegisterTypeWidth(key, EvalTypeWidth(type));
    ctx.RegisterTypeKind(key, DataTypeKind::kEnum);
    ctx.RegisterTypeSigned(key, IsSignedType(type, TypedefMap{}));
  }

  void RegisterWrittenEnum(const DataType& type, bool declares_constants) {
    auto* key = arena.Create<std::string>(WrittenEnumKey(type));
    if (ctx.FindEnumType(*key) != nullptr) return;
    Register(*key, type,
             !declares_constants || TakesATypeDeclaredElsewhere(type));
  }

  void RegisterMemberEnums(const DataType& type) {
    ForEachEnumTypeIn(type, [&](std::string_view, const DataType& nested) {
      RegisterWrittenEnum(nested, true);
    });
  }

  void RegisterFormalEnums(const DataType& type) {
    if (type.kind == DataTypeKind::kEnum)
      return RegisterWrittenEnum(type, true);
    RegisterMemberEnums(type);
  }

  void RegisterInlineEnum(const Stmt* s) {
    auto* key = arena.Create<std::string>(BlockVarEnumKey(s));
    if (ctx.FindEnumType(*key) == nullptr) {
      Register(*key, s->var_decl_type,
               TakesATypeDeclaredElsewhere(s->var_decl_type));
      auto* item = arena.Create<ModuleItem>();
      item->kind = ModuleItemKind::kTypedef;
      item->name = *key;
      item->typedef_type = s->var_decl_type;
      ctx.RegisterTypeDeclaration(*key, item);
    }
    auto* shaped = arena.Create<Stmt>(*s);
    shaped->var_decl_type.kind = DataTypeKind::kNamed;
    shaped->var_decl_type.type_name = *key;
    shaped->var_decl_type.enum_members.clear();
    shaped->var_decl_type.packed_dim_left = nullptr;
    shaped->var_decl_type.packed_dim_right = nullptr;
    shaped->var_decl_type.extra_packed_dims.clear();
    shaped->var_decl_type.enum_array_dims.clear();
    ctx.ClassTypedefShapedDecls()[s] = shaped;
  }

  std::optional<size_t> SignedDepthUnder(size_t own_dims,
                                         const BlockTypeName& name) {
    if (name.type == nullptr || name.type->kind == DataTypeKind::kNamed)
      return std::nullopt;
    const auto& depths = ctx.SignedElementDepths();
    if (auto it = depths.find(name.type); it != depths.end())
      return it->second + own_dims;
    if (own_dims == 0 || !IsSignedType(*name.type, TypedefMap{}))
      return std::nullopt;
    return own_dims - 1;
  }

  void RecordSignedElements(const DataType& use, const BlockTypeName& name,
                            const DataType& shaped) {
    if (auto depth = SignedDepthUnder(OwnPackedDimCount(use), name))
      ctx.SignedElementDepths()[&shaped] = *depth;
  }

  void ReshapeDeclArguments(const Stmt* s, const BlockTypeNames& aliases) {
    DataType type = s->var_decl_type;
    if (!ReshapeArguments(type, aliases)) return;
    auto* shaped = arena.Create<Stmt>(*s);
    shaped->var_decl_type = std::move(type);
    ctx.ClassTypedefShapedDecls()[s] = shaped;
  }

  void ReshapeDecl(const Stmt* s, const BlockTypeNames& aliases) {
    const DataType& type = s->var_decl_type;
    if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty()) return;
    auto it = aliases.find(type.type_name);
    if (it == aliases.end()) return ReshapeDeclArguments(s, aliases);
    auto* shaped = arena.Create<Stmt>(*s);
    shaped->var_decl_type = TypeThroughName(type, it->second);
    RecordSignedElements(type, it->second, shaped->var_decl_type);
    if (it->second.unpacked_dims != nullptr) {
      shaped->var_unpacked_dims.insert(shaped->var_unpacked_dims.end(),
                                       it->second.unpacked_dims->begin(),
                                       it->second.unpacked_dims->end());
    }
    ctx.ClassTypedefShapedDecls()[s] = shaped;
  }

  void RecordTypeNameOperand(const Expr* e, const BlockTypeNames& aliases) {
    const Expr* operand = e->kind == ExprKind::kSystemCall &&
                                  e->callee == "$bits" && !e->args.empty()
                              ? e->args[0]
                              : nullptr;
    if (operand == nullptr || operand->kind != ExprKind::kIdentifier ||
        !operand->scope_prefix.empty()) {
      return;
    }
    auto it = aliases.find(operand->text);
    if (it == aliases.end()) return;
    DataType use;
    use.kind = DataTypeKind::kNamed;
    use.type_name = operand->text;
    auto* item = arena.Create<ModuleItem>();
    item->kind = ModuleItemKind::kTypedef;
    item->name = operand->text;
    item->typedef_type = TypeThroughName(use, it->second);
    if (it->second.unpacked_dims != nullptr)
      item->unpacked_dims = *it->second.unpacked_dims;
    ctx.BlockTypeNameOperands()[operand] = item;
  }

  void RecordTypeNameOperands(const Stmt* s, const BlockTypeNames& aliases) {
    const ArrayKeyOf kKeyOf = AliasArrayKeys(aliases);
    auto record = [&](const Expr* e) {
      RecordTypeNameOperand(e, aliases);
      RecordArrayTypeNames(e, kKeyOf);
    };
    ForEachChildExpr(s, [&](const Expr* e) { ForEachExprUnder(e, record); });
  }

  void DeclareTypedef(const ModuleItem* td, BlockTypeNames& aliases) {
    aliases.erase(td->name);
    RegisterTypedef(td, aliases);
    RegisterAggregateTypedef(td, aliases);
    if (!aliases.contains(td->name)) RegisterPlainType(td, aliases);
    aliases[td->name].unpacked_dims = AliasUnpackedDims(td, aliases);
    aliases[td->name].array_key = ArrayTypedefKey(td, AliasArrayKeys(aliases));
  }

  template <typename List>
  void WalkList(const List& stmts, BlockTypeNames aliases) {
    std::unordered_set<std::string_view> declared;
    for (const Stmt* s : stmts) {
      if (const ModuleItem* td = BlockTypedefOf(s)) {
        DeclareTypedef(td, aliases);
        declared.insert(td->name);
        continue;
      }
      if (const ModuleItem* param = BlockTypeParamOf(s)) {
        RegisterPlainType(param, aliases);
        declared.insert(param->name);
        continue;
      }
      if (const ImportItem* imp = BlockImportOf(s)) {
        SeedImport(*imp, aliases, declared);
        continue;
      }
      Walk(s, aliases);
      if (s != nullptr && s->kind == StmtKind::kVarDecl) {
        aliases.erase(s->var_name);
        declared.insert(s->var_name);
      }
    }
  }

  void WalkSubroutine(const ModuleItem& subroutine) {
    if (subroutine.return_type.kind == DataTypeKind::kEnum)
      RegisterWrittenEnum(subroutine.return_type, false);
    for (const FunctionArg& formal : subroutine.func_args)
      RegisterFormalEnums(formal.data_type);
    WalkList(subroutine.func_body_stmts, BlockTypeNames{});
  }

  void WalkMethods(const ClassDecl* cls) {
    ArrayTypeKeys keys;
    for (const ClassMember* m : cls->members) {
      if (m->kind == ClassMemberKind::kTypedef)
        SeedArrayTypedef(m->typedef_item, keys);
    }
    const ArrayKeyOf kKeyOf = SeededArrayKeys(keys);
    for (const ClassMember* m : cls->members) {
      if (m->kind == ClassMemberKind::kClassDecl) WalkMethods(m->nested_class);
      RecordArrayTypeNamesUnder(m->init_expr, kKeyOf);
      if (m->kind != ClassMemberKind::kMethod) continue;
      for (const Stmt* s : m->method->func_body_stmts)
        RecordSeededNames(s, kKeyOf);
      WalkSubroutine(*m->method);
    }
  }

  void WalkPackage(const PackageDecl& pkg) {
    for (const ModuleItem* item : pkg.items) {
      if (item->kind == ModuleItemKind::kClassDecl) {
        WalkMethods(item->class_decl);
      } else if (item->kind == ModuleItemKind::kFunctionDecl ||
                 item->kind == ModuleItemKind::kTaskDecl) {
        WalkSubroutine(*item);
      }
    }
  }

  void Walk(const Stmt* s, const BlockTypeNames& aliases) {
    if (s == nullptr) return;
    RecordTypeNameOperands(s, aliases);
    if (s->kind == StmtKind::kVarDecl &&
        s->var_decl_type.kind == DataTypeKind::kEnum) {
      RegisterInlineEnum(s);
    } else if (s->kind == StmtKind::kVarDecl) {
      RegisterMemberEnums(s->var_decl_type);
      ReshapeDecl(s, aliases);
    }
    if (s->kind == StmtKind::kBlock) return WalkList(s->stmts, aliases);
    if (s->kind == StmtKind::kFork) return WalkList(s->fork_stmts, aliases);
    ForEachChildStmt(s, [&](Stmt* const& sub) { Walk(sub, aliases); });
  }
};

ScopeMap BlockEnumScope(const RtlirModule* mod, const RtlirDesign* design) {
  ScopeMap scope;
  if (design != nullptr) scope = design->unit_constants;
  for (const auto& p : mod->params) {
    if (p.gen_block_prefix.empty()) scope[p.name] = p.resolved_value;
  }
  for (const auto& [kName, kMembers] : mod->enum_types) {
    for (const auto& m : kMembers) {
      if (!m.is_hidden) scope[m.name] = m.value;
    }
  }
  return scope;
}

}  // namespace

std::string WrittenEnumKey(const DataType& enumeration) {
  const SourceLoc& at = enumeration.decl_loc;
  return std::format("$written::@{}.{}.{}", at.file_id, at.line, at.column);
}

DataType StackedOnNamedType(const DataType& use, const DataType& named) {
  DataType out = named;
  out.is_const = use.is_const;
  if (use.packed_dim_left == nullptr) return out;
  std::vector<std::pair<Expr*, Expr*>> inner = use.extra_packed_dims;
  if (named.packed_dim_left != nullptr)
    inner.emplace_back(named.packed_dim_left, named.packed_dim_right);
  inner.insert(inner.end(), named.extra_packed_dims.begin(),
               named.extra_packed_dims.end());
  out.packed_dim_left = use.packed_dim_left;
  out.packed_dim_right = use.packed_dim_right;
  out.extra_packed_dims = std::move(inner);
  return out;
}

void RegisterBlockEnumTypes(const RtlirModule* mod, const RtlirDesign* design,
                            SimContext& ctx, Arena& arena) {
  ScopeMap scope = BlockEnumScope(mod, design);
  const std::vector<PackageDecl*> kNoPackages;
  BlockEnumWalk walk{scope,
                     ctx,
                     arena,
                     design != nullptr ? design->packages : kNoPackages,
                     {}};
  for (const auto& proc : mod->processes) {
    const ArrayTypeKeys kKeys =
        walk.GenBlockArrayKeys(*mod, proc.gen_block_path);
    walk.RecordSeededNames(proc.body, SeededArrayKeys(kKeys));
    walk.Walk(proc.body, {});
  }
  for (const RtlirVariable& var : mod->variables) {
    const ArrayTypeKeys kKeys =
        walk.GenBlockArrayKeys(*mod, var.gen_block_path);
    walk.RecordArrayTypeNamesUnder(var.init_expr, SeededArrayKeys(kKeys));
  }
  for (const RtlirParamDecl& param : mod->params) {
    if (param.decl_type != nullptr &&
        param.decl_type->kind == DataTypeKind::kEnum)
      walk.RegisterWrittenEnum(*param.decl_type, false);
  }
  for (const ModuleItem* func : mod->function_decls) {
    walk.WalkSubroutine(*func);
  }
  for (const ClassDecl* cls : mod->class_decls) walk.WalkMethods(cls);
}

void RegisterDesignBlockEnumTypes(const RtlirDesign& design, SimContext& ctx,
                                  Arena& arena) {
  BlockEnumWalk walk{design.unit_constants, ctx, arena, design.packages, {}};
  for (const ClassDecl* cls : design.cu_class_decls) walk.WalkMethods(cls);
  for (const ModuleItem* func : design.cu_function_decls) {
    walk.WalkSubroutine(*func);
  }
  for (const PackageDecl* pkg : design.packages) walk.WalkPackage(*pkg);
}

static void ForEachMemberOf(const EnumTypeInfo* info,
                            const EnumMemberVisitor& fn) {
  for (const EnumMemberInfo& m : info->members) fn(m, *info);
}

static void ForEachWrittenEnumMember(const DataType& declared, SimContext& ctx,
                                     const EnumMemberVisitor& fn) {
  ForEachEnumTypeIn(declared, [&](std::string_view, const DataType& type) {
    ForEachMemberOf(ctx.FindEnumType(WrittenEnumKey(type)), fn);
  });
}

void ForEachFormalEnumMember(const ModuleItem& subroutine, SimContext& ctx,
                             const EnumMemberVisitor& fn) {
  for (const FunctionArg& formal : subroutine.func_args)
    ForEachWrittenEnumMember(formal.data_type, ctx, fn);
}

void ForEachBlockEnumMember(const Stmt* stmt, SimContext& ctx,
                            const EnumMemberVisitor& fn) {
  if (stmt->kind == StmtKind::kVarDecl &&
      stmt->var_decl_type.kind == DataTypeKind::kEnum &&
      !TakesATypeDeclaredElsewhere(stmt->var_decl_type)) {
    ForEachMemberOf(ctx.FindEnumType(BlockVarEnumKey(stmt)), fn);
    return;
  }
  if (stmt->kind == StmtKind::kVarDecl) {
    ForEachWrittenEnumMember(stmt->var_decl_type, ctx, fn);
    return;
  }
  const ModuleItem* td = BlockTypedefOf(stmt);
  if (td == nullptr) return;
  ForEachEnumTypeOfItem(td, [&](std::string_view path, const DataType&) {
    ForEachMemberOf(ctx.FindEnumType(BlockEnumKey(td, path)), fn);
  });
}

}  // namespace delta
