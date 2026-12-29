#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/assertion_walk.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_classes_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/iterator_scope.h"
#include "elaborator/scoped_array_shape.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/value_kind.h"
#include "parser/ast_class.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

static bool IsLiteralExpr(ExprKind kind) {
  return kind == ExprKind::kIntegerLiteral || kind == ExprKind::kRealLiteral ||
         kind == ExprKind::kTimeLiteral || kind == ExprKind::kStringLiteral ||
         kind == ExprKind::kUnbasedUnsizedLiteral;
}

struct IndexClassTable {
  std::unordered_map<std::string_view, const ClassDecl*> local;
  std::vector<ImportItem> imports;
};

struct RootDecl {
  const DataType* type = nullptr;
  const std::vector<Expr*>* dims = nullptr;
  std::string_view package;
};

using RootDecls = std::unordered_map<std::string_view, RootDecl>;

enum class IndexKind : std::uint8_t { kOther, kClass, kString, kIntegral };

struct AssocIndexCtx {
  const std::unordered_map<std::string_view, Elaborator::VarArrayInfo>&
      var_array_info;
  const std::unordered_map<std::string_view, const DataType*>& var_decl_types;
  const std::unordered_map<std::string_view, std::vector<Expr*>>& typedef_dims;
  const IndexClassTable& classes;
  const ValueScope& values;
  const CompilationUnit* unit;
  DiagEngine& diag;
  const BodyDeclScopes* locals;
  const RootDecls* roots;
};

static const BodyDeclScopes::Decl* LocalNamed(std::string_view name,
                                              const AssocIndexCtx& ctx) {
  return ctx.locals->Find(name);
}

static const ClassDecl* ImportedClass(std::string_view name,
                                      const AssocIndexCtx& ctx) {
  for (const ImportItem& imported : ctx.classes.imports) {
    if (!imported.is_wildcard && imported.item_name != name) continue;
    const ClassDecl* cls =
        FindClassInPackage(imported.package_name, name, ctx.unit);
    if (cls != nullptr) return cls;
  }
  return nullptr;
}

static const ClassDecl* ClassNamed(std::string_view name,
                                   const AssocIndexCtx& ctx) {
  auto it = ctx.classes.local.find(name);
  if (it != ctx.classes.local.end()) return it->second;
  if (const ClassDecl* cls = FindClassDecl(name, ctx.unit)) return cls;
  return ImportedClass(name, ctx);
}

static const ClassDecl* ClassOfNamedType(const DataType& written,
                                         const AssocIndexCtx& ctx) {
  const DataType& type = LastTypeInChain(written, ctx.values.typedefs);
  if (type.kind != DataTypeKind::kNamed) return nullptr;
  if (!type.scope_name.empty()) {
    return FindClassInPackage(type.scope_name, type.type_name, ctx.unit);
  }
  return ClassNamed(type.type_name, ctx);
}

static const ClassDecl* ClassOfTypeRef(const Expr& operand,
                                       const AssocIndexCtx& ctx) {
  DataType written;
  written.kind = DataTypeKind::kNamed;
  written.type_name = operand.text;
  auto declared = ctx.var_decl_types.find(operand.text);
  return ClassOfNamedType(
      declared != ctx.var_decl_types.end() ? *declared->second : written, ctx);
}

static const ClassDecl* ClassOfType(const DataType& written,
                                    const AssocIndexCtx& ctx) {
  if (written.type_ref_expr != nullptr) {
    return ClassOfTypeRef(*written.type_ref_expr, ctx);
  }
  return ClassOfNamedType(written, ctx);
}

static const ClassDecl* IndexClassOf(const Expr* dim,
                                     const AssocIndexCtx& ctx) {
  if (dim->kind == ExprKind::kMemberAccess) {
    return ClassOfType(TypeSpelledBy(dim), ctx);
  }
  if (dim->kind == ExprKind::kTypeRef)
    return ClassOfType(*dim->type_value, ctx);
  if (dim->kind != ExprKind::kIdentifier) return nullptr;
  DataType written;
  written.kind = DataTypeKind::kNamed;
  written.type_name = dim->text;
  return ClassOfType(written, ctx);
}

struct IndexDim {
  const Expr* dim = nullptr;
  std::string_view package;
};

static IndexDim TypedefIndexDim(const DataType& written,
                                const AssocIndexCtx& ctx) {
  const DataType* last = &LastTypeInChain(written, ctx.values.typedefs);
  for (const DataType* type = &written;;
       type = FindNamedType(*type, ctx.values.typedefs)) {
    auto dims = ctx.typedef_dims.find(TypeChainKey(*type));
    if (dims != ctx.typedef_dims.end()) {
      return {dims->second.front(), type->scope_name};
    }
    if (type == last) return {};
  }
}

static const ClassDecl* IndexClassIn(const IndexDim& index,
                                     const AssocIndexCtx& ctx) {
  const bool kNamesAPackageClass =
      !index.package.empty() && index.dim->kind == ExprKind::kIdentifier;
  if (kNamesAPackageClass) {
    const ClassDecl* cls =
        FindClassInPackage(index.package, index.dim->text, ctx.unit);
    if (cls != nullptr) return cls;
  }
  return IndexClassOf(index.dim, ctx);
}

static IndexDim DeclaredIndexDim(const DataType& type,
                                 const std::vector<Expr*>& dims,
                                 std::string_view package,
                                 const AssocIndexCtx& ctx) {
  if (!dims.empty()) return {dims.front(), package};
  return TypedefIndexDim(type, ctx);
}

static bool IsSameOrDerived(const ClassDecl* cls, const ClassDecl* base,
                            const CompilationUnit* unit) {
  for (; cls != nullptr; cls = FindBaseClass(cls, unit)) {
    if (cls == base) return true;
  }
  return false;
}

static bool IsIntegralIndexKeyword(std::string_view t) {
  return t == "int" || t == "integer" || t == "byte" || t == "shortint" ||
         t == "longint" || t == "bit" || t == "logic" || t == "reg" ||
         t == "time";
}

static IndexKind KindOfIndexType(const DataType& written,
                                 const AssocIndexCtx& ctx) {
  const DataType& type = LastTypeInChain(written, ctx.values.typedefs);
  if (type.kind == DataTypeKind::kString) return IndexKind::kString;
  return IsIntegralType(type.kind) ? IndexKind::kIntegral : IndexKind::kOther;
}

static IndexKind KindOfIndexDim(const IndexDim& index,
                                const AssocIndexCtx& ctx) {
  const Expr* dim = index.dim;
  if (dim->kind == ExprKind::kMemberAccess) {
    return KindOfIndexType(TypeSpelledBy(dim), ctx);
  }
  if (dim->kind == ExprKind::kTypeRef) {
    return KindOfIndexType(*dim->type_value, ctx);
  }
  if (dim->kind != ExprKind::kIdentifier) return IndexKind::kOther;
  if (dim->text == "string") return IndexKind::kString;
  if (IsIntegralIndexKeyword(dim->text)) return IndexKind::kIntegral;
  DataType named;
  named.kind = DataTypeKind::kNamed;
  named.type_name = dim->text;
  named.scope_name = index.package;
  const IndexKind kScoped = KindOfIndexType(named, ctx);
  if (kScoped != IndexKind::kOther || index.package.empty()) return kScoped;
  named.scope_name = {};
  return KindOfIndexType(named, ctx);
}

struct IndexedArray {
  std::string name;
  IndexKind kind = IndexKind::kOther;
  const ClassDecl* index_class = nullptr;
};

static std::optional<IndexedArray> IndexedBy(std::string_view name,
                                             const IndexDim& index,
                                             const AssocIndexCtx& ctx) {
  if (index.dim == nullptr) return std::nullopt;
  if (const ClassDecl* cls = IndexClassIn(index, ctx)) {
    return IndexedArray{std::string(name), IndexKind::kClass, cls};
  }
  const IndexKind kKind = KindOfIndexDim(index, ctx);
  if (kKind == IndexKind::kOther) return std::nullopt;
  return IndexedArray{std::string(name), kKind, nullptr};
}

static std::string RootKeyOf(const Expr* e) {
  if (e->kind == ExprKind::kIdentifier) return std::string(e->text);
  if (e->kind != ExprKind::kMemberAccess ||
      e->lhs->kind != ExprKind::kIdentifier) {
    return {};
  }
  return std::format("{}{}{}", e->lhs->text,
                     e->is_scope_resolution ? "::" : ".", e->rhs->text);
}

static const RootDecl* RootNamed(const Expr* e, const AssocIndexCtx& ctx) {
  auto it = ctx.roots->find(RootKeyOf(e));
  return it != ctx.roots->end() ? &it->second : nullptr;
}

static std::optional<IndexedArray> IndexedRoot(const Expr* base,
                                               const AssocIndexCtx& ctx) {
  const RootDecl* root = RootNamed(base, ctx);
  if (root == nullptr) return std::nullopt;
  const std::string_view kName =
      base->kind == ExprKind::kMemberAccess ? base->rhs->text : base->text;
  return IndexedBy(
      kName, DeclaredIndexDim(*root->type, *root->dims, root->package, ctx),
      ctx);
}

struct KeyDecl {
  const DataType* type = nullptr;
  bool is_array = false;
};

static KeyDecl KeyOf(const DataType& type, bool has_own_dims,
                     const AssocIndexCtx& ctx) {
  return KeyDecl{&type,
                 has_own_dims || TypedefIndexDim(type, ctx).dim != nullptr};
}

static std::optional<KeyDecl> DeclOfKey(const Expr* idx,
                                        const AssocIndexCtx& ctx) {
  if (idx->kind == ExprKind::kIdentifier) {
    if (const BodyDeclScopes::Decl* local = LocalNamed(idx->text, ctx)) {
      return KeyOf(*local->type, !local->unpacked_dims->empty(), ctx);
    }
    auto declared = ctx.var_decl_types.find(idx->text);
    if (declared != ctx.var_decl_types.end()) {
      return KeyOf(*declared->second, ctx.var_array_info.contains(idx->text),
                   ctx);
    }
    if (ctx.values.var_types.contains(idx->text)) return std::nullopt;
  }
  if (const RootDecl* root = RootNamed(idx, ctx)) {
    return KeyOf(*root->type, !root->dims->empty(), ctx);
  }
  return std::nullopt;
}

static bool IsIllegalKeyType(const DataType& declared,
                             const ClassDecl* index_class,
                             const AssocIndexCtx& ctx) {
  const DataType& type = LastTypeInChain(declared, ctx.values.typedefs);
  if (const ClassDecl* key = ClassOfType(type, ctx)) {
    return !IsSameOrDerived(key, index_class, ctx.unit);
  }
  if (type.kind != DataTypeKind::kNamed) return true;
  return ctx.values.class_names.count(type.type_name) > 0;
}

static bool IsIllegalClassIndex(const Expr* idx, const ClassDecl* index_class,
                                const AssocIndexCtx& ctx) {
  if (idx->kind == ExprKind::kIdentifier && idx->text == "null") return false;
  if (IsLiteralExpr(idx->kind)) return true;
  if (std::optional<KeyDecl> decl = DeclOfKey(idx, ctx)) {
    return decl->is_array || IsIllegalKeyType(*decl->type, index_class, ctx);
  }
  if (idx->kind == ExprKind::kIdentifier) {
    auto gt = ctx.values.var_types.find(idx->text);
    return gt != ctx.values.var_types.end() &&
           gt->second != DataTypeKind::kNamed;
  }
  ValueKind kind = KindOfValue(idx, ctx.values);
  return kind == ValueKind::kIntegral || kind == ValueKind::kReal ||
         kind == ValueKind::kString;
}

static bool IsNonStringKeyType(const DataType& declared,
                               const AssocIndexCtx& ctx) {
  const DataType& type = LastTypeInChain(declared, ctx.values.typedefs);
  if (type.kind == DataTypeKind::kString) return false;
  if (type.kind != DataTypeKind::kNamed) return true;
  return ClassOfType(type, ctx) != nullptr ||
         ctx.values.class_names.count(type.type_name) > 0;
}

static bool IsIllegalStringIndex(const Expr* idx, const AssocIndexCtx& ctx) {
  if (idx->kind == ExprKind::kStringLiteral) return false;
  if (IsLiteralExpr(idx->kind)) return true;
  if (std::optional<KeyDecl> decl = DeclOfKey(idx, ctx)) {
    return decl->is_array || IsNonStringKeyType(*decl->type, ctx);
  }
  if (idx->kind == ExprKind::kIdentifier) {
    auto vt = ctx.values.var_types.find(idx->text);
    return vt != ctx.values.var_types.end() &&
           (vt->second != DataTypeKind::kString ||
            ctx.var_array_info.contains(idx->text));
  }
  ValueKind kind = KindOfValue(idx, ctx.values);
  return kind == ValueKind::kIntegral || kind == ValueKind::kReal ||
         kind == ValueKind::kOther;
}

static bool IsRealIndex(const Expr* idx, const AssocIndexCtx& ctx) {
  if (std::optional<KeyDecl> decl = DeclOfKey(idx, ctx)) {
    return IsRealType(LastTypeInChain(*decl->type, ctx.values.typedefs).kind);
  }
  auto array = idx->kind == ExprKind::kIdentifier
                   ? ctx.var_array_info.find(idx->text)
                   : ctx.var_array_info.end();
  if (array != ctx.var_array_info.end()) {
    return IsRealType(array->second.elem_type);
  }
  return IsNonintegralIndex(idx, ctx.values);
}

static const Expr* RootIdentifier(const Expr* e) {
  while ((e->kind == ExprKind::kMemberAccess && !e->is_scope_resolution) ||
         e->kind == ExprKind::kSelect) {
    e = e->kind == ExprKind::kSelect ? e->base : e->lhs;
  }
  return e->kind == ExprKind::kIdentifier ? e : nullptr;
}

static const StructMember* MemberSelectedBy(const Expr* base,
                                            const AssocIndexCtx& ctx) {
  const Expr* root = RootIdentifier(base);
  const BodyDeclScopes::Decl* local =
      root != nullptr ? LocalNamed(root->text, ctx) : nullptr;
  if (local == nullptr) return SelectedStructMember(base, ctx.values);
  const std::unordered_map<std::string_view, DataTypeKind> kNoKinds;
  const std::unordered_map<std::string_view, std::string_view> kNoNames;
  const std::unordered_map<std::string_view, const DataType*> kRoot{
      {local->name, local->type}};
  const ValueScope kLocalValues{kNoKinds,
                                kNoNames,
                                ctx.values.arrays,
                                ctx.values.functions,
                                ctx.values.typedefs,
                                ctx.values.class_names,
                                &kRoot};
  return SelectedStructMember(base, kLocalValues);
}

static std::optional<IndexedArray> IndexedMember(const Expr* base,
                                                 const AssocIndexCtx& ctx) {
  const StructMember* m = MemberSelectedBy(base, ctx);
  if (m == nullptr) return std::nullopt;
  DataType written;
  written.kind = m->type_kind;
  written.type_name = m->type_name;
  written.scope_name = m->scope_name;
  return IndexedBy(m->name,
                   DeclaredIndexDim(written, m->unpacked_dims, {}, ctx), ctx);
}

static std::optional<IndexedArray> IndexedName(const Expr* base,
                                               const AssocIndexCtx& ctx) {
  const std::string_view kName = base->text;
  if (const BodyDeclScopes::Decl* local = LocalNamed(kName, ctx)) {
    return IndexedBy(
        kName, DeclaredIndexDim(*local->type, *local->unpacked_dims, {}, ctx),
        ctx);
  }
  auto it = ctx.var_array_info.find(kName);
  if (it != ctx.var_array_info.end()) {
    if (!it->second.is_assoc) return std::nullopt;
    return IndexedBy(kName, {it->second.assoc_index_dim, {}}, ctx);
  }
  auto declared = ctx.var_decl_types.find(kName);
  if (declared != ctx.var_decl_types.end()) {
    return IndexedBy(kName, TypedefIndexDim(*declared->second, ctx), ctx);
  }
  if (ctx.values.var_types.contains(kName)) return std::nullopt;
  return IndexedRoot(base, ctx);
}

static std::optional<IndexedArray> IndexedBase(const Expr* base,
                                               const AssocIndexCtx& ctx) {
  if (base->kind == ExprKind::kMemberAccess) {
    std::optional<IndexedArray> root = IndexedRoot(base, ctx);
    return root ? root : IndexedMember(base, ctx);
  }
  if (base->kind != ExprKind::kIdentifier) return std::nullopt;
  return IndexedName(base, ctx);
}

static void ReportIllegalIndex(const Expr* e, const IndexedArray& array,
                               const AssocIndexCtx& ctx) {
  if (array.kind == IndexKind::kClass) {
    if (!IsIllegalClassIndex(e->index, array.index_class, ctx)) return;
    ctx.diag.Error(
        e->range.start,
        std::format("class-indexed associative array '{}' shall be "
                    "indexed by an object of class '{}' or a derived class",
                    array.name, array.index_class->name),
        Subclause("7.8.3"));
  } else if (array.kind == IndexKind::kString) {
    if (!IsIllegalStringIndex(e->index, ctx)) return;
    ctx.diag.Error(e->range.start,
                   std::format("string-indexed associative array '{}' shall "
                               "be indexed by a string or string literal",
                               array.name),
                   Subclause("7.8.2"));
  } else if (IsRealIndex(e->index, ctx)) {
    ctx.diag.Error(e->index->range.start,
                   std::format("real or shortreal index is not allowed on "
                               "integral-indexed associative array '{}'",
                               array.name),
                   Subclause("7.8.4"));
  }
}

static void CheckAssocIndexSelectNode(const Expr* e, const AssocIndexCtx& ctx) {
  if (e->kind != ExprKind::kSelect || e->base == nullptr) return;
  std::optional<IndexedArray> array = IndexedBase(e->base, ctx);
  if (!array || (array->kind != IndexKind::kClass && IsSliceSelect(e))) return;
  ReportIllegalIndex(e, *array, ctx);
}

template <typename Names>
static Names WithoutPathsFrom(const Names& names, std::string_view root) {
  Names others = names;
  std::erase_if(others, [root](const auto& entry) {
    return entry.first.substr(0, entry.first.find('.')) == root;
  });
  return others;
}

static void CheckAssocIndexSelectExpr(const Expr* e, const AssocIndexCtx& ctx);

static void CheckWithExprForAssocIndexSelect(const Expr& host,
                                             const AssocIndexCtx& ctx) {
  const std::string_view kIterator = NameGiven(host, 0, "item");
  const auto kArrays = WithoutIterator(ctx.var_array_info, host);
  const auto kDeclared = WithoutIterator(ctx.var_decl_types, host);
  const auto kKinds = WithoutIterator(ctx.values.var_types, host);
  const auto kTypeNames = WithoutIterator(ctx.values.var_named_types, host);
  const auto kRootTypes = WithoutPathsFrom(*ctx.values.root_types, kIterator);
  const RootDecls kRoots = WithoutPathsFrom(*ctx.roots, kIterator);
  const BodyDeclScopes kLocals = ctx.locals->Without(kIterator);
  const ValueScope kValues{kKinds,
                           kTypeNames,
                           kArrays,
                           ctx.values.functions,
                           ctx.values.typedefs,
                           ctx.values.class_names,
                           &kRootTypes};
  CheckAssocIndexSelectExpr(
      host.with_expr,
      AssocIndexCtx{kArrays, kDeclared, ctx.typedef_dims, ctx.classes, kValues,
                    ctx.unit, ctx.diag, &kLocals, &kRoots});
}

static void CheckAssocIndexSelectExpr(const Expr* e, const AssocIndexCtx& ctx) {
  if (e == nullptr) return;
  CheckAssocIndexSelectNode(e, ctx);
  if (e->kind == ExprKind::kMemberAccess) {
    CheckAssocIndexSelectExpr(e->lhs, ctx);
  } else {
    ForEachExprChild(e, [&](const Expr* child) {
      if (child != e->with_expr) CheckAssocIndexSelectExpr(child, ctx);
    });
  }
  if (e->with_expr != nullptr) CheckWithExprForAssocIndexSelect(*e, ctx);
}

static void CheckStmtExprsForAssocIndexSelect(const Stmt* s,
                                              const AssocIndexCtx& ctx) {
  auto check = [&ctx](const Expr* e) { CheckAssocIndexSelectExpr(e, ctx); };
  ForEachChildExpr(s, check);
  check(s->assert_disable_iff);
  ForEachTreeExpr(s->assert_property, check);
  if (s->assert_sequence != nullptr)
    ForEachBodyExpr(s->assert_sequence->seq_linear, check);
}

static void WalkProceduralRootsForAssocIndexSelect(
    const std::vector<ModuleItem*>& items, const AssocIndexCtx& ctx) {
  std::vector<ProceduralRoot> roots;
  CollectProceduralRoots(items, roots);
  for (std::size_t i = 0; i < roots.size();) {
    const ModuleItem* owner = roots[i].item;
    BodyDeclScopes scopes(false);
    for (const FunctionArg& arg : owner->func_args) scopes.DeclareFormal(arg);
    AssocIndexCtx in_body = ctx;
    in_body.locals = &scopes;
    for (; i < roots.size() && roots[i].item == owner; ++i) {
      scopes.Walk(roots[i].body, [&in_body](const Stmt* s) {
        CheckStmtExprsForAssocIndexSelect(s, in_body);
      });
    }
  }
}

static void CheckStmtTreeForAssocIndexSelect(const Stmt* s,
                                             const AssocIndexCtx& ctx) {
  if (s == nullptr) return;
  CheckStmtExprsForAssocIndexSelect(s, ctx);
  ForEachChildStmt(s, [&ctx](const Stmt* sub) {
    CheckStmtTreeForAssocIndexSelect(sub, ctx);
  });
}

static void CheckCovergroupForAssocIndexSelect(const CovergroupDecl* group,
                                               const AssocIndexCtx& ctx) {
  if (group == nullptr) return;
  for (const CoverageSpecOrOption& spec : group->items) {
    if (spec.cover_point == nullptr) continue;
    CheckAssocIndexSelectExpr(spec.cover_point->expr, ctx);
    CheckAssocIndexSelectExpr(spec.cover_point->iff, ctx);
  }
}

static bool IsAssertionItemKind(ModuleItemKind kind) {
  return kind == ModuleItemKind::kAssertProperty ||
         kind == ModuleItemKind::kAssumeProperty ||
         kind == ModuleItemKind::kCoverProperty ||
         kind == ModuleItemKind::kCoverSequence ||
         kind == ModuleItemKind::kRestrictProperty;
}

static void CheckAssertionItemForAssocIndexSelect(const ModuleItem* item,
                                                  const AssocIndexCtx& ctx) {
  if (IsAssertionItemKind(item->kind))
    CheckStmtTreeForAssocIndexSelect(item->body, ctx);
  auto check = [&ctx](const Expr* e) { CheckAssocIndexSelectExpr(e, ctx); };
  ForEachTreeExpr(item->prop_body_tree, check);
  check(item->prop_disable_iff);
  ForEachBodyExpr(item->seq_linear, check);
  CheckCovergroupForAssocIndexSelect(item->covergroup, ctx);
}

static void CheckItemExprsForAssocIndexSelect(
    const std::vector<ModuleItem*>& items, const AssocIndexCtx& ctx) {
  for (const ModuleItem* top : items) {
    ForEachItemAndGenerateDescendant(top, [&ctx](const ModuleItem* item) {
      CheckAssocIndexSelectExpr(item->init_expr, ctx);
      CheckAssocIndexSelectExpr(item->assign_lhs, ctx);
      CheckAssocIndexSelectExpr(item->assign_rhs, ctx);
      CheckAssertionItemForAssocIndexSelect(item, ctx);
    });
  }
}

struct RootTypes {
  std::deque<std::string> keys;
  std::deque<DataType> scoped;
  std::unordered_map<std::string_view, const DataType*> types;
  RootDecls decls;
};

static void AddRoot(RootTypes& roots, std::string key, const RootDecl& decl) {
  roots.keys.push_back(std::move(key));
  roots.types.try_emplace(roots.keys.back(), decl.type);
  roots.decls.try_emplace(roots.keys.back(), decl);
}

static const DataType* KeepScoped(RootTypes& roots, DataType type) {
  roots.scoped.push_back(std::move(type));
  return &roots.scoped.back();
}

static void AddInPlaceRoots(const ModuleDecl* decl, RootTypes& roots) {
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kVarDecl && item->unpacked_dims.empty() &&
        !item->data_type.struct_members.empty()) {
      AddRoot(roots, std::string(item->name),
              {&item->data_type, &item->unpacked_dims, {}});
    }
  }
}

static bool IsImported(std::string_view package, std::string_view name,
                       const std::vector<ImportItem>& imports) {
  return std::ranges::any_of(imports, [&](const ImportItem& imported) {
    return imported.package_name == package &&
           (imported.is_wildcard || imported.item_name == name);
  });
}

static void AddPackageRoots(const CompilationUnit* unit,
                            const std::vector<ImportItem>& imports,
                            RootTypes& roots) {
  for (const auto* pkg : unit->packages) {
    for (const auto* item : pkg->items) {
      if (item->kind != ModuleItemKind::kVarDecl) continue;
      const DataType* type =
          KeepScoped(roots, InPackageScope(item->data_type, *pkg));
      const RootDecl kDecl{type, &item->unpacked_dims, pkg->name};
      AddRoot(roots, std::format("{}::{}", pkg->name, item->name), kDecl);
      if (IsImported(pkg->name, item->name, imports)) {
        AddRoot(roots, std::string(item->name), kDecl);
      }
    }
  }
}

static void AddVarRoots(const std::vector<ModuleItem*>& items,
                        std::string_view prefix, RootTypes& roots) {
  for (const auto* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl) {
      AddRoot(roots, std::format("{}.{}", prefix, item->name),
              {&item->data_type, &item->unpacked_dims, {}});
    }
  }
}

static const ModuleDecl* ModuleNamed(std::string_view name,
                                     const CompilationUnit* unit) {
  for (const auto* mod : unit->modules) {
    if (mod->name == name) return mod;
  }
  return nullptr;
}

static bool Instantiates(const ModuleDecl* mod, std::string_view name) {
  return std::ranges::any_of(mod->items, [&](const ModuleItem* item) {
    return item->kind == ModuleItemKind::kModuleInst &&
           item->inst_module == name;
  });
}

static void AddHierarchicalRoots(const ModuleDecl* decl,
                                 const CompilationUnit* unit,
                                 RootTypes& roots) {
  for (const auto* item : decl->items) {
    if (item->kind != ModuleItemKind::kModuleInst) continue;
    if (const ModuleDecl* child = ModuleNamed(item->inst_module, unit)) {
      AddVarRoots(child->items, item->inst_name, roots);
    }
  }
  for (const auto* mod : unit->modules) {
    if (mod == decl || Instantiates(mod, decl->name)) {
      AddVarRoots(mod->items, mod->name, roots);
    }
  }
}

static const PackageDecl* PackageDeclaring(const ClassDecl* cls,
                                           const CompilationUnit* unit) {
  for (const auto* pkg : unit->packages) {
    for (const auto* item : pkg->items) {
      if (item->class_decl == cls) return pkg;
    }
  }
  return nullptr;
}

static void AddPropertyRoots(std::string_view handle, const ClassDecl* cls,
                             const CompilationUnit* unit, RootTypes& roots) {
  for (; cls != nullptr; cls = FindBaseClass(cls, unit)) {
    const PackageDecl* pkg = PackageDeclaring(cls, unit);
    for (const auto* m : cls->members) {
      if (m->kind != ClassMemberKind::kProperty) continue;
      const DataType* type =
          pkg != nullptr ? KeepScoped(roots, InPackageScope(m->data_type, *pkg))
                         : &m->data_type;
      AddRoot(roots, std::format("{}.{}", handle, m->name),
              {type, &m->unpacked_dims,
               pkg != nullptr ? pkg->name : std::string_view{}});
    }
  }
}

static void AddHandleRoots(const ModuleDecl* decl, const AssocIndexCtx& ctx,
                           RootTypes& roots) {
  for (const auto& [kName, kType] : ctx.var_decl_types) {
    if (const ClassDecl* cls = ClassOfType(*kType, ctx)) {
      AddPropertyRoots(kName, cls, ctx.unit, roots);
    }
  }
  AddHierarchicalRoots(decl, ctx.unit, roots);
  AddPackageRoots(ctx.unit, ctx.classes.imports, roots);
}

static std::unordered_map<std::string_view, const DataType*>
CollectNamedVarTypes(const ModuleDecl* decl) {
  std::unordered_map<std::string_view, const DataType*> types;
  for (const auto* item : decl->items) {
    if (item->kind == ModuleItemKind::kVarDecl &&
        (item->data_type.kind == DataTypeKind::kNamed ||
         item->data_type.type_ref_expr != nullptr)) {
      types[item->name] = &item->data_type;
    }
  }
  return types;
}

static void CollectImports(const std::vector<ModuleItem*>& items,
                           std::vector<ImportItem>& imports) {
  for (const auto* item : items) {
    if (item->kind == ModuleItemKind::kImportDecl) {
      imports.push_back(item->import_item);
    }
  }
}

static IndexClassTable CollectIndexClassTable(
    const std::vector<ModuleItem*>& items, const CompilationUnit* unit) {
  IndexClassTable scope;
  for (const auto* item : items) {
    if (item->kind == ModuleItemKind::kClassDecl) {
      scope.local[item->class_decl->name] = item->class_decl;
    }
  }
  CollectImports(items, scope.imports);
  CollectImports(unit->cu_items, scope.imports);
  return scope;
}

static void WalkSubroutineForAssocIndexSelect(const ModuleItem* sub,
                                              BodyDeclScopes scope,
                                              AssocIndexCtx ctx) {
  for (const FunctionArg& arg : sub->func_args) scope.DeclareFormal(arg);
  ctx.locals = &scope;
  for (const Stmt* s : sub->func_body_stmts) {
    scope.Walk(s, [&ctx](const Stmt* st) {
      CheckStmtExprsForAssocIndexSelect(st, ctx);
    });
  }
}

static void DeclareClassProperties(const ClassDecl* cls,
                                   const CompilationUnit* unit,
                                   BodyDeclScopes& scope) {
  std::vector<const ClassDecl*> chain;
  for (const ClassDecl* c = cls; c != nullptr; c = FindBaseClass(c, unit)) {
    chain.push_back(c);
  }
  for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
    for (const ClassMember* m : (*it)->members) {
      if (m->kind == ClassMemberKind::kProperty)
        scope.DeclareVar(m->name, &m->data_type, &m->unpacked_dims);
    }
  }
}

static void WalkClassForAssocIndexSelect(const ClassDecl* cls,
                                         const BodyDeclScopes& outer,
                                         const AssocIndexCtx& ctx) {
  BodyDeclScopes scope = outer;
  DeclareClassProperties(cls, ctx.unit, scope);
  AssocIndexCtx in_class = ctx;
  in_class.locals = &scope;
  for (const ClassMember* m : cls->members) {
    if (m->kind == ClassMemberKind::kProperty) {
      CheckAssocIndexSelectExpr(m->init_expr, in_class);
    } else if (m->kind == ClassMemberKind::kMethod) {
      WalkSubroutineForAssocIndexSelect(m->method, scope, in_class);
    } else if (m->kind == ClassMemberKind::kClassDecl) {
      WalkClassForAssocIndexSelect(m->nested_class, scope, ctx);
    }
  }
}

static void WalkModuleClassesForAssocIndexSelect(
    const std::vector<ModuleItem*>& items, const AssocIndexCtx& ctx) {
  const BodyDeclScopes kNoLocals(false);
  for (const ModuleItem* top : items) {
    ForEachItemAndGenerateDescendant(top, [&](const ModuleItem* item) {
      if (item->kind == ModuleItemKind::kClassDecl)
        WalkClassForAssocIndexSelect(item->class_decl, kNoLocals, ctx);
    });
  }
}

static BodyDeclScopes ScopeVariables(const std::vector<ModuleItem*>& items) {
  BodyDeclScopes scope(false);
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kVarDecl)
      scope.DeclareVar(item->name, &item->data_type, &item->unpacked_dims);
  }
  return scope;
}

struct AssocIndexScopeTables {
  const std::unordered_map<std::string_view, std::vector<Expr*>>& typedef_dims;
  const ValueScope& values;
  const CompilationUnit* unit;
  DiagEngine& diag;
};

static void CheckScopeForAssocIndexSelect(
    const std::vector<ModuleItem*>& items,
    const std::vector<ClassDecl*>& classes,
    const AssocIndexScopeTables& tables) {
  const std::unordered_map<std::string_view, Elaborator::VarArrayInfo>
      kNoArrays;
  const std::unordered_map<std::string_view, const DataType*> kNoTypes;
  const IndexClassTable kClasses = CollectIndexClassTable(items, tables.unit);
  const BodyDeclScopes kScope = ScopeVariables(items);
  const RootDecls kNoRoots;
  const AssocIndexCtx kCtx{kNoArrays,   kNoTypes,      tables.typedef_dims,
                           kClasses,    tables.values, tables.unit,
                           tables.diag, &kScope,       &kNoRoots};
  CheckItemExprsForAssocIndexSelect(items, kCtx);
  for (const ModuleItem* item : items) {
    if (item->kind == ModuleItemKind::kFunctionDecl ||
        item->kind == ModuleItemKind::kTaskDecl) {
      WalkSubroutineForAssocIndexSelect(item, kScope, kCtx);
    } else if (item->kind == ModuleItemKind::kClassDecl) {
      WalkClassForAssocIndexSelect(item->class_decl, kScope, kCtx);
    }
  }
  for (const ClassDecl* cls : classes)
    WalkClassForAssocIndexSelect(cls, kScope, kCtx);
}

void Elaborator::ValidateAssocIndexSelectInUnitScopes() {
  const std::unordered_map<std::string_view, DataTypeKind> kNoKinds;
  const std::unordered_map<std::string_view, std::string_view> kNoNames;
  const std::unordered_map<std::string_view, VarArrayInfo> kNoArrays;
  const std::unordered_map<std::string_view, const ModuleItem*> kNoFunctions;
  const std::unordered_map<std::string_view, const DataType*> kNoRootTypes;
  const ValueScope kValues{kNoKinds,  kNoNames,     kNoArrays,    kNoFunctions,
                           typedefs_, class_names_, &kNoRootTypes};
  const AssocIndexScopeTables kTables{td_array_dims_, kValues, unit_, diag_};
  CheckScopeForAssocIndexSelect(unit_->cu_items, unit_->classes, kTables);
  const std::vector<ClassDecl*> kNoClasses;
  for (const PackageDecl* pkg : unit_->packages)
    CheckScopeForAssocIndexSelect(pkg->items, kNoClasses, kTables);
}

void Elaborator::ValidateAssocIndexSelect(const ModuleDecl* decl) {
  const IndexClassTable kClasses = CollectIndexClassTable(decl->items, unit_);
  const auto kNamedVarTypes = CollectNamedVarTypes(decl);
  RootTypes roots;
  AddInPlaceRoots(decl, roots);
  const ValueScope kValues{var_types_,  var_named_types_, var_array_info_,
                           func_decls_, typedefs_,        class_names_,
                           &roots.types};
  const BodyDeclScopes kNoLocals(false);
  const AssocIndexCtx kCtx{var_array_info_, kNamedVarTypes, td_array_dims_,
                           kClasses,        kValues,        unit_,
                           diag_,           &kNoLocals,     &roots.decls};
  AddHandleRoots(decl, kCtx, roots);
  CheckItemExprsForAssocIndexSelect(decl->items, kCtx);
  WalkProceduralRootsForAssocIndexSelect(decl->items, kCtx);
  WalkModuleClassesForAssocIndexSelect(decl->items, kCtx);
}

}  // namespace delta
