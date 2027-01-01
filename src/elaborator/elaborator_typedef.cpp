#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/bit_stream_width.h"
#include "elaborator/const_eval.h"
#include "elaborator/constant_xz_bits.h"
#include "elaborator/covergroup_variables.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/interface_port_typedef.h"
#include "elaborator/let_construct.h"
#include "elaborator/net_data_type.h"
#include "elaborator/nettype_registration.h"
#include "elaborator/procedural_typedef_shape.h"
#include "elaborator/referenced_enumerations.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/scope_value_type.h"
#include "elaborator/subroutine_names.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_param_scope_prefix.h"
#include "elaborator/unit_scope_order.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/virtual_interface_target.h"
#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

std::string_view TypedefKindName(DataTypeKind k) {
  switch (k) {
    case DataTypeKind::kEnum:
      return "enum";
    case DataTypeKind::kStruct:
      return "struct";
    case DataTypeKind::kUnion:
      return "union";
    case DataTypeKind::kNamed:
      return "class";
    default:
      return "type";
  }
}

bool HandleForwardTypedef(
    ModuleItem* item, TypedefMap& typedefs,
    std::unordered_map<std::string_view, DataTypeKind>& forward_typedef_kinds,
    DiagEngine& diag) {
  if (item->typedef_type.kind != DataTypeKind::kImplicit) return false;
  if (item->forward_type_kind != DataTypeKind::kImplicit) {
    auto td_it = typedefs.find(item->name);
    if (td_it != typedefs.end() &&
        td_it->second.kind != DataTypeKind::kImplicit &&
        td_it->second.kind != item->forward_type_kind) {
      diag.Error(
          item->loc,
          std::format("forward typedef '{}' as {} does not conform "
                      "to its existing definition",
                      item->name, TypedefKindName(item->forward_type_kind)),
          Subclause("6.18"));
    }
    forward_typedef_kinds[item->name] = item->forward_type_kind;
  }
  typedefs.try_emplace(item->name, item->typedef_type);
  return true;
}

bool IsAssocFirstDimTypedef(
    ModuleItem* item, const TypedefMap& typedefs,
    const std::unordered_set<std::string_view>& class_names,
    std::unordered_set<const Expr*>& assoc_typedef_dims) {
  if (item->unpacked_dims.empty() || !item->unpacked_dims[0] ||
      item->unpacked_dims[0]->kind != ExprKind::kIdentifier) {
    return false;
  }
  auto t = item->unpacked_dims[0]->text;
  bool is_assoc =
      (t == "string" || t == "int" || t == "integer" || t == "byte" ||
       t == "shortint" || t == "longint" || t == "*") ||
      (typedefs.count(t) > 0 || class_names.count(t) > 0);
  if (is_assoc) {
    assoc_typedef_dims.insert(item->unpacked_dims[0]);
  }
  return is_assoc;
}

bool IsDynamicDimIdentifier(const Expr* dim) {
  if (dim->kind != ExprKind::kIdentifier) return false;
  auto t = dim->text;
  return t == "$" || t == "*" || t == "string" || t == "int" ||
         t == "integer" || t == "byte" || t == "shortint" || t == "longint";
}

std::optional<uint64_t> FixedDimCount(const Expr* dim) {
  if (!dim || IsDynamicDimIdentifier(dim)) return std::nullopt;
  if (dim->kind == ExprKind::kBinary && dim->op == TokenKind::kColon) {
    auto lv = ConstEvalInt(dim->lhs);
    auto rv = ConstEvalInt(dim->rhs);
    if (!lv || !rv) return std::nullopt;
    int64_t span = std::abs(*lv - *rv) + 1;
    return static_cast<uint64_t>(span);
  }
  auto sv = ConstEvalInt(dim);
  if (!sv || *sv <= 0) return std::nullopt;
  return static_cast<uint64_t>(*sv);
}

uint32_t ElementBits(const DataType& element, const TypedefMap& typedefs) {
  const DataType& last = LastTypeInChain(element, typedefs);
  return IsUnpackedAggregate(&last) ? BitStreamTypeWidth(last, typedefs)
                                    : EvalTypeWidth(element, typedefs);
}

uint64_t FixedArrayWidth(const ModuleItem& item,
                         const TypeShapeTables& tables) {
  const UnpackedArrayType kArray =
      WithTypedefDims(item.typedef_type, item.unpacked_dims, tables);
  uint64_t total = ElementBits(kArray.element, tables.typedefs);
  for (const Expr* dim : kArray.dims) total *= FixedDimCount(dim).value_or(0);
  return total;
}

struct ConstantVisibility {
  const NameSet* taken;
  NameSet imported;
  bool from_package;

  bool Takes(std::string_view name) const {
    return taken == nullptr || taken->contains(name);
  }
};

struct EnumMemberDeclCtx {
  const ScopeMap& scope;
  Arena& arena;
  RtlirModule* mod;
  std::unordered_set<std::string_view>& enum_member_names;
  const ConstantVisibility* visibility = nullptr;
  bool is_signed = false;
  std::string_view gen_prefix = {};
  const NamesXzConstant* names_xz = nullptr;
  bool holds_four_states = false;
};

std::vector<RtlirEnumMember> BuildEnumMembers(const DataType& enumeration,
                                              std::string_view key,
                                              uint32_t width,
                                              const EnumMemberDeclCtx& ctx) {
  auto members =
      FoldEnumMembers(enumeration.enum_members, ctx.scope, ctx.arena);
  for (auto& member : members) {
    member.enumeration = &enumeration;
    if (ctx.visibility != nullptr && ctx.visibility->Takes(member.name)) {
      member.is_hidden = !ctx.visibility->imported.contains(member.name);
      continue;
    }
    ctx.enum_member_names.insert(member.name);
    RtlirVariable var;
    var.name = member.name;
    if (!ctx.gen_prefix.empty()) {
      std::string full = std::string(ctx.gen_prefix) + std::string(member.name);
      var.name = {ctx.arena.AllocString(full.c_str(), full.size()),
                  full.size()};
    }
    var.gen_block_prefix = ctx.gen_prefix;
    var.is_enum_constant = true;
    var.is_declared_outside = ctx.visibility != nullptr;
    var.is_imported = ctx.visibility != nullptr && ctx.visibility->from_package;
    var.constant_of_enum = key;
    var.width = width;
    var.is_4state = false;
    var.is_signed = ctx.is_signed;
    if (member.xz_value != nullptr) {
      var.is_4state = true;
      var.init_expr = member.xz_value;
      ctx.mod->variables.push_back(var);
      continue;
    }
    auto* init = ctx.arena.Create<Expr>();
    init->kind = ExprKind::kIntegerLiteral;
    init->int_val = static_cast<uint64_t>(member.value);
    var.init_expr = init;
    ctx.mod->variables.push_back(var);
  }
  return members;
}

std::string_view EnumTypeKey(std::string_view decl_name,
                             std::string_view member_path, Arena& arena) {
  if (member_path.empty()) return decl_name;
  auto* key = arena.Create<std::string>(std::string(decl_name) + "." +
                                        std::string(member_path));
  return *key;
}

std::string_view PositionEnumKey(std::string_view owner, char mark,
                                 std::size_t position, Arena& arena) {
  const std::string kKey = std::format("{}{}{}", owner, mark, position);
  return {arena.AllocString(kKey.c_str(), kKey.size()), kKey.size()};
}

bool IsTypeOperand(const Expr* e) {
  return e != nullptr && e->kind == ExprKind::kTypeRef &&
         e->type_value != nullptr;
}

std::string_view OperandEnumKey(const Expr& operand, Arena& arena) {
  const SourceLoc kAt = operand.range.start;
  const std::string kKey =
      std::format("@{}.{}.{}", kAt.file_id, kAt.line, kAt.column);
  return {arena.AllocString(kKey.c_str(), kKey.size()), kKey.size()};
}

void DeclareEnumType(const DataType& type, std::string_view key, uint32_t width,
                     ScopeMap& scope, const EnumMemberDeclCtx& ctx) {
  auto members = BuildEnumMembers(type, key, width, ctx);
  for (RtlirEnumMember& m : members) {
    BindDeclaredConstant(scope, m.name, m.value);
    m.gen_block_prefix = ctx.gen_prefix;
    m.holds_xz =
        ctx.holds_four_states && ValueReachesXZ(m.written, *ctx.names_xz);
    ctx.mod->enum_constants.push_back(m);
  }
  ctx.mod->enum_types[key] = std::move(members);
  ctx.mod->referenced_enum_types.erase(key);
}

}  // namespace

void Elaborator::ValidateTypedefShape(const DataType& dtype, SourceLoc loc,
                                      const ScopeMap* member_default_scope) {
  const TypeShapeTables kShapeTables{typedefs_, td_array_dims_, class_names_};
  CheckAggregateShape(dtype, loc, {kShapeTables, member_default_scope, diag_});
  ValidatePackedDimOnPredefinedType(dtype, loc);
  ValidatePackedDimOnDisallowedType(dtype, loc);
  ValidateVirtualInterfaceType(
      dtype, loc,
      [this](std::string_view name) { return FindModuleInScope(name); }, diag_);
}

void Elaborator::ValidateCuTypedefs() {
  for (auto* item : unit_->cu_items) {
    if (item->kind != ModuleItemKind::kTypedef) continue;
    ValidateTypedefShape(item->typedef_type, item->loc, &cu_param_scope_);
    CheckRealAssocIndexTypes(item->unpacked_dims, item->loc, typedefs_, diag_);
  }
}

static void AdoptStmtTypedefDims(Stmt* s, const ProceduralTypeScope& scope) {
  if (s == nullptr) return;
  if ((s->kind == StmtKind::kVarDecl || s->kind == StmtKind::kBlockItemDecl) &&
      s->var_decl_type.kind == DataTypeKind::kNamed) {
    auto shape = ArrayTypedefShape(s->var_decl_type, scope);
    s->var_decl_type.names_unpacked_array =
        shape.has_value() && !s->var_unpacked_dims.empty();
    if (s->var_unpacked_dims.empty() && shape.has_value()) {
      bool was_const = s->var_decl_type.is_const;
      s->var_decl_type = shape->type;
      s->var_decl_type.is_const = was_const;
      s->var_unpacked_dims = shape->unpacked_dims;
    }
  }
  ForEachChildStmt(
      s, [&scope](Stmt* const& sub) { AdoptStmtTypedefDims(sub, scope); });
}

static std::vector<std::optional<SpecializedClassType>> FormalTypeShapes(
    const ModuleItem* item, const ProceduralTypeScope& scope) {
  std::vector<const DataType*> types;
  if (item->kind == ModuleItemKind::kLetDecl) {
    types = LetFormalTypes(item->func_args);
  } else {
    for (const FunctionArg& arg : item->func_args)
      types.push_back(&arg.data_type);
  }
  std::vector<std::optional<SpecializedClassType>> shapes;
  shapes.reserve(types.size());
  for (const DataType* type : types) {
    shapes.push_back(type != nullptr && type->kind == DataTypeKind::kNamed
                         ? ArrayTypedefShape(*type, scope)
                         : std::nullopt);
  }
  return shapes;
}

static void AdoptSubroutineTypedefDims(ModuleItem* item,
                                       const ProceduralTypeScope& scope) {
  const std::vector<std::optional<SpecializedClassType>> kShapes =
      FormalTypeShapes(item, scope);
  for (size_t i = 0; i < kShapes.size(); ++i) {
    FunctionArg& arg = item->func_args[i];
    const std::optional<SpecializedClassType>& shape = kShapes[i];
    if (!shape.has_value()) continue;
    if (arg.data_type.kind == DataTypeKind::kNamed) arg.data_type = shape->type;
    arg.unpacked_dims.insert(arg.unpacked_dims.end(),
                             shape->unpacked_dims.begin(),
                             shape->unpacked_dims.end());
  }
  const DataType& ret = item->return_type;
  if (ret.kind != DataTypeKind::kNamed || !item->return_array_dims.empty())
    return;
  auto shape = ArrayTypedefShape(ret, scope);
  if (!shape.has_value()) return;
  item->return_array_dims = shape->unpacked_dims;
  item->return_array_elem_type = shape->type;
}

static void AdoptRoutineTypedefDims(ModuleItem* item,
                                    const ProceduralTypeScope& scope) {
  AdoptStmtTypedefDims(item->body, scope);
  for (auto* s : item->func_body_stmts) AdoptStmtTypedefDims(s, scope);
  AdoptSubroutineTypedefDims(item, scope);
}

static const ClassDecl* ClassOf(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kClassDecl ? item.class_decl : nullptr;
}

static void AdoptClassTypedefDims(const ClassDecl* cls,
                                  const ProceduralTypeScope& outer) {
  if (cls == nullptr) return;
  ProceduralTypeScope scope{outer};
  scope.cls = cls;
  scope.enclosing = outer.cls != nullptr ? &outer : nullptr;
  for (ClassMember* member : cls->members) {
    if (member->kind == ClassMemberKind::kMethod)
      AdoptRoutineTypedefDims(member->method, scope);
    AdoptClassTypedefDims(member->nested_class, scope);
  }
}

void Elaborator::AdoptProceduralTypedefDims(const ModuleDecl* decl) {
  AdoptProceduralTypedefDimsIn(decl->items);
}

static const ClassDecl* MethodClassAmong(
    const ModuleItem& item, const std::vector<ModuleItem*>& items) {
  if (item.method_class.empty()) return nullptr;
  for (const ModuleItem* other : items) {
    const ClassDecl* cls = ClassOf(*other);
    if (cls != nullptr && cls->name == item.method_class) return cls;
  }
  return nullptr;
}

static void AdoptScopeTypedefDims(const std::vector<ModuleItem*>& items,
                                  const ProceduralTypeScope& outer) {
  for (ModuleItem* item : items) {
    ProceduralTypeScope scope{outer};
    if (const ClassDecl* cls = MethodClassAmong(*item, items)) scope.cls = cls;
    AdoptRoutineTypedefDims(item, scope);
    AdoptClassTypedefDims(ClassOf(*item), outer);
  }
}

void Elaborator::AdoptUnitTypedefDims() {
  const ProceduralTypeScope kUnit{typedefs_, td_array_dims_, unit_,
                                  cu_param_scope_, arena_};
  for (ModuleItem* item : unit_->cu_items) {
    ProceduralTypeScope scope{kUnit};
    const auto kOwner =
        std::ranges::find(unit_->classes, item->method_class, &ClassDecl::name);
    if (kOwner != unit_->classes.end()) scope.cls = *kOwner;
    AdoptRoutineTypedefDims(item, scope);
  }
  for (const ClassDecl* cls : unit_->classes) AdoptClassTypedefDims(cls, kUnit);
  for (const PackageDecl* pkg : unit_->packages) {
    ProceduralTypeScope scope{kUnit};
    scope.package = pkg->name;
    AdoptScopeTypedefDims(pkg->items, scope);
  }
}

void Elaborator::AdoptProceduralTypedefDimsIn(
    const std::vector<ModuleItem*>& items) {
  const ProceduralTypeScope kScope{typedefs_, td_array_dims_, unit_,
                                   procedural_typedef_scope_, arena_};
  std::function<void(ModuleItem*)> visit = [&](ModuleItem* item) {
    if (item == nullptr) return;
    ProceduralTypeScope scope{kScope};
    if (const ClassDecl* cls = MethodClassAmong(*item, items)) scope.cls = cls;
    AdoptRoutineTypedefDims(item, scope);
    AdoptClassTypedefDims(ClassOf(*item), kScope);
    for (auto* child : item->gen_body) visit(child);
    visit(item->gen_else);
    for (auto& case_item : item->gen_case_items) {
      for (auto* child : case_item.body) visit(child);
    }
  };
  for (auto* item : items) visit(item);
}

static void AdoptMemberTypedefDims(
    DataType& type,
    const std::unordered_map<std::string_view, std::vector<Expr*>>& td_dims) {
  for (StructMember& m : type.struct_members) {
    if (m.type_kind != DataTypeKind::kNamed || m.adopted_unpacked_dims != 0)
      continue;
    auto dims = td_dims.find(TypeChainKey(MemberWrittenType(m)));
    if (dims == td_dims.end()) continue;
    m.unpacked_dims.insert(m.unpacked_dims.end(), dims->second.begin(),
                           dims->second.end());
    m.adopted_unpacked_dims = dims->second.size();
  }
}

const GenericPortInterfaces& Elaborator::CurrentGenericPortInterfaces() const {
  static const GenericPortInterfaces kNone;
  return generic_port_interfaces_.empty() ? kNone
                                          : generic_port_interfaces_.back();
}

bool Elaborator::NamesVisibleType(std::string_view name) const {
  return typedefs_.contains(name) || class_names_.contains(name);
}

bool Elaborator::IsDataPort(const PortDecl& port) const {
  return port.direction != Direction::kNone ||
         NamesVisibleType(port.data_type.type_name);
}

void Elaborator::ResolveInterfacePortTypedef(ModuleItem* item,
                                             RtlirModule* mod) {
  const ModuleDecl& decl = *module_decl_path_.back();
  const InterfacePortType kTaken = InterfacePortTypedef(
      *item, decl, CurrentGenericPortInterfaces(),
      [this](std::string_view name) { return FindModuleInScope(name); });
  if (kTaken.port == nullptr || IsDataPort(*kTaken.port)) {
    diag_.ErrorOnce(item->loc,
                    std::format("'{}' is not an interface port of '{}'",
                                item->typedef_ifc_port, decl.name),
                    Subclause("6.18"));
  } else if (kTaken.typedef_item != nullptr) {
    const ModuleItem* const kForm = kTaken.typedef_item->typedef_through_port;
    const ModuleItem& taken = kForm != nullptr ? *kForm : *kTaken.typedef_item;
    item->typedef_type = taken.typedef_type;
    item->typedef_type.taken_through_port = true;
    item->unpacked_dims = taken.unpacked_dims;
    CarryTakenOperandDims(item->typedef_type, item->loc, mod);
  } else if (kTaken.iface != nullptr) {
    diag_.ErrorOnce(
        item->loc,
        std::format("interface port '{}' names no type '{}'",
                    item->typedef_ifc_port, item->typedef_type.type_name),
        Subclause("6.18"));
  }
}

void Elaborator::ResolveClassInterfaceTypedefs(const ClassDecl& cls,
                                               RtlirModule* mod) {
  for (const ClassMember* member : cls.members) {
    if (member->nested_class != nullptr)
      ResolveClassInterfaceTypedefs(*member->nested_class, mod);
    ModuleItem* const kItem = member->typedef_item;
    if (kItem == nullptr || kItem->typedef_ifc_port.empty()) continue;
    const auto [kAt, kFresh] = written_declarations_.try_emplace(kItem);
    if (kFresh) kAt->second = arena_.Create<ModuleItem>(*kItem);
    *kItem = *kAt->second;
    ResolveInterfacePortTypedef(kItem, mod);
  }
}

void Elaborator::TakeFirstNamesType(const ModuleItem& second_name,
                                    RtlirModule* mod) {
  if (second_name.typedef_type.names_class) {
    RecordTypedef(typedefs_, second_name.name, second_name.typedef_type);
    return;
  }
  const std::string_view kFirstName = second_name.typedef_type.type_name;
  const auto kType = typedefs_.find(kFirstName);
  if (kType != typedefs_.end()) {
    const DataType kTaken = kType->second;
    RecordTypedef(typedefs_, second_name.name, kTaken);
  }
  if (aggregate_typedef_names_.contains(kFirstName))
    aggregate_typedef_names_.insert(second_name.name);
  const auto kDims = td_array_dims_.find(kFirstName);
  if (kDims != td_array_dims_.end()) {
    const std::vector<Expr*> kTaken = kDims->second;
    td_array_dims_[second_name.name] = kTaken;
  }
  NameReferencedEnumeration(*mod, second_name.name, second_name.typedef_type,
                            {.typedefs = typedefs_,
                             .constants = BuildParamScope(mod),
                             .arena = arena_});
}

void Elaborator::ElaborateTypedef(ModuleItem* item, RtlirModule* mod) {
  if (item->is_second_name && item->typedef_type.scope_name.empty()) {
    TakeFirstNamesType(*item, mod);
    return;
  }
  std::vector<Expr*> taken_dims =
      TypeRefUnpackedDims(item->typedef_type.type_ref_expr, mod);
  ResolveTypeRef(item->typedef_type, item->loc, mod);
  TakeOperandDims(taken_dims, item->typedef_type, item->unpacked_dims);
  ReportTypeParamPrefixNotAClass(item->typedef_type.scope_name, item->loc,
                                 {mod->params, typedefs_, class_names_, unit_},
                                 diag_);
  ReportSpecializationErrors(item->typedef_type, item->loc, mod);
  ResolveTypeRefIndexDims(
      item->unpacked_dims,
      [&](DataType& type) { ResolveTypeRef(type, item->loc, mod); }, arena_);
  if (HandleForwardTypedef(item, typedefs_, forward_typedef_kinds_, diag_)) {
    return;
  }
  auto it = forward_typedef_kinds_.find(item->name);
  if (it != forward_typedef_kinds_.end() &&
      it->second != item->typedef_type.kind) {
    diag_.Error(item->loc,
                std::format("typedef '{}' does not conform to its forward "
                            "declaration as {}",
                            item->name, TypedefKindName(it->second)),
                Subclause("6.18"));
  }
  if (!item->typedef_ifc_port.empty()) {
    interface_port_typedef_names_.insert(item->name);
    ResolveInterfacePortTypedef(item, mod);
  }
  ScopeMap scope = BuildParamScope(mod);
  SpecializeClassScopedTypeDeclaration(item, unit_, scope, typedefs_, arena_);
  AdoptMemberTypedefDims(item->typedef_type, td_array_dims_);
  SizeNestedClassHandleMembers(item->typedef_type, typedefs_,
                               {class_names_, covergroup_names_}, arena_);
  DataType recorded = item->typedef_type;
  FoldMemberDims(recorded, scope, arena_);
  RecordTypedef(typedefs_, item->name, recorded);
  if (!item->unpacked_dims.empty()) {
    aggregate_typedef_names_.insert(item->name);
  }
  bool first_dim_assoc = IsAssocFirstDimTypedef(item, typedefs_, class_names_,
                                                assoc_typedef_dims_);
  if (!item->unpacked_dims.empty()) {
    if (!first_dim_assoc) {
      fixed_typedef_dim_widths_[item->unpacked_dims[0]] =
          FixedArrayWidth(*item, {typedefs_, td_array_dims_, class_names_});
    }
    td_array_dims_[item->name] = item->unpacked_dims;
  } else {
    td_array_dims_.erase(item->name);
  }
  ValidateTypedefShape(item->typedef_type, item->loc, &scope);
  CheckRealAssocIndexTypes(item->unpacked_dims, item->loc, typedefs_, diag_);
  const NamesXzConstant kNamesXz = ModuleNamesXz(*mod);
  ForEachEnumTypeIn(
      item->typedef_type, [&](std::string_view path, const DataType& type) {
        ValidateEnumDecl(type, item->loc, true);
        DeclareEnumType(type, EnumTypeKey(item->name, path, arena_),
                        EvalTypeWidth(EnumArrayElement(type), typedefs_), scope,
                        {.scope = scope,
                         .arena = arena_,
                         .mod = mod,
                         .enum_member_names = enum_member_names_,
                         .visibility = nullptr,
                         .is_signed = IsSignedType(type, typedefs_),
                         .gen_prefix = InternedGenPrefix(),
                         .names_xz = &kNamesXz,
                         .holds_four_states = Is4stateType(type, typedefs_)});
      });
  NameReferencedEnumeration(
      *mod, item->name, item->typedef_type,
      {.typedefs = typedefs_, .constants = scope, .arena = arena_});
  EmitArgumentEnumMembers(item->typedef_type, item->name, item->loc, mod);
}

void Elaborator::EmitBareEnumMembers(const ModuleItem* item, RtlirModule* mod) {
  if (!item->first_in_decl_list) return;
  EmitInPlaceEnumMembers(item->data_type, item->name, item->loc, mod);
  EmitArgumentEnumMembers(item->data_type, item->name, item->loc, mod);
}

void Elaborator::EmitArgumentEnumMembers(const DataType& type,
                                         std::string_view key, SourceLoc loc,
                                         RtlirModule* mod) {
  if (!type.param_assignment_written) return;
  for (std::size_t i = 0; i < type.type_params.size(); ++i) {
    const DataType& argument = type.type_params[i];
    if (argument.kind == DataTypeKind::kEnum)
      ValidateEnumDecl(argument, loc, true);
    EmitInPlaceEnumMembers(argument, PositionEnumKey(key, '#', i, arena_), loc,
                           mod);
  }
}

void Elaborator::DeclareTypeParamEnums(const DataType& written,
                                       const RtlirParamDecl& param,
                                       bool overridden, RtlirModule* mod) {
  if (written.kind == DataTypeKind::kEnum)
    ValidateEnumDecl(written, param.loc, true);
  const std::string_view kKey =
      overridden ? EnumTypeKey(param.name, "default", arena_) : param.name;
  EmitInPlaceEnumMembers(written, kKey, param.loc, mod);
  NameReferencedEnumeration(*mod, kKey, written,
                            {.typedefs = typedefs_,
                             .constants = BuildParamScope(mod),
                             .arena = arena_});
}

void Elaborator::EmitInPlaceEnumMembers(const DataType& type,
                                        std::string_view key, SourceLoc loc,
                                        RtlirModule* mod) {
  if (type.kind != DataTypeKind::kEnum && type.kind != DataTypeKind::kStruct &&
      type.kind != DataTypeKind::kUnion)
    return;
  ScopeMap scope = BuildParamScope(mod);
  const NamesXzConstant kNamesXz = ModuleNamesXz(*mod);
  ForEachEnumTypeIn(type, [&](std::string_view path, const DataType& found) {
    if (found.enum_members.empty()) return;
    if (!path.empty()) ValidateEnumDecl(found, loc, true);
    DeclareEnumType(found, EnumTypeKey(key, path, arena_),
                    EvalTypeWidth(EnumArrayElement(found), typedefs_), scope,
                    {.scope = scope,
                     .arena = arena_,
                     .mod = mod,
                     .enum_member_names = enum_member_names_,
                     .visibility = nullptr,
                     .is_signed = IsSignedType(found, typedefs_),
                     .gen_prefix = InternedGenPrefix(),
                     .names_xz = &kNamesXz,
                     .holds_four_states = Is4stateType(found, typedefs_)});
  });
}

void Elaborator::DeclareOverrideEnumConstants(const ModuleItem& item,
                                              RtlirModule* mod) {
  if (item.inst_continues_list) return;
  for (std::size_t i = 0; i < item.inst_params.size(); ++i) {
    const Expr* value = item.inst_params[i].second;
    if (IsTypeOperand(value))
      DeclareOperandEnumConstants(
          *value, PositionEnumKey(item.inst_name, '#', i, arena_), mod);
  }
}

void Elaborator::DeclareOperandEnumConstants(const Expr& operand,
                                             std::string_view key,
                                             RtlirModule* mod) {
  const DataType& type = *operand.type_value;
  if (type.kind == DataTypeKind::kEnum)
    ValidateEnumDecl(type, operand.range.start, true);
  EmitInPlaceEnumMembers(type, key, operand.range.start, mod);
}

void Elaborator::EmitDeclarationEnumMembers(const ModuleItem* item,
                                            bool writes_its_type,
                                            RtlirModule* mod) {
  std::size_t position = 0;
  auto declare = [&](const Expr* e) {
    if (IsTypeOperand(e))
      DeclareOperandEnumConstants(
          *e, PositionEnumKey(item->name, '=', position++, arena_), mod);
  };
  ForEachExprUnder(item->init_expr, declare);
  if (writes_its_type) EmitBareEnumMembers(item, mod);
}

void Elaborator::EmitStatementEnumMembers(const ModuleItem* item,
                                          RtlirModule* mod) {
  if (item->kind != ModuleItemKind::kContAssign &&
      !IsProceduralItemKind(item->kind))
    return;
  auto declare = [&](const Expr* e) {
    if (IsTypeOperand(e))
      DeclareOperandEnumConstants(*e, OperandEnumKey(*e, arena_), mod);
  };
  ForEachItemScopeExpr(item, declare);
}

void Elaborator::ElaborateNettypeDecl(ModuleItem* item, RtlirModule* mod) {
  ResolveTypeRef(item->typedef_type, item->loc, mod);
  ReportIllegalNettypeDataType(*item, {typedefs_, td_array_dims_, class_names_},
                               diag_, [&](std::string_view name) {
                                 return VisibleCovergroup(name, mod, unit_) !=
                                        nullptr;
                               });
  if (auto spec = SpecializeClassScopedType(
          item->typedef_type, unit_, BuildParamScope(mod), typedefs_, arena_))
    item->typedef_type = spec->type;
  typedefs_[item->name] = item->typedef_type;
  nettype_names_.insert(item->name);
  RegisterNettypeResolutionAndCanonical(item);

  if (!item->nettype_resolve_func.empty()) {
    CheckNettypeResolutionFunction(item, ModuleSubroutineNameScope(),
                                   BuildParamScope(mod));
  }
}

void Elaborator::RegisterNettypeResolutionAndCanonical(const ModuleItem* item) {
  RegisterNettype(*item, item->name, {},
                  {nettype_names_, nettype_resolve_funcs_, nettype_canonical_},
                  arena_);
}

bool NettypesMatch(std::string_view a, std::string_view b,
                   const std::unordered_map<std::string_view, std::string_view>&
                       nettype_canonical) {
  if (a == b) return true;
  auto ait = nettype_canonical.find(a);
  auto bit = nettype_canonical.find(b);
  std::string_view ca = (ait != nettype_canonical.end()) ? ait->second : a;
  std::string_view cb = (bit != nettype_canonical.end()) ? bit->second : b;
  return ca == cb;
}

namespace {

const PackageDecl* FindUnitPackage(const CompilationUnit* unit,
                                   std::string_view name) {
  for (const auto* p : unit->packages) {
    if (p->name == name) return p;
  }
  return nullptr;
}

void EmitEnumLiteralsOfItems(const DeclaringScope& scope, RtlirModule* mod,
                             const ImportedEnumCtx& ctx,
                             const ConstantVisibility& visibility) {
  const ScopeMap kConstants = ConstantsVisibleIn(scope);
  for (auto* pi : scope.items) {
    if (!pi->first_in_decl_list) continue;
    ForEachEnumTypeOfItem(pi, [&](std::string_view path, const DataType& type) {
      std::string_view key = EnumTypeKey(pi->name, path, ctx.arena);
      if (mod->enum_types.count(key) != 0) return;
      auto* folded = ctx.arena.Create<DataType>(type);
      FoldTypeDims(*folded, kConstants, ctx.arena);
      uint32_t width = EvalTypeWidth(EnumArrayElement(*folded), ctx.typedefs);
      mod->enum_types[key] =
          BuildEnumMembers(*folded, key, width,
                           {.scope = kConstants,
                            .arena = ctx.arena,
                            .mod = mod,
                            .enum_member_names = ctx.enum_member_names,
                            .visibility = &visibility,
                            .is_signed = IsSignedType(type, ctx.typedefs),
                            .gen_prefix = {},
                            .names_xz = nullptr,
                            .holds_four_states = false});
    });
    if (pi->kind == ModuleItemKind::kTypedef &&
        EnumerationNamed(*mod, pi->name) == nullptr)
      NameReferencedEnumeration(*mod, pi->name, pi->typedef_type,
                                {.typedefs = ctx.typedefs,
                                 .constants = kConstants,
                                 .arena = ctx.arena});
  }
}

NameSet ExplicitImportNames(const std::vector<ModuleItem*>& items) {
  NameSet names;
  for (const auto* item : items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    if (!item->import_item.is_wildcard)
      names.insert(item->import_item.item_name);
  }
  return names;
}

void AddConstantNames(const EnumMember& member, Arena& arena, NameSet& names) {
  if (member.range_start == nullptr) {
    names.insert(member.name);
    return;
  }
  for (std::string& name : EnumMemberDeclaredNames(member, ScopeMap{}))
    names.insert(*arena.Create<std::string>(std::move(name)));
}

EnumTypeVisitor AddingConstantNames(Arena& arena, NameSet& names) {
  return [&arena, &names](std::string_view, const DataType& type) {
    for (const EnumMember& member : type.enum_members)
      AddConstantNames(member, arena, names);
  };
}

void AddItemNames(std::span<ModuleItem* const> items, Arena& arena,
                  NameSet& names) {
  const EnumTypeVisitor kAdd = AddingConstantNames(arena, names);
  for (const ModuleItem* item : items) {
    if (item->method_class.empty()) names.insert(item->name);
    ForEachEnumTypeOfItem(item, kAdd);
  }
}

NameSet DeclaredNames(const ModuleDecl& decl, Arena& arena) {
  NameSet names;
  const EnumTypeVisitor kAdd = AddingConstantNames(arena, names);
  for (const DataType& type : decl.param_types) ForEachEnumTypeIn(type, kAdd);
  for (const auto& param : decl.params) names.insert(param.first);
  for (const PortDecl& port : decl.ports) {
    if (!port.is_explicit_named) names.insert(port.name);
  }
  AddItemNames(decl.items, arena, names);
  return names;
}

void AddImportedNames(const ModuleDecl& decl, const ImportedEnumCtx& ctx,
                      NameSet& names) {
  names.merge(ExplicitImportNames(decl.items));
  for (const ModuleItem* item : decl.items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    if (!item->import_item.is_wildcard) continue;
    const PackageDecl* pkg =
        FindUnitPackage(ctx.unit, item->import_item.package_name);
    if (pkg != nullptr) AddItemNames(pkg->items, ctx.arena, names);
  }
}

NameSet NamesHidingTheUnits(const ModuleDecl& decl,
                            const ImportedEnumCtx& ctx) {
  NameSet names;
  std::vector<const ModuleDecl*> scopes = EnclosingDecls(ctx.unit, &decl);
  scopes.push_back(&decl);
  for (const ModuleDecl* scope : scopes) {
    names.merge(DeclaredNames(*scope, ctx.arena));
    AddImportedNames(*scope, ctx, names);
  }
  return names;
}

struct ImportingScope {
  const std::vector<ModuleItem*>& items;
  const NameSet& nearer;
  const ImportingScope* inner;
};

void AddNamesImportedFrom(const ImportingScope& scope, std::string_view package,
                          NameSet& names) {
  for (const ModuleItem* item : scope.items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& imp = item->import_item;
    if (!imp.is_wildcard && imp.package_name == package &&
        !scope.nearer.contains(imp.item_name))
      names.insert(imp.item_name);
  }
}

NameSet NamesImportedFrom(const ImportingScope& scope,
                          std::string_view package) {
  NameSet names;
  for (const ImportingScope* at = &scope; at != nullptr; at = at->inner)
    AddNamesImportedFrom(*at, package, names);
  return names;
}

void EmitWildcardImportEnumLiterals(const ImportingScope& scope,
                                    RtlirModule* mod,
                                    const ImportedEnumCtx& ctx) {
  NameSet taken = scope.nearer;
  taken.merge(ExplicitImportNames(scope.items));
  for (const auto* item : scope.items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    if (!item->import_item.is_wildcard) continue;
    const PackageDecl* pkg =
        FindUnitPackage(ctx.unit, item->import_item.package_name);
    if (pkg) {
      EmitEnumLiteralsOfItems(ScopeOfPackage(*pkg, *ctx.unit, ctx.constants),
                              mod, ctx,
                              {.taken = &taken,
                               .imported = NamesImportedFrom(scope, pkg->name),
                               .from_package = true});
    }
  }
}

void EmitNamedImportEnumTypes(const ImportingScope& scope, RtlirModule* mod,
                              const ImportedEnumCtx& ctx) {
  for (const auto* item : scope.items) {
    if (item->kind != ModuleItemKind::kImportDecl) continue;
    const ImportItem& imp = item->import_item;
    const PackageDecl* pkg = FindUnitPackage(ctx.unit, imp.package_name);
    if (imp.is_wildcard || pkg == nullptr) continue;
    for (ModuleItem* declared : pkg->items) {
      if (declared->name != imp.item_name) continue;
      DeclaringScope alone = ScopeOfPackage(*pkg, *ctx.unit, ctx.constants);
      alone.items = {&declared, 1};
      EmitEnumLiteralsOfItems(alone, mod, ctx,
                              {.taken = nullptr,
                               .imported = NamesImportedFrom(scope, pkg->name),
                               .from_package = true});
    }
  }
}

}  // namespace

void RegisterImportedEnumLiterals(const ModuleDecl* decl, RtlirModule* mod,
                                  const ImportedEnumCtx& ctx) {
  const std::vector<ModuleItem*> kUnitBefore =
      UnitItemsBefore(ctx.unit, decl->range.start);
  const NameSet kDeclared = DeclaredNames(*decl, ctx.arena);
  const NameSet kHidingUnits = NamesHidingTheUnits(*decl, ctx);
  const ImportingScope kModule{
      .items = decl->items, .nearer = kDeclared, .inner = nullptr};
  const ImportingScope kUnit{
      .items = kUnitBefore, .nearer = kHidingUnits, .inner = &kModule};
  EmitWildcardImportEnumLiterals(kModule, mod, ctx);
  EmitWildcardImportEnumLiterals(kUnit, mod, ctx);
  EmitNamedImportEnumTypes(kUnit, mod, ctx);
  EmitNamedImportEnumTypes(kModule, mod, ctx);
}

void RegisterCuEnumLiterals(const ModuleDecl* decl, RtlirModule* mod,
                            const ImportedEnumCtx& ctx) {
  const std::vector<ModuleItem*> kUnitBefore =
      UnitItemsBefore(ctx.unit, decl->range.start);
  const NameSet kHidingUnits = NamesHidingTheUnits(*decl, ctx);
  EmitEnumLiteralsOfItems(
      {.unit = *ctx.unit,
       .package = nullptr,
       .items = kUnitBefore,
       .constants = ctx.constants},
      mod, ctx,
      {.taken = &kHidingUnits, .imported = {}, .from_package = false});
}

void Elaborator::ReportUndeclaredTypeName(const ModuleItem* item) {
  if (!item->type_name_undeclared_at_parse) return;
  if (!item->first_in_decl_list) return;
  std::string_view name = item->data_type.type_name;
  if (FindModuleInScope(name) != nullptr) {
    diag_.Error(
        item->loc,
        std::format("instantiation of module '{}' has no port connection list",
                    name),
        Subclause("23.3.2"));
    return;
  }
  diag_.Error(item->loc,
              std::format("declaration of type '{}' does not precede this "
                          "reference to it",
                          name),
              Subclause("6.18"));
}

}  // namespace delta
