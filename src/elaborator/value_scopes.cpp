#include "elaborator/value_scopes.h"

#include <algorithm>
#include <cstddef>
#include <initializer_list>
#include <optional>
#include <string_view>
#include <vector>

#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/std_package.h"
#include "elaborator/type_spelled_by.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

constexpr int kDeepestChain = 64;

ValueSymbol DataSymbol(const DataType& type, std::size_t dims,
                       const NameScope& scope) {
  ValueSymbol symbol;
  symbol.kind = SymbolKind::kData;
  symbol.type = &type;
  symbol.dims = dims;
  symbol.where = &scope;
  return symbol;
}

std::vector<std::string_view> NamesOnPath(const DataType& type) {
  std::vector<std::string_view> names = type.outer_scope_names;
  if (!type.scope_name.empty()) names.push_back(type.scope_name);
  names.push_back(type.type_name);
  return names;
}

bool StdClassLacks(std::string_view std_class, std::string_view name) {
  const std::optional<StdPackageMember> kMember =
      StdPackageMemberNamed(std_class);
  return kMember && StdMethodNamed(*kMember, name) == nullptr;
}

void DeclareFunction(const ModuleItem& function, NameScope& scope) {
  ValueSymbol symbol = DataSymbol(function.return_type, 0, scope);
  symbol.kind = SymbolKind::kFunction;
  const bool kTask =
      function.kind == ModuleItemKind::kTaskDecl || function.dpi_is_task;
  symbol.function = kTask ? nullptr : &function;
  scope.names.insert_or_assign(function.name, symbol);
}

void DeclareType(const ModuleItem& def, NameScope& scope) {
  ValueSymbol symbol =
      DataSymbol(def.typedef_type, def.unpacked_dims.size(), scope);
  symbol.kind = SymbolKind::kType;
  scope.names.insert_or_assign(def.name, symbol);
}

void DeclareTypedef(const ModuleItem& def, NameScope& scope) {
  if (def.forward_type_kind == DataTypeKind::kImplicit) DeclareType(def, scope);
}

void DeclareParameterValue(std::string_view name, const Expr* value,
                           NameScope& scope) {
  ValueSymbol& symbol = scope.names[name];
  symbol.constant = ConstantKind::kParameter;
  symbol.constant_value = value;
}

void DeclareBodyParameter(const ModuleItem& param, NameScope& scope) {
  if (param.data_type.kind == DataTypeKind::kVoid) {
    DeclareType(param, scope);
  } else {
    DeclareData(param.name, param.data_type, param.unpacked_dims.size(), scope);
  }
  DeclareParameterValue(param.name, param.init_expr, scope);
  scope.names[param.name].is_overridable = !param.is_localparam;
}

void DeclareEnumConstants(const DataType& type, NameScope& scope) {
  for (const EnumMember& constant : EnumMembersWrittenIn(type)) {
    const auto [kAt, kAdded] =
        scope.names.emplace(constant.name, DataSymbol(type, 0, scope));
    if (!kAdded) continue;
    kAt->second.constant = ConstantKind::kEnumConstant;
    kAt->second.constant_value = constant.value;
  }
}

void DeclareSpecparam(std::string_view name, NameScope& scope) {
  scope.names.try_emplace(name).first->second.constant =
      ConstantKind::kSpecparam;
}

template <typename Decl>
void DeclareParamPorts(const Decl& decl, NameScope& scope) {
  for (std::size_t i = 0; i < decl.params.size(); ++i) {
    const std::string_view kName = decl.params[i].first;
    DeclareEnumConstants(decl.param_types[i], scope);
    if (decl.type_param_names.contains(kName)) {
      DeclareOther(kName, scope);
    } else {
      const auto kDims = decl.param_port_unpacked_dims.find(kName);
      DeclareData(kName, decl.param_types[i],
                  kDims == decl.param_port_unpacked_dims.end()
                      ? 0
                      : kDims->second.size(),
                  scope);
    }
    DeclareParameterValue(kName, decl.params[i].second, scope);
    scope.names[kName].is_overridable =
        !decl.localparam_port_names.contains(kName);
    scope.names[kName].declared_at = decl.param_port_locs[i];
  }
}

bool DeclaresNoData(ModuleItemKind kind) {
  switch (kind) {
    case ModuleItemKind::kTaskDecl:
    case ModuleItemKind::kPropertyDecl:
    case ModuleItemKind::kSequenceDecl:
    case ModuleItemKind::kClockingBlock:
    case ModuleItemKind::kNettypeDecl:
    case ModuleItemKind::kLetDecl:
      return true;
    default:
      return false;
  }
}

}  // namespace

void DeclareOther(std::string_view name, NameScope& scope) {
  scope.names.insert_or_assign(name, ValueSymbol{});
}

void DeclareData(std::string_view name, const DataType& type, std::size_t dims,
                 NameScope& scope) {
  scope.names.insert_or_assign(name, DataSymbol(type, dims, scope));
}

void DeclareFormals(const std::vector<FunctionArg>& formals, NameScope& scope) {
  for (const FunctionArg& formal : formals) {
    DeclareData(formal.name, formal.data_type, formal.unpacked_dims.size(),
                scope);
    scope.names[formal.name].is_variable = true;
  }
}

void DeclareResult(const ModuleItem& function, NameScope& scope) {
  if (function.kind == ModuleItemKind::kFunctionDecl) {
    scope.names.insert_or_assign(function.name,
                                 DataSymbol(function.return_type, 0, scope));
    scope.names[function.name].is_variable = true;
  }
}

ValueScopes::ValueScopes(const CompilationUnit& unit) {
  for (const PackageDecl* package : unit.packages) {
    NameScope& scope = package_scopes_.emplace_back();
    DeclareItems(package->items, scope);
    packages_.emplace(package->name, &scope);
  }
  for (const ClassDecl* cls : unit.classes) DeclareClass(*cls, unit_scope_);
  DeclareItems(unit.cu_items, unit_scope_);
  for (const auto* decls :
       {&unit.modules, &unit.interfaces, &unit.programs, &unit.checkers}) {
    for (const ModuleDecl* decl : *decls) {
      module_names_.emplace(decl->name, decl);
      DeclareModule(*decl, unit_scope_);
    }
  }
}

void ValueScopes::DeclareModule(const ModuleDecl& decl,
                                const NameScope& outer) {
  NameScope& scope = modules_[&decl];
  scope.outer = &outer;
  scope.module = &decl;
  DeclareParamPorts(decl, scope);
  const bool kIsChecker = decl.decl_kind == ModuleDeclKind::kChecker;
  for (const auto* ports : {&decl.ports, &decl.port_expr_objects}) {
    for (const PortDecl& port : *ports) {
      DeclareData(port.name, port.data_type, port.unpacked_dims.size(), scope);
      scope.names[port.name].is_variable = !kIsChecker;
      scope.names[port.name].is_checker_formal = kIsChecker;
      DeclareEnumConstants(port.data_type, scope);
    }
  }
  DeclareItems(decl.items, scope);
}

void ValueScopes::DeclareClassMember(const ClassMember& member,
                                     NameScope& scope) {
  switch (member.kind) {
    case ClassMemberKind::kProperty:
      DeclareEnumConstants(member.data_type, scope);
      DeclareData(member.name, member.data_type, member.unpacked_dims.size(),
                  scope);
      scope.names[member.name].mode =
          member.is_rand || member.is_randc ? "rand_mode" : "";
      if (member.is_param) {
        DeclareParameterValue(member.name, member.init_expr, scope);
        scope.names[member.name].declared_at = member.loc;
      } else {
        scope.names[member.name].is_variable = true;
      }
      break;
    case ClassMemberKind::kMethod:
      DeclareFunction(*member.method, scope);
      break;
    case ClassMemberKind::kTypedef:
      DeclareEnumConstants(member.typedef_item->typedef_type, scope);
      DeclareTypedef(*member.typedef_item, scope);
      break;
    case ClassMemberKind::kClassDecl:
      DeclareClass(*member.nested_class, scope);
      break;
    case ClassMemberKind::kConstraint:
      DeclareOther(member.name, scope);
      scope.names[member.name].mode = "constraint_mode";
      break;
    default:
      DeclareOther(member.name, scope);
      break;
  }
}

void ValueScopes::DeclareClass(const ClassDecl& cls, NameScope& scope) {
  ValueSymbol symbol;
  symbol.kind = SymbolKind::kClass;
  symbol.cls = &cls;
  scope.names.insert_or_assign(cls.name, symbol);
  NameScope& members = classes_[&cls];
  members.outer = &scope;
  members.cls = &cls;
  DeclareParamPorts(cls, members);
  for (const ClassMember* member : cls.members) {
    DeclareClassMember(*member, members);
  }
}

void ValueScopes::DeclareImport(const ImportItem& import,
                                NameScope& scope) const {
  if (import.is_wildcard) {
    scope.wildcards.push_back(
        {import.package_name, &PackageScope(import.package_name)});
    return;
  }
  const ValueSymbol* imported =
      FindHere(import.item_name, PackageScope(import.package_name));
  scope.names.insert_or_assign(import.item_name,
                               imported == nullptr ? ValueSymbol{} : *imported);
}

void ValueScopes::DeclareItem(const ModuleItem& item, NameScope& scope) {
  DeclareEnumConstants(item.data_type, scope);
  DeclareEnumConstants(item.typedef_type, scope);
  switch (item.kind) {
    case ModuleItemKind::kParamDecl:
      DeclareBodyParameter(item, scope);
      break;
    case ModuleItemKind::kSpecparam:
      DeclareSpecparam(item.name, scope);
      scope.names[item.name].module_specparam = item.init_expr;
      break;
    case ModuleItemKind::kSpecifyBlock:
      for (const SpecifyItem* specify : item.specify_items) {
        if (specify->kind == SpecifyItemKind::kSpecparam) {
          DeclareSpecparam(specify->param_name, scope);
        }
      }
      break;
    case ModuleItemKind::kVarDecl:
    case ModuleItemKind::kNetDecl:
      DeclareData(item.name, item.data_type, item.unpacked_dims.size(), scope);
      scope.names[item.name].is_variable = !item.is_genvar;
      scope.names[item.name].declared_at = item.loc;
      break;
    case ModuleItemKind::kFunctionDecl:
    case ModuleItemKind::kDpiImport:
      if (item.method_class.empty()) DeclareFunction(item, scope);
      break;
    case ModuleItemKind::kTypedef:
      DeclareTypedef(item, scope);
      break;
    case ModuleItemKind::kClassDecl:
      DeclareClass(*item.class_decl, scope);
      break;
    case ModuleItemKind::kImportDecl:
      DeclareImport(item.import_item, scope);
      break;
    case ModuleItemKind::kExportDecl:
      scope.exports.push_back(item.import_item);
      break;
    case ModuleItemKind::kNestedModuleDecl:
      DeclareModule(*item.nested_module_decl, scope);
      scope.names[item.nested_module_decl->name].nested_module =
          item.nested_module_decl;
      break;
    case ModuleItemKind::kModuleInst:
      scope.names[item.inst_name] = {SymbolKind::kInstance,
                                     nullptr,
                                     item.inst_dims.size(),
                                     nullptr,
                                     nullptr,
                                     item.inst_module};
      break;
    default:
      if (!item.name.empty() && item.method_class.empty()) {
        const SymbolKind kKind = DeclaresNoData(item.kind) ? SymbolKind::kNoData
                                                           : SymbolKind::kOther;
        scope.names.try_emplace(item.name, ValueSymbol{kKind});
      }
      break;
  }
}

void ValueScopes::DeclareItems(const std::vector<ModuleItem*>& items,
                               NameScope& scope) {
  scope.items = &items;
  for (const ModuleItem* item : items) DeclareItem(*item, scope);
  for (const ModuleItem* item : items) DeclareImplicitNets(*item, scope);
}

void ValueScopes::DeclareImplicitNets(const ModuleItem& item,
                                      NameScope& scope) const {
  DeclareImplicitNet(item.assign_lhs, scope);
  for (const Expr* terminal : item.gate_terminals)
    DeclareImplicitNet(terminal, scope);
  for (const auto& [kPort, kActual] : item.inst_ports)
    DeclareImplicitNet(kActual, scope);
}

void ValueScopes::DeclareImplicitNet(const Expr* net, NameScope& scope) const {
  if (net == nullptr) return;
  if (net->kind == ExprKind::kConcatenation) {
    for (const Expr* element : net->elements)
      DeclareImplicitNet(element, scope);
  } else if (net->kind == ExprKind::kIdentifier &&
             !Declares(net->text, scope)) {
    DeclareOther(net->text, scope);
    scope.names[net->text].is_variable = true;
  }
}

void ValueScopes::DeclareStmts(const std::vector<Stmt*>& stmts,
                               NameScope& scope) {
  for (const Stmt* stmt : stmts) {
    if (stmt->kind == StmtKind::kBlockItemDecl ||
        (stmt->kind == StmtKind::kVarDecl && stmt->var_is_param)) {
      DeclareItem(*stmt->decl_item, scope);
    } else if (stmt->kind == StmtKind::kVarDecl) {
      DeclareEnumConstants(stmt->var_decl_type, scope);
      DeclareData(stmt->var_name, stmt->var_decl_type,
                  stmt->var_unpacked_dims.size(), scope);
      ValueSymbol& variable = scope.names[stmt->var_name];
      variable.is_variable = true;
      variable.declared_at = stmt->range.start;
    }
  }
}

const NameScope& ValueScopes::PackageScope(std::string_view name) const {
  static const NameScope kNone;
  const auto kFound = packages_.find(name);
  return kFound == packages_.end() ? kNone : *kFound->second;
}

const NameScope& ValueScopes::ModuleScope(const ModuleDecl& decl) const {
  return modules_.at(&decl);
}

const NameScope& ValueScopes::ClassScope(const ClassDecl& cls) const {
  return classes_.at(&cls);
}

const NameScope* ValueScopes::ModuleNamed(std::string_view name) const {
  const auto kFound = module_names_.find(name);
  return kFound == module_names_.end() ? nullptr
                                       : &ModuleScope(*kFound->second);
}

const ClassDecl* ValueScopes::ClassOfSymbol(const ValueSymbol& symbol) const {
  if (symbol.kind == SymbolKind::kClass) return symbol.cls;
  return symbol.kind == SymbolKind::kType
             ? Resolve(*symbol.type, symbol.dims, *symbol.where).cls
             : nullptr;
}

const ClassDecl* ValueScopes::ClassNamed(std::string_view name,
                                         const NameScope& scope) const {
  return ClassOfSymbol(Find(name, scope));
}

const ClassDecl* ValueScopes::ClassDeclaredAs(const DataType& named,
                                              const NameScope& scope) const {
  return FindQualified(named, scope).cls;
}

bool ValueScopes::NamesType(const DataType& named,
                            const NameScope& scope) const {
  const ValueSymbol kNamed = FindQualified(named, scope);
  return kNamed.kind == SymbolKind::kType || kNamed.kind == SymbolKind::kClass;
}

bool ValueScopes::NamesNoType(const DataType& named,
                              const NameScope& scope) const {
  const ValueSymbol kNamed = FindQualified(named, scope);
  switch (kNamed.kind) {
    case SymbolKind::kType:
    case SymbolKind::kClass:
      return false;
    case SymbolKind::kOther:
      break;
    default:
      return true;
  }
  if (kNamed.constant == ConstantKind::kSpecparam ||
      kNamed.nested_module != nullptr) {
    return true;
  }
  if (named.scope_name.empty()) {
    return !Declares(named.type_name, scope) &&
           module_names_.contains(named.type_name);
  }
  return named.outer_scope_names.empty() &&
         PackageLacks(named.scope_name, named.type_name);
}

ValueSymbol ValueScopes::SymbolNamed(std::string_view name,
                                     const NameScope& scope) const {
  return Find(name, scope);
}

bool ValueScopes::DeclaresPackage(std::string_view name) const {
  return packages_.contains(name);
}

bool ValueScopes::PackageLacks(std::string_view package,
                               std::string_view name) const {
  if (package == "std") return !IsStdPackageSystemType(name);
  const auto kPackage = packages_.find(package);
  return kPackage != packages_.end() && kPackage->second->wildcards.empty() &&
         !kPackage->second->names.contains(name);
}

const ModuleDecl* ValueScopes::ModuleDeclared(std::string_view name,
                                              const NameScope& scope) const {
  const ModuleDecl* nested = Find(name, scope).nested_module;
  if (nested != nullptr) return nested;
  const auto kFound = module_names_.find(name);
  return kFound == module_names_.end() ? nullptr : kFound->second;
}

void ValueScopes::TakeReferent(const std::vector<DataType>& given,
                               const NameScope& where,
                               ScopedValue& reference) const {
  if (reference.std_class != "weak_reference") return;
  for (const DataType& type : given) {
    const ScopedValue kNamed = TypeOf(type, where);
    if (!kNamed.overridable) {
      reference.referent = {.cls = kNamed.cls, .std_class = kNamed.std_class};
    }
  }
}

ScopedValue ValueScopes::BaseValueOf(const ClassDecl& cls) const {
  const NameScope& own = ClassScope(cls);
  DataType base;
  base.kind = DataTypeKind::kNamed;
  base.type_name = cls.base_class;
  base.scope_name = cls.base_class_scope;
  ScopedValue value = Resolve(base, 0, *own.outer);
  const std::vector<DataType>& given = cls.base_class_type_params;
  if (std::ranges::none_of(given, [&own](const DataType& type) {
        return own.names.contains(NamesOnPath(type).front());
      })) {
    TakeReferent(given, *own.outer, value);
  }
  return value;
}

ScopedValue ValueScopes::StdBaseOf(const ClassDecl& cls,
                                   std::string_view method) const {
  ScopedValue at;
  at.cls = &cls;
  for (int depth = 0; at.cls != nullptr && depth < kDeepestChain; ++depth) {
    if (ClassScope(*at.cls).names.contains(method)) return {};
    at = BaseValueOf(*at.cls);
  }
  return at;
}

const ClassDecl* ValueScopes::ClassReachedBy(std::string_view name,
                                             const NameScope& scope) const {
  const NameScope* at = &scope;
  while (at != nullptr && at->cls == nullptr && FindHere(name, *at) == nullptr)
    at = at->outer;
  return at == nullptr ? nullptr : at->cls;
}

const ValueSymbol* ValueScopes::FindInClass(std::string_view name,
                                            const ClassDecl& cls) const {
  static const ValueSymbol kUnknown;
  const ClassDecl* walked = &cls;
  for (int depth = 0; walked != nullptr && depth < kDeepestChain; ++depth) {
    const NameScope& members = ClassScope(*walked);
    const auto kFound = members.names.find(name);
    if (kFound != members.names.end()) return &kFound->second;
    if (walked->base_class.empty()) return nullptr;
    const ScopedValue kBase = BaseValueOf(*walked);
    if (kBase.overridable) return &kUnknown;
    if (kBase.cls == nullptr && StdClassLacks(kBase.std_class, name))
      return nullptr;
    walked = kBase.cls;
  }
  return &kUnknown;
}

const ValueSymbol* ValueScopes::FindHere(std::string_view name,
                                         const NameScope& scope) const {
  const auto kFound = scope.names.find(name);
  if (kFound != scope.names.end()) return &kFound->second;
  if (scope.cls != nullptr) {
    const ValueSymbol* member = FindInClass(name, *scope.cls);
    if (member != nullptr) return member;
  }
  for (const WildcardImport& import : scope.wildcards) {
    const ValueSymbol* imported = FindInPackage(name, *import.from);
    if (imported != nullptr) return imported;
  }
  return nullptr;
}

const ValueSymbol* ValueScopes::FindInPackage(std::string_view name,
                                              const NameScope& package) const {
  const auto kDeclared = package.names.find(name);
  if (kDeclared != package.names.end()) return &kDeclared->second;
  const ValueSymbol* found = nullptr;
  for (const WildcardImport& import : package.wildcards) {
    const bool kExported =
        std::ranges::any_of(package.exports, [&](const ImportItem& each) {
          return each.package_name == "*" ||
                 (each.package_name == import.package &&
                  (each.is_wildcard || each.item_name == name));
        });
    if (kExported && found == nullptr) {
      found = FindInPackage(name, *import.from);
    }
  }
  return found;
}

ValueSymbol ValueScopes::Find(std::string_view name,
                              const NameScope& scope) const {
  for (const NameScope* at = &scope; at != nullptr; at = at->outer) {
    if (const ValueSymbol* found = FindHere(name, *at)) return *found;
  }
  return {};
}

ValueSymbol ValueScopes::FindScoped(std::string_view prefix,
                                    std::string_view name,
                                    const NameScope& scope) const {
  const ClassDecl* cls = ClassNamed(prefix, scope);
  const ValueSymbol* found = cls != nullptr ? FindInClass(name, *cls)
                             : prefix == "$unit"
                                 ? FindHere(name, unit_scope_)
                                 : FindHere(name, PackageScope(prefix));
  return found == nullptr ? ValueSymbol{} : *found;
}

ValueSymbol ValueScopes::SymbolNamedBy(const Expr& e,
                                       const NameScope& scope) const {
  if (e.kind == ExprKind::kIdentifier) {
    return e.scope_prefix.empty() ? Find(e.text, scope)
                                  : FindScoped(e.scope_prefix, e.text, scope);
  }
  if (e.lhs->kind == ExprKind::kIdentifier && e.lhs->scope_prefix.empty()) {
    return FindScoped(e.lhs->text, e.rhs->text, scope);
  }
  return MemberOfClass(ClassOfSymbol(SymbolNamedBy(*e.lhs, scope)),
                       e.rhs->text);
}

ConstantKind ValueScopes::ConstantNamedBy(const Expr& name,
                                          const NameScope& scope) const {
  return SymbolNamedBy(name, scope).constant;
}

ConstantKind ValueScopes::ConstantNamed(std::string_view name,
                                        const NameScope& scope) const {
  return Find(name, scope).constant;
}

const Expr* ValueScopes::ModuleSpecparamValue(std::string_view name,
                                              const NameScope& scope) const {
  return Find(name, scope).module_specparam;
}

bool ValueScopes::Declares(std::string_view name,
                           const NameScope& scope) const {
  const NameScope* at = &scope;
  while (at != nullptr && FindHere(name, *at) == nullptr) at = at->outer;
  return at != nullptr;
}

const ModuleItem* ValueScopes::FunctionNamedBy(const Expr& e,
                                               const NameScope& scope) const {
  ValueSymbol symbol;
  if (e.kind == ExprKind::kIdentifier ||
      (e.kind == ExprKind::kMemberAccess && e.is_scope_resolution)) {
    symbol = SymbolNamedBy(e, scope);
  } else if (e.kind == ExprKind::kMemberAccess) {
    const ScopedValue kHolder = ValueOf(*e.lhs, scope);
    const ValueSymbol* found =
        kHolder.cls != nullptr      ? FindInClass(e.rhs->text, *kHolder.cls)
        : kHolder.inside != nullptr ? FindHere(e.rhs->text, *kHolder.inside)
                                    : nullptr;
    if (found != nullptr) symbol = *found;
  }
  return symbol.kind == SymbolKind::kFunction ? symbol.function : nullptr;
}

ValueSymbol ValueScopes::MemberOfClass(const ClassDecl* cls,
                                       std::string_view name) const {
  const ValueSymbol* found = cls == nullptr ? nullptr : FindInClass(name, *cls);
  return found == nullptr ? ValueSymbol{} : *found;
}

ScopedValue ValueScopes::Resolve(const DataType& type, std::size_t dims,
                                 const NameScope& where) const {
  if (resolving_ == kDeepestChain) return {};
  ++resolving_;
  ScopedValue value = ResolveNames(type, dims, where);
  --resolving_;
  return value;
}

ScopedValue ValueScopes::ResolveNames(const DataType& type, std::size_t dims,
                                      const NameScope& where) const {
  ScopedValue value;
  value.where = &where;
  if (type.type_ref_expr != nullptr) {
    value = ValueOf(*type.type_ref_expr, where);
  } else if (type.kind != DataTypeKind::kNamed) {
    value.kind = type.kind;
    value.members = &type.struct_members;
    value.written = &type;
    value.inside = ModuleNamed(type.type_name);
  } else {
    value = ResolveName(type, where);
  }
  value.dims += dims;
  return value;
}

ValueSymbol ValueScopes::FindQualified(const DataType& type,
                                       const NameScope& where) const {
  const std::vector<std::string_view> kNames = NamesOnPath(type);
  if (kNames.size() == 1) return Find(kNames[0], where);
  ValueSymbol found = FindScoped(kNames[0], kNames[1], where);
  for (std::size_t i = 2; i < kNames.size(); ++i) {
    found = MemberOfClass(ClassOfSymbol(found), kNames[i]);
  }
  return found;
}

ScopedValue ValueScopes::ResolveName(const DataType& type,
                                     const NameScope& where) const {
  ScopedValue value = TypeOfSymbol(FindQualified(type, where), type.type_name);
  if (type.packed_dim_left != nullptr) {
    value.packed += 1 + type.extra_packed_dims.size();
  }
  TakeReferent(type.type_params, where, value);
  return value;
}

ScopedValue ValueScopes::TypeOfSymbol(const ValueSymbol& named,
                                      std::string_view written) const {
  ScopedValue value;
  if (named.kind == SymbolKind::kType) {
    value = Resolve(*named.type, named.dims, *named.where);
  } else {
    value.cls = named.cls;
    value.inside = ModuleNamed(written);
    if (named.constant == ConstantKind::kNone) value.std_class = written;
  }
  value.overridable |= named.is_overridable;
  return value;
}

ScopedValue ValueScopes::TypeOf(const DataType& type,
                                const NameScope& scope) const {
  return Resolve(type, 0, scope);
}

ScopedValue ValueScopes::TypeNamedBy(const Expr& prefix,
                                     const NameScope& scope) const {
  const Expr* last =
      prefix.kind == ExprKind::kMemberAccess ? prefix.rhs : &prefix;
  ScopedValue value = TypeOfSymbol(SymbolNamedBy(prefix, scope), last->text);
  TakeReferent(SpecializationArguments(*last), scope, value);
  return value;
}

ScopedValue ValueScopes::ValueNamed(std::string_view name,
                                    const NameScope& scope) const {
  return ValueOfSymbol(Find(name, scope));
}

ScopedValue ValueScopes::ValueOfSymbol(const ValueSymbol& symbol) const {
  if (symbol.kind == SymbolKind::kValue) return symbol.value;
  ScopedValue value;
  if (symbol.type != nullptr) {
    value = Resolve(*symbol.type, symbol.dims, *symbol.where);
  } else {
    value.dims = symbol.dims;
    value.inside = ModuleNamed(symbol.module);
  }
  value.mode = symbol.mode;
  return value;
}

std::optional<ScopedValue> ValueScopes::StructMemberOf(
    const ScopedValue& holder, std::string_view name) const {
  const auto kFound =
      std::ranges::find(*holder.members, name, &StructMember::name);
  if (kFound == holder.members->end()) return std::nullopt;
  const std::size_t kDims = kFound->unpacked_dims.size();
  if (kFound->nested_type != nullptr) {
    return Resolve(*kFound->nested_type, kDims, *holder.where);
  }
  DataType written;
  written.kind = kFound->type_kind;
  written.type_name = kFound->type_name;
  written.scope_name = kFound->scope_name;
  written.outer_scope_names = kFound->outer_scope_names;
  written.packed_dim_left = kFound->packed_dim_left;
  written.extra_packed_dims = kFound->extra_packed_dims;
  written.type_params = kFound->type_params;
  ScopedValue value = Resolve(written, kDims, *holder.where);
  if (value.written == &written) {
    value.members = nullptr;
    value.written = nullptr;
  }
  return value;
}

std::optional<ScopedValue> ValueScopes::MemberOf(const ScopedValue& holder,
                                                 std::string_view name) const {
  if (holder.dims != 0) return std::nullopt;
  const ValueSymbol* found = nullptr;
  if (holder.cls != nullptr) {
    found = FindInClass(name, *holder.cls);
  } else if (holder.inside != nullptr) {
    found = FindHere(name, *holder.inside);
  } else if (holder.members != nullptr) {
    return StructMemberOf(holder, name);
  }
  if (found == nullptr) return std::nullopt;
  return ValueOfSymbol(*found);
}

namespace {

ScopedValue PlainValue(DataTypeKind kind) {
  ScopedValue value;
  value.kind = kind;
  return value;
}

using Names = std::initializer_list<std::string_view>;

bool Among(std::string_view name, Names names) {
  return std::ranges::find(names, name) != names.end();
}

MethodResult ArrayMethod(const ScopedValue& array, std::string_view name,
                         bool has_with) {
  ScopedValue element = array;
  --element.dims;
  if (Among(name, {"sum", "product", "and", "or", "xor"})) {
    return {true, has_with ? ScopedValue{} : element};
  }
  ScopedValue queue = element;
  if (Among(name,
            {"min", "max", "unique", "find", "find_first", "find_last"})) {
    queue.dims = element.dims + 1;
    return {true, queue};
  }
  if (Among(name, {"unique_index", "find_index", "find_first_index",
                   "find_last_index", "map"})) {
    queue = PlainValue(name == "map" ? DataTypeKind::kImplicit
                                     : DataTypeKind::kInt);
    queue.dims = 1;
    return {true, queue};
  }
  if (Among(name, {"size", "num"}))
    return {true, PlainValue(DataTypeKind::kInt)};
  return {Among(name, {"pop_front", "pop_back"}), element};
}

MethodResult StringMethod(std::string_view name) {
  if (Among(name, {"toupper", "tolower"})) {
    return {true, PlainValue(DataTypeKind::kString)};
  }
  return {Among(name, {"len", "atoi", "atohex", "atooct", "atobin", "atoreal"}),
          PlainValue(DataTypeKind::kInt)};
}

MethodResult ReferenceMethod(const HandleClass& referent,
                             std::string_view name) {
  if (name != "get")
    return {name == "get_id", PlainValue(DataTypeKind::kLongint)};
  ScopedValue value;
  value.cls = referent.cls;
  value.std_class = referent.std_class;
  return {true, value};
}

MethodResult HandleMethod(const ScopedValue& handle, std::string_view name) {
  if (handle.cls == nullptr && handle.std_class == "weak_reference")
    return ReferenceMethod(handle.referent, name);
  const bool kProcess = handle.std_class == "process";
  if (kProcess && name == "status") {
    return {true, PlainValue(DataTypeKind::kEnum)};
  }
  if (name == "get_randstate") {
    return {kProcess || handle.cls != nullptr,
            PlainValue(DataTypeKind::kString)};
  }
  return {(handle.cls != nullptr && name == "randomize") ||
              (handle.std_class == "mailbox" && name == "num") ||
              (handle.std_class == "semaphore" && name == "try_get"),
          PlainValue(DataTypeKind::kInt)};
}

MethodResult EnumMethod(const ScopedValue& receiver, std::string_view name) {
  if (Among(name, {"first", "last", "next", "prev"})) return {true, receiver};
  const bool kName = name == "name";
  return {kName || name == "num",
          PlainValue(kName ? DataTypeKind::kString : DataTypeKind::kInt)};
}

}  // namespace

const ClassDecl* EnclosingClass(const NameScope& scope) {
  const NameScope* at = &scope;
  while (at != nullptr && at->cls == nullptr) at = at->outer;
  return at == nullptr ? nullptr : at->cls;
}

bool IsBuiltinMethodNameWithoutArguments(std::string_view name) {
  ScopedValue array;
  array.dims = 1;
  return Among(name, {"index", "triggered", "randomize", "get_randstate",
                      "rand_mode", "constraint_mode", "status", "try_get"}) ||
         ArrayMethod(array, name, false).is_method ||
         StringMethod(name).is_method || EnumMethod(array, name).is_method;
}

MethodResult ValueScopes::MethodOn(const ScopedValue& receiver,
                                   std::string_view name, bool has_with) const {
  if (MemberOf(receiver, name).has_value()) return {};
  if (receiver.iterator && name == "index") {
    return {true, PlainValue(DataTypeKind::kInt)};
  }
  if (!receiver.mode.empty() && receiver.mode == name) {
    return {true, PlainValue(DataTypeKind::kInt)};
  }
  if (receiver.dims != 0) return ArrayMethod(receiver, name, has_with);
  if (receiver.packed != 0) return {};
  switch (receiver.kind) {
    case DataTypeKind::kString:
      return StringMethod(name);
    case DataTypeKind::kEnum:
      return EnumMethod(receiver, name);
    case DataTypeKind::kEvent:
      return {name == "triggered", PlainValue(DataTypeKind::kBit)};
    default:
      return HandleMethod(receiver, name);
  }
}

ScopedValue ValueScopes::ValueOfIdentifier(const Expr& e,
                                           const NameScope& scope) const {
  if (e.text != "this" && e.text != "super") {
    return ValueOfSymbol(SymbolNamedBy(e, scope));
  }
  ScopedValue value;
  value.cls = EnclosingClass(scope);
  return value.cls != nullptr && e.text == "super" ? BaseValueOf(*value.cls)
                                                   : value;
}

ScopedValue ValueScopes::ValueOfSelect(const Expr& e,
                                       const NameScope& scope) const {
  ScopedValue value = ValueOf(*e.base, scope);
  std::size_t& levels = value.dims != 0 ? value.dims : value.packed;
  if (levels == 0) return {};
  if (e.index_end == nullptr) --levels;
  return value;
}

ScopedValue ValueScopes::ValueOfAccess(const Expr& access, bool has_with,
                                       const NameScope& scope) const {
  const ScopedValue kHolder = ValueOf(*access.lhs, scope);
  const std::optional<ScopedValue> kMember =
      MemberOf(kHolder, access.rhs->text);
  const MethodResult kMethod = MethodOn(kHolder, access.rhs->text, has_with);
  ScopedValue value = kMember             ? *kMember
                      : kMethod.is_method ? kMethod.value
                                          : ScopedValue{};
  value.overridable |= kHolder.overridable;
  return value;
}

ScopedValue ValueScopes::ValueOfCast(const Expr& cast,
                                     const NameScope& scope) const {
  if (cast.text == "string") return PlainValue(DataTypeKind::kString);
  return cast.rhs == nullptr ? ScopedValue{} : ValueOf(*cast.rhs, scope);
}

ScopedValue ValueScopes::ValueOfConcatenation(const Expr& e,
                                              const NameScope& scope) const {
  for (const Expr* element : e.elements) {
    ScopedValue value = ValueOf(*element, scope);
    if (value.kind == DataTypeKind::kString && value.dims == 0) return value;
  }
  return {};
}

ScopedValue ValueScopes::ValueOfName(const Expr& name, const Expr& written,
                                     const NameScope& scope) const {
  switch (name.kind) {
    case ExprKind::kIdentifier:
      return ValueOfIdentifier(name, scope);
    case ExprKind::kSelect:
      return ValueOfSelect(name, scope);
    case ExprKind::kMemberAccess:
      return name.is_scope_resolution
                 ? ValueOfSymbol(SymbolNamedBy(name, scope))
                 : ValueOfAccess(name, written.with_expr != nullptr, scope);
    default:
      return {};
  }
}

ScopedValue ValueScopes::ValueOf(const Expr& e, const NameScope& scope) const {
  switch (e.kind) {
    case ExprKind::kCast:
      return ValueOfCast(e, scope);
    case ExprKind::kTernary:
      return ValueOf(*e.true_expr, scope);
    case ExprKind::kConcatenation:
    case ExprKind::kReplicate:
      return ValueOfConcatenation(e, scope);
    case ExprKind::kSystemCall:
      return e.callee == "$sformatf" ? PlainValue(DataTypeKind::kString)
                                     : ScopedValue{};
    case ExprKind::kCall:
      return ValueOfName(*e.lhs, e, scope);
    default:
      return ValueOfName(e, e, scope);
  }
}

void ValueScopes::DeclareIterator(const Expr& call, const NameScope& scope,
                                  NameScope& with) const {
  const Expr* access = call.kind == ExprKind::kCall ? call.lhs : &call;
  for (const Expr* arg : call.args) {
    if (arg != nullptr) DeclareOther(arg->text, with);
  }
  if (access->kind != ExprKind::kMemberAccess) return;
  ValueSymbol symbol;
  symbol.kind = SymbolKind::kValue;
  symbol.value = ValueOf(*access->lhs, scope);
  if (symbol.value.dims == 0) return;
  --symbol.value.dims;
  symbol.value.iterator = true;
  const bool kNamed = !call.args.empty() && call.args[0] != nullptr;
  with.names.insert_or_assign(
      kNamed ? call.args[0]->text : std::string_view("item"), symbol);
}

}  // namespace delta
