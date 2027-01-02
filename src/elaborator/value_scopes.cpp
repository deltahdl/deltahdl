#include "elaborator/value_scopes.h"

#include <algorithm>
#include <cstddef>
#include <initializer_list>
#include <optional>
#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/expression_spelling.h"
#include "elaborator/std_package.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_spelled_by.h"
#include "elaborator/unit_scope_order.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

const std::vector<Expr*> kNoDims;

ValueSymbol DataSymbol(const DataType& type, const std::vector<Expr*>& dims,
                       const NameScope& scope) {
  ValueSymbol symbol;
  symbol.kind = SymbolKind::kData;
  symbol.type = &type;
  symbol.dims = dims.size();
  symbol.written_dims = &dims;
  symbol.where = &scope;
  return symbol;
}

std::vector<std::string_view> NamesOnPath(const DataType& type) {
  std::vector<std::string_view> names = type.outer_scope_names;
  if (!type.scope_name.empty()) names.push_back(type.scope_name);
  names.push_back(type.type_name);
  return names;
}

const std::vector<DataType> kNoArguments;

AppliedArguments ArgumentsOfScope(const DataType& type, std::size_t step,
                                  const NameScope& where) {
  const std::string_view kStep = NamesOnPath(type)[step];
  const auto kGiven = std::ranges::find_last(type.specialized_scopes, kStep,
                                             &DataType::type_name);
  if (kGiven.empty()) return {kNoArguments, where, true};
  return {kGiven.front().type_params, where};
}

bool StdClassLacks(std::string_view std_class, std::string_view name) {
  const std::optional<StdPackageMember> kMember =
      StdPackageMemberNamed(std_class);
  return kMember && StdMethodNamed(*kMember, name) == nullptr;
}

void DeclareFunction(const ModuleItem& function, NameScope& scope) {
  ValueSymbol symbol = DataSymbol(function.return_type, kNoDims, scope);
  symbol.kind = SymbolKind::kFunction;
  const bool kTask =
      function.kind == ModuleItemKind::kTaskDecl || function.dpi_is_task;
  symbol.function = kTask ? nullptr : &function;
  scope.names.insert_or_assign(function.name, symbol);
}

void DeclareType(const ModuleItem& def, NameScope& scope) {
  ValueSymbol symbol = DataSymbol(def.typedef_type, def.unpacked_dims, scope);
  symbol.kind = SymbolKind::kType;
  scope.names.insert_or_assign(def.name, symbol);
}

void DeclareTypedef(const ModuleItem& def, NameScope& scope) {
  scope.typedefs_named_at.try_emplace(def.name, def.loc);
  if (def.forward_type_kind != DataTypeKind::kImplicit) return;
  const bool kForward = def.typedef_type.kind == DataTypeKind::kImplicit &&
                        def.typedef_type.type_ref_expr == nullptr;
  if (!kForward || !scope.names.contains(def.name)) DeclareType(def, scope);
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
    DeclareData(param.name, param.data_type, param.unpacked_dims, scope);
  }
  DeclareParameterValue(param.name, param.init_expr, scope);
  scope.names[param.name].is_overridable = !param.is_localparam;
}

void DeclareEnumConstants(const DataType& type, NameScope& scope) {
  for (const EnumMember& constant : EnumMembersWrittenIn(type)) {
    const auto [kAt, kAdded] =
        scope.names.emplace(constant.name, DataSymbol(type, kNoDims, scope));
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
                  kDims == decl.param_port_unpacked_dims.end() ? kNoDims
                                                               : kDims->second,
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

ValueSymbol OtherSymbol(const ModuleItem& item, const NameScope& scope) {
  const bool kIsNettype = item.kind == ModuleItemKind::kNettypeDecl;
  return {.kind = DeclaresNoData(item.kind) ? SymbolKind::kNoData
                                            : SymbolKind::kOther,
          .type = kIsNettype ? &item.typedef_type : nullptr,
          .written_dims = &kNoDims,
          .where = &scope};
}

}  // namespace

void DeclareOther(std::string_view name, NameScope& scope) {
  scope.names.insert_or_assign(name, ValueSymbol{});
}

void DeclareData(std::string_view name, const DataType& type,
                 const std::vector<Expr*>& dims, NameScope& scope) {
  scope.names.insert_or_assign(name, DataSymbol(type, dims, scope));
}

const NameScope* CallerOf(const NameScope* scope) {
  const NameScope* at = scope;
  while (at->outer != nullptr && at->members == nullptr) at = at->outer;
  return at->outer == nullptr ? scope : at->outer;
}

const NameScope& BodyAround(const NameScope& scope) {
  const NameScope* body = &scope;
  while (body->owner == nullptr && body->module == nullptr &&
         body->outer != nullptr) {
    body = body->outer;
  }
  return *body;
}

bool IsAutomaticBody(const NameScope& body) {
  if (body.owner != nullptr) {
    return body.owner->is_automatic || body.outer->cls != nullptr;
  }
  return body.module != nullptr && body.module->is_automatic;
}

void DeclareFormals(const std::vector<FunctionArg>& formals, NameScope& scope) {
  for (const FunctionArg& formal : formals) {
    DeclareData(formal.name, formal.data_type, formal.unpacked_dims, scope);
    scope.names[formal.name].is_variable = true;
  }
}

void DeclareResult(const ModuleItem& function, NameScope& scope) {
  if (function.kind == ModuleItemKind::kFunctionDecl) {
    scope.names.insert_or_assign(
        function.name, DataSymbol(function.return_type, kNoDims, scope));
    scope.names[function.name].is_variable = true;
  }
}

ValueScopes::ValueScopes(const CompilationUnit& unit) {
  for (const PackageDecl* package : unit.packages) {
    NameScope& scope = package_scopes_.emplace_back();
    scope.package = package->name;
    DeclareItems(package->items, scope);
    scope.referred_to = &package->names_referred_to;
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
                                const NameScope& outer) const {
  NameScope& scope = modules_[&decl];
  scope.outer = &outer;
  scope.module = &decl;
  DeclareParamPorts(decl, scope);
  const bool kIsChecker = decl.decl_kind == ModuleDeclKind::kChecker;
  for (const auto* ports : {&decl.ports, &decl.port_expr_objects}) {
    for (const PortDecl& port : *ports) {
      if (port.is_explicit_named) continue;
      DeclareData(port.name, port.data_type, port.unpacked_dims, scope);
      scope.names[port.name].is_variable = !kIsChecker;
      scope.names[port.name].is_checker_formal = kIsChecker;
      DeclareEnumConstants(port.data_type, scope);
    }
  }
  DeclareItems(decl.items, scope);
}

void ValueScopes::DeclareClassMember(const ClassMember& member,
                                     NameScope& scope) const {
  switch (member.kind) {
    case ClassMemberKind::kProperty:
      DeclareEnumConstants(member.data_type, scope);
      DeclareData(member.name, member.data_type, member.unpacked_dims, scope);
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

void ValueScopes::DeclareClass(const ClassDecl& cls, NameScope& scope) const {
  ValueSymbol symbol;
  symbol.kind = SymbolKind::kClass;
  symbol.cls = &cls;
  symbol.where = &scope;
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

void ValueScopes::DeclareItem(const ModuleItem& item, NameScope& scope) const {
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
      DeclareData(item.name, item.data_type, item.unpacked_dims, scope);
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
      scope.names[item.inst_name] = {.kind = SymbolKind::kInstance,
                                     .dims = item.inst_dims.size(),
                                     .where = &scope,
                                     .module = item.inst_module,
                                     .instance = &item};
      break;
    default:
      if (!item.name.empty() && item.method_class.empty()) {
        scope.names.try_emplace(item.name, OtherSymbol(item, scope));
      }
      break;
  }
}

void ValueScopes::DeclareItems(const std::vector<ModuleItem*>& items,
                               NameScope& scope) const {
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
                               NameScope& scope) const {
  for (const Stmt* stmt : stmts) {
    if (stmt->kind == StmtKind::kBlockItemDecl ||
        (stmt->kind == StmtKind::kVarDecl && stmt->var_is_param)) {
      DeclareItem(*stmt->decl_item, scope);
    } else if (stmt->kind == StmtKind::kVarDecl) {
      DeclareEnumConstants(stmt->var_decl_type, scope);
      DeclareData(stmt->var_name, stmt->var_decl_type, stmt->var_unpacked_dims,
                  scope);
      ValueSymbol& variable = scope.names[stmt->var_name];
      variable.is_variable = true;
      variable.is_automatic =
          stmt->var_is_automatic ||
          (!stmt->var_is_static && IsAutomaticBody(BodyAround(scope)));
      variable.declared_at = stmt->range.start;
    }
  }
}

NameScope& ValueScopes::OpenLocals(const NameScope& outer) {
  return locals_.emplace_back(NameScope{&outer});
}

const NameScope& ValueScopes::KeepLocals(NameScope& opened) {
  if (!opened.names.empty() || !opened.wildcards.empty() ||
      opened.statement != nullptr || opened.owner != nullptr) {
    return opened;
  }
  const NameScope& outer = *opened.outer;
  locals_.pop_back();
  return outer;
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

const NameScope& ValueScopes::MembersOf(const ScopedValue& object) const {
  return object.inside == nullptr ? ClassScope(*object.cls) : *object.inside;
}

ScopedValue ValueScopes::ClassOfSymbol(
    const ValueSymbol& symbol, const AppliedArguments& arguments) const {
  if (symbol.kind == SymbolKind::kType) return TypeHeldBy(symbol);
  ScopedValue value;
  value.cls = symbol.cls;
  TakeArguments(symbol, arguments, value);
  return value;
}

const ClassDecl* ValueScopes::ClassNamed(std::string_view name,
                                         const NameScope& scope) const {
  const ValueSymbol kNamed = Find(name, scope);
  return kNamed.kind == SymbolKind::kClass
             ? kNamed.cls
             : ClassOfSymbol(kNamed, {kNoArguments, scope}).cls;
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
      reference.referent = {
          .cls = kNamed.cls,
          .std_class = kNamed.std_class,
          .inside = kNamed.cls == nullptr ? nullptr : kNamed.inside};
    }
  }
}

ScopedValue ValueScopes::BaseValueOf(const NameScope& members) const {
  const ClassDecl& cls = *members.cls;
  DataType base;
  base.kind = DataTypeKind::kNamed;
  base.type_name = cls.base_class;
  base.scope_name = cls.base_class_scope;
  const std::vector<DataType>& given = cls.base_class_type_params;
  if (members.is_bound ||
      std::ranges::none_of(given, [&members](const DataType& type) {
        return members.names.contains(FirstNameOnPath(type));
      })) {
    base.type_params = given;
  }
  const auto [kAt, kFresh] = resolving_.emplace(nullptr, &members);
  if (!kFresh) return {};
  ScopedValue value = Resolve(base, kNoDims, *members.outer);
  resolving_.erase(kAt);
  if (value.given == &base.type_params) {
    value.given = &given;
    value.given_in = &members;
  }
  return value;
}

ScopedValue ValueScopes::BaseAbove(const NameScope& members,
                                   BaseClassClimb& climb) const {
  const bool kEnds =
      members.cls->base_class.empty() || climb.NeverEnds(members);
  return kEnds ? ScopedValue{} : BaseValueOf(members);
}

ScopedValue ValueScopes::StdBaseOf(const ScopedValue& object,
                                   std::string_view method) const {
  ScopedValue at = object;
  BaseClassClimb climb;
  while (at.cls != nullptr) {
    const NameScope& members = MembersOf(at);
    if (members.names.contains(method)) return {};
    at = BaseAbove(members, climb);
  }
  return at;
}

ScopedValue ValueScopes::ObjectReachedBy(std::string_view name,
                                         const NameScope& scope) const {
  const NameScope* at = &scope;
  while (at != nullptr && at->cls == nullptr && FindHere(name, *at) == nullptr)
    at = at->outer;
  return ObjectOfClass(at);
}

const ValueSymbol& ValueScopes::UnknownMember() {
  static const ValueSymbol kUnknown;
  return kUnknown;
}

const ValueSymbol* ValueScopes::FindInClass(std::string_view name,
                                            const NameScope& members) const {
  if (members.header_of != nullptr && !members.names.contains(name))
    return FindInClass(name, ClassScope(*members.header_of));
  const NameScope* at = &members;
  BaseClassClimb climb;
  while (!climb.NeverEnds(*at)) {
    const auto kFound = at->names.find(name);
    if (kFound != at->names.end()) return &kFound->second;
    if (at->cls->base_class.empty()) return nullptr;
    const ScopedValue kBase = BaseValueOf(*at);
    if (kBase.overridable) return &UnknownMember();
    if (kBase.cls == nullptr) {
      return StdClassLacks(kBase.std_class, name) ? nullptr : &UnknownMember();
    }
    at = &MembersOf(kBase);
  }
  return &UnknownMember();
}

const ValueSymbol* ValueScopes::FindHere(std::string_view name,
                                         const NameScope& scope) const {
  const auto kFound = scope.names.find(name);
  if (kFound != scope.names.end()) return &kFound->second;
  const bool kOpen =
      scope.listed == nullptr || std::ranges::contains(*scope.listed, name);
  if (scope.cls != nullptr && kOpen) {
    const ValueSymbol* member =
        FindInClass(name, scope.members == nullptr ? scope : *scope.members);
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
          const bool kEvery = each.package_name == "*" || each.is_wildcard;
          const bool kFrom =
              each.package_name == "*" || each.package_name == import.package;
          return kFrom && (kEvery ? package.referred_to->contains(name)
                                  : each.item_name == name);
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

ValueSymbol ValueScopes::FindType(std::string_view name, SourceLoc used_at,
                                  const NameScope& scope) const {
  for (const NameScope* at = &scope; at != nullptr; at = at->outer) {
    const auto kTypedef = at->typedefs_named_at.find(name);
    if (used_at.IsValid() && kTypedef != at->typedefs_named_at.end() &&
        PrecedesInText(used_at, kTypedef->second))
      continue;
    if (const ValueSymbol* found = FindHere(name, *at)) return *found;
  }
  return {};
}

ValueSymbol ValueScopes::FindScoped(std::string_view prefix,
                                    std::string_view name,
                                    const AppliedArguments& arguments) const {
  const ScopedValue kClass =
      ClassOfSymbol(Find(prefix, arguments.where), arguments);
  if (kClass.cls != nullptr) return MemberOfClass(kClass, name);
  const ValueSymbol* found =
      FindHere(name, prefix == "$unit" ? unit_scope_ : PackageScope(prefix));
  return found == nullptr ? ValueSymbol{} : *found;
}

ValueSymbol ValueScopes::SymbolNamedBy(const Expr& e,
                                       const NameScope& scope) const {
  if (e.kind == ExprKind::kIdentifier) {
    return e.scope_prefix.empty() ? Find(e.text, scope)
                                  : FindScoped(e.scope_prefix, e.text,
                                               {kNoArguments, scope, true});
  }
  const std::vector<DataType> kGiven = SpecializationArguments(*e.lhs);
  const AppliedArguments kArguments{kGiven, scope, !e.lhs->has_param_spec};
  if (e.lhs->kind == ExprKind::kIdentifier && e.lhs->scope_prefix.empty()) {
    return FindScoped(e.lhs->text, e.rhs->text, kArguments);
  }
  return MemberOfClass(ClassOfSymbol(SymbolNamedBy(*e.lhs, scope), kArguments),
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
        kHolder.cls != nullptr ? FindInClass(e.rhs->text, MembersOf(kHolder))
        : kHolder.inside != nullptr ? FindHere(e.rhs->text, *kHolder.inside)
                                    : nullptr;
    if (found != nullptr) symbol = *found;
  }
  return symbol.kind == SymbolKind::kFunction ? symbol.function : nullptr;
}

ValueSymbol ValueScopes::MemberOfClass(const ScopedValue& object,
                                       std::string_view name) const {
  const ValueSymbol* found =
      object.cls == nullptr ? nullptr : FindInClass(name, MembersOf(object));
  return found == nullptr ? ValueSymbol{} : *found;
}

ScopedValue ValueScopes::Resolve(const DataType& type,
                                 const std::vector<Expr*>& dims,
                                 const NameScope& where) const {
  const auto [kAt, kFresh] = resolving_.emplace(&type, &where);
  if (!kFresh) return {};
  ScopedValue value = ResolveNames(type, where);
  resolving_.erase(kAt);
  value.dims += dims.size();
  std::vector<UnpackedDimension> outer;
  outer.reserve(value.dims);
  for (const Expr* dim : dims) outer.push_back({dim, &where});
  value.unpacked.insert(value.unpacked.begin(), outer.begin(), outer.end());
  return value;
}

const Expr* ValueScopes::OperatorOperandOf(const DataType& type,
                                           const NameScope& where) const {
  const Expr* reference = type.type_ref_expr;
  if (reference != nullptr && (reference->kind == ExprKind::kTypeRef ||
                               type.written_type_ref != nullptr))
    return reference;
  const bool kHoldsAnInnerName =
      type.written_type_ref != nullptr && type.kind == DataTypeKind::kNamed &&
      FindQualified(type, where).kind == SymbolKind::kOther;
  return kHoldsAnInnerName ? type.written_type_ref : nullptr;
}

ScopedValue ValueScopes::ResolveNames(const DataType& type,
                                      const NameScope& where) const {
  if (type.specialized_from != nullptr)
    return ResolveNames(*type.specialized_from, where);
  ScopedValue value;
  value.where = &where;
  if (const Expr* reference = OperatorOperandOf(type, where)) {
    value = TypeReferredTo(*reference, where);
  } else if (type.type_ref_expr != nullptr) {
    value = ValueOf(*type.type_ref_expr, where);
  } else if (type.kind != DataTypeKind::kNamed) {
    value.kind = type.kind;
    value.members = &type.struct_members;
    value.written = &type;
    value.inside = InterfaceNamed(type, where);
    if (WritesAStructure(type)) AddPackedDimensions(type, where, value);
  } else {
    value = ResolveName(type, where);
  }
  return value;
}

ValueSymbol ValueScopes::FindQualified(const DataType& type,
                                       const NameScope& where) const {
  const std::vector<std::string_view> kNames = NamesOnPath(type);
  if (kNames.size() == 1) return FindType(kNames[0], type.name_loc, where);
  ValueSymbol found =
      FindScoped(kNames[0], kNames[1], ArgumentsOfScope(type, 0, where));
  for (std::size_t i = 2; i < kNames.size(); ++i) {
    found = MemberOfClass(
        ClassOfSymbol(found, ArgumentsOfScope(type, i - 1, where)), kNames[i]);
  }
  return found;
}

void ValueScopes::TakeGiven(const ValueSymbol& named, const DataType& type,
                            const NameScope& where, ScopedValue& value) const {
  if (named.kind == SymbolKind::kClass || named.kind == SymbolKind::kOther) {
    value.given = &type.type_params;
    value.given_in = &where;
  }
  const auto kScope = std::ranges::find_last(
      type.specialized_scopes, type.scope_name, &DataType::type_name);
  if (kScope.empty()) return;
  HandOnGivenOfObject(Resolve(kScope.front(), kNoDims, where), type.type_name,
                      value);
}

const PackedOver* ValueScopes::AddPackedOver(const DataType& type,
                                             const NameScope& where,
                                             const PackedOver* inner) const {
  return &packed_over_
              .insert_or_assign({&type, &where},
                                PackedOver{&type, &where, inner})
              .first->second;
}

void ValueScopes::AddPackedDimensions(const DataType& type,
                                      const NameScope& where,
                                      ScopedValue& value) const {
  if (type.packed_dim_left == nullptr) return;
  value.packed += 1 + type.extra_packed_dims.size();
  value.packed_over = AddPackedOver(type, where, value.packed_over);
}

const DataType& ValueScopes::TypeWrittenFor(const StructMember& member) const {
  const auto [kAt, kFresh] = member_types_.try_emplace(&member);
  if (kFresh) {
    kAt->second = MemberWrittenType(member);
    if (member.nested_type == nullptr)
      kAt->second.name_loc = member.type_name_loc;
    kAt->second.type_params = member.type_params;
  }
  return kAt->second;
}

ScopedValue ValueScopes::ResolveName(const DataType& type,
                                     const NameScope& where) const {
  const ValueSymbol kNamed = FindQualified(type, where);
  ScopedValue value = TypeOfSymbol(kNamed, type.type_name);
  AddPackedDimensions(type, where, value);
  const bool kOfTheScope =
      type.scope_param_assignment_written && !type.param_assignment_written;
  TakeArguments(kNamed, {kOfTheScope ? kNoArguments : type.type_params, where},
                value);
  value.type_name = type.type_name;
  TakeGiven(kNamed, type, where, value);
  return value;
}

ScopedValue ValueScopes::TypeOfSymbol(const ValueSymbol& named,
                                      std::string_view written) const {
  ScopedValue value;
  if (named.kind == SymbolKind::kType) {
    value = TypeHeldBy(named);
  } else {
    value.cls = named.cls;
    if (named.cls == nullptr) value.inside = ModuleNamed(written);
    if (named.constant == ConstantKind::kNone) value.std_class = written;
  }
  value.overridable |= named.is_overridable;
  return value;
}

ScopedValue ValueScopes::TypeHeldBy(const ValueSymbol& symbol) const {
  return symbol.type == nullptr
             ? symbol.value
             : Resolve(*symbol.type, *symbol.written_dims, *symbol.where);
}

ScopedValue ValueScopes::TypeOf(const DataType& type,
                                const NameScope& scope) const {
  return Resolve(type, kNoDims, scope);
}

ScopedValue ValueScopes::TypeNamedBy(const Expr& prefix,
                                     const NameScope& scope) const {
  const Expr* last =
      prefix.kind == ExprKind::kMemberAccess ? prefix.rhs : &prefix;
  const ValueSymbol kNamed = SymbolNamedBy(prefix, scope);
  ScopedValue value = TypeOfSymbol(kNamed, last->text);
  const auto [kWritten, kFresh] = written_arguments_.try_emplace(&prefix);
  if (kFresh) kWritten->second = SpecializationArguments(prefix);
  const std::vector<DataType>& given = kWritten->second;
  TakeArguments(kNamed, {given, scope, !prefix.has_param_spec}, value);
  if (kNamed.kind == SymbolKind::kClass && prefix.has_param_spec) {
    value.given = &given;
    value.given_in = &scope;
  }
  return value;
}

ScopedValue ValueScopes::ValueBehindScope(const Expr& name,
                                          const NameScope& scope) const {
  ScopedValue holder = TypeNamedBy(*name.lhs, scope);
  const bool kOfAProcess =
      holder.cls == nullptr && holder.std_class == "process";
  if (kOfAProcess && name.rhs->text == "self") return holder;
  ScopedValue value = ValueOfSymbol(SymbolNamedBy(name, scope));
  HandOnGivenOfObject(holder, name.rhs->text, value);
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
    value = Resolve(*symbol.type, *symbol.written_dims, *symbol.where);
  } else {
    value.dims = symbol.dims;
    value.inside = InstanceNamed(symbol);
  }
  value.mode = symbol.mode;
  return value;
}

std::optional<ScopedValue> ValueScopes::StructMemberOf(
    const ScopedValue& holder, std::string_view name) const {
  const auto kFound =
      std::ranges::find(*holder.members, name, &StructMember::name);
  if (kFound == holder.members->end()) return std::nullopt;
  ScopedValue value =
      Resolve(TypeWrittenFor(*kFound), kFound->unpacked_dims, *holder.where);
  HandOnGiven(WrittenIn(*holder.where, holder), holder.instance, value);
  return value;
}

std::optional<ScopedValue> ValueScopes::MemberOf(const ScopedValue& holder,
                                                 std::string_view name) const {
  if (holder.dims != 0) return std::nullopt;
  const ValueSymbol* found = nullptr;
  if (holder.cls != nullptr) {
    found = FindInClass(name, MembersOf(holder));
  } else if (holder.inside != nullptr) {
    found = FindHere(name, *holder.inside);
  } else if (holder.members != nullptr) {
    return StructMemberOf(holder, name);
  }
  if (found == nullptr) return std::nullopt;
  ScopedValue value = ValueOfSymbol(*found);
  HandOnGivenOfObject(holder, name, value);
  return value;
}

}  // namespace delta
