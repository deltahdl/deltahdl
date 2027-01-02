#include "simulator/sim_context_name_tables.h"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "common/packed_range.h"
#include "common/source_loc.h"
#include "elaborator/rtlir_typedef_facts.h"
#include "elaborator/type_eval.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "parser/expr_substitute.h"
#include "simulator/sim_context_types.h"
#include "simulator/sync_objects.h"
#include "simulator/variable.h"

namespace delta {

void DeclaredNameTables::RegisterFunction(std::string_view name,
                                          ModuleItem* item) {
  functions_[name] = item;
}

ModuleItem* DeclaredNameTables::FindFunction(std::string_view name) {
  auto it = functions_.find(name);
  return (it != functions_.end()) ? it->second : nullptr;
}

void DeclaredNameTables::PushFunctionScope(std::vector<ModuleItem*> functions) {
  function_scopes_.push_back(std::move(functions));
}

void DeclaredNameTables::PopFunctionScope() { function_scopes_.pop_back(); }

ModuleItem* DeclaredNameTables::FindScopedFunction(
    std::string_view name) const {
  for (auto scope = function_scopes_.rbegin(); scope != function_scopes_.rend();
       ++scope) {
    for (ModuleItem* func : *scope) {
      if (func->name == name) return func;
    }
  }
  return nullptr;
}

void DeclaredNameTables::RegisterGenBlockSubroutineScope(
    std::string_view key, GenBlockSubroutineScope scope) {
  gen_block_subroutine_scopes_[key] = std::move(scope);
}

const GenBlockSubroutineScope* DeclaredNameTables::FindGenBlockSubroutineScope(
    std::string_view key) const {
  auto it = gen_block_subroutine_scopes_.find(key);
  return (it != gen_block_subroutine_scopes_.end()) ? &it->second : nullptr;
}

static std::string ScopeMemberKey(std::string_view scope,
                                  std::string_view name) {
  return std::string(scope) + "::" + std::string(name);
}

void DeclaredNameTables::RegisterGenBlockSubroutine(
    std::string_view block_scope, GenBlockSubroutine subroutine) {
  std::string key = ScopeMemberKey(block_scope, subroutine.func->name);
  gen_block_subroutines_[std::move(key)] = std::move(subroutine);
}

const GenBlockSubroutine* DeclaredNameTables::FindGenBlockSubroutine(
    std::string_view block_scope, std::string_view name) const {
  auto it = gen_block_subroutines_.find(ScopeMemberKey(block_scope, name));
  return it != gen_block_subroutines_.end() ? &it->second : nullptr;
}

void DeclaredNameTables::RegisterImportedSubroutine(std::string_view scope,
                                                    ModuleItem* item) {
  imported_subroutines_.try_emplace(ScopeMemberKey(scope, item->name), item);
}

ModuleItem* DeclaredNameTables::FindImportedSubroutine(
    std::string_view scope, std::string_view name) const {
  auto it = imported_subroutines_.find(ScopeMemberKey(scope, name));
  return it != imported_subroutines_.end() ? it->second : nullptr;
}

void DeclaredNameTables::RegisterLetDecl(std::string_view name,
                                         ModuleItem* item) {
  let_decls_[name] = item;
}

ModuleItem* DeclaredNameTables::FindLetDecl(std::string_view name) {
  std::string scoped;
  auto it = let_decls_.find(UnitKeyIn(let_decls_, name, scoped));
  return (it != let_decls_.end()) ? it->second : nullptr;
}

void DeclaredNameTables::RegisterLetHome(const ModuleItem* let,
                                         const LetHome& home) {
  let_homes_[let] = home;
}

const LetHome* DeclaredNameTables::FindLetHome(const ModuleItem* let) const {
  const auto kHome = let_homes_.find(let);
  return kHome == let_homes_.end() ? nullptr : &kHome->second;
}

void DeclaredNameTables::RegisterSequenceDecl(std::string_view name,
                                              ModuleItem* item) {
  sequence_decls_[name] = item;
}

ModuleItem* DeclaredNameTables::FindSequenceDecl(std::string_view name) {
  auto it = sequence_decls_.find(name);
  return (it != sequence_decls_.end()) ? it->second : nullptr;
}

void DeclaredNameTables::RegisterPropertyDecl(std::string_view name,
                                              ModuleItem* item) {
  property_decls_[name] = item;
}

ModuleItem* DeclaredNameTables::FindPropertyDecl(std::string_view name) {
  auto it = property_decls_.find(name);
  return (it != property_decls_.end()) ? it->second : nullptr;
}

void DeclaredNameTables::RegisterSequenceInstanceEndpoint(
    const Expr* instance, std::string_view ep_name) {
  sequence_instance_eps_[instance] = ep_name;
}

std::string_view DeclaredNameTables::FindSequenceInstanceEndpoint(
    const Expr* instance) const {
  auto it = sequence_instance_eps_.find(instance);
  return (it != sequence_instance_eps_.end()) ? it->second : std::string_view{};
}

bool DeclaredNameTables::ConsumeSequenceMatch(std::string_view ep_name,
                                              uint64_t matched_ticks,
                                              uint64_t now) {
  if (matched_ticks == UINT64_MAX || matched_ticks > now) return false;
  auto it = sequence_match_reads_.find(ep_name);
  if (it == sequence_match_reads_.end()) {
    sequence_match_reads_.emplace(ep_name, now);
    return true;
  }
  if (it->second >= matched_ticks && it->second != now) return false;
  it->second = now;
  return true;
}

void DeclaredNameTables::RegisterCheckerActuals(std::string inst_prefix,
                                                ActualsByFormal actuals) {
  checker_actuals_[std::move(inst_prefix)] = std::move(actuals);
}

const ActualsByFormal* DeclaredNameTables::CheckerActuals(
    const std::string& inst_prefix) const {
  auto it = checker_actuals_.find(inst_prefix);
  return it == checker_actuals_.end() ? nullptr : &it->second;
}

void DeclaredNameTables::RecordEndpointLocals(
    std::string_view ep_name, uint64_t at, std::vector<MatchLocals> matches) {
  EndpointMatches& entry = endpoint_locals_[std::string(ep_name)];
  entry.at = at;
  entry.matches = std::move(matches);
}

const std::vector<DeclaredNameTables::MatchLocals>*
DeclaredNameTables::EndpointLocals(std::string_view ep_name,
                                   uint64_t at) const {
  auto it = endpoint_locals_.find(std::string(ep_name));
  if (it == endpoint_locals_.end() || it->second.at != at) return nullptr;
  return &it->second.matches;
}

void DeclaredNameTables::RegisterRealVariable(std::string_view name) {
  real_vars_.insert(name);
}

bool DeclaredNameTables::IsRealVariable(std::string_view name) const {
  return real_vars_.count(name) != 0;
}

void DeclaredNameTables::RegisterImportedName(std::string_view name) {
  imported_names_.insert(name);
}

bool DeclaredNameTables::IsImportedName(std::string_view name) const {
  if (imported_names_.count(name) != 0) return true;
  size_t bracket = name.find('[');
  return bracket != std::string_view::npos &&
         imported_names_.count(name.substr(0, bracket)) != 0;
}

void DeclaredNameTables::RegisterBlockVariable(std::string_view name) {
  block_variables_.insert(name);
}

bool DeclaredNameTables::IsBlockVariable(std::string_view name) const {
  return block_variables_.count(name) != 0;
}

void DeclaredNameTables::RegisterBlockParamOverride(std::string_view prefix,
                                                    const Stmt* decl,
                                                    Expr* init) {
  block_param_overrides_[{std::string(prefix), decl}] = init;
}

Expr* DeclaredNameTables::BlockParamOverride(std::string_view prefix,
                                             const Stmt* decl) const {
  auto it = block_param_overrides_.find({std::string(prefix), decl});
  return it == block_param_overrides_.end() ? nullptr : it->second;
}

void DeclaredNameTables::RegisterSubroutinePackage(const ModuleItem* subroutine,
                                                   std::string_view pkg) {
  subroutine_packages_[subroutine] = pkg;
}

std::string_view DeclaredNameTables::SubroutinePackage(
    const ModuleItem* subroutine) const {
  auto it = subroutine_packages_.find(subroutine);
  return it != subroutine_packages_.end() ? it->second : std::string_view{};
}

void DeclaredNameTables::RegisterStaticFrameOwner(const ModuleItem* subroutine,
                                                  std::string_view owner) {
  static_frame_owners_[subroutine] = owner;
  owned_subroutines_.push_back(subroutine);
}

std::string_view DeclaredNameTables::StaticFrameOwner(
    const ModuleItem* subroutine) const {
  auto it = static_frame_owners_.find(subroutine);
  return it != static_frame_owners_.end() ? it->second : std::string_view{};
}

void DeclaredNameTables::RegisterGenBlockSubroutineDepth(
    const ModuleItem* subroutine, size_t depth) {
  gen_block_subroutine_depths_[subroutine] = depth;
}

size_t DeclaredNameTables::GenBlockSubroutineDepth(
    const ModuleItem* subroutine) const {
  auto it = gen_block_subroutine_depths_.find(subroutine);
  return it != gen_block_subroutine_depths_.end() ? it->second : 0;
}

void DeclaredNameTables::RegisterPackageImport(std::string_view pkg,
                                               std::string_view imported,
                                               std::string_view item) {
  package_imports_[pkg].push_back({imported, item});
}

std::vector<std::string> DeclaredNameTables::PackageScopedKeys(
    std::string_view pkg, std::string_view name) const {
  std::vector<std::string> keys;
  keys.push_back(std::string(pkg) + "." + std::string(name));
  auto it = package_imports_.find(pkg);
  if (it == package_imports_.end()) return keys;
  for (const PackageImport& imp : it->second) {
    if (imp.item != "*" && imp.item != name) continue;
    keys.push_back(std::string(imp.imported) + "." + std::string(name));
  }
  return keys;
}

std::vector<std::string> GenerateBlockKeys(
    std::string_view inst_prefix, const std::vector<std::string>& gen_prefixes,
    std::string_view name) {
  std::vector<std::string> keys;
  keys.reserve(gen_prefixes.size());
  for (auto it = gen_prefixes.rbegin(); it != gen_prefixes.rend(); ++it) {
    keys.push_back(std::string(inst_prefix) + *it + std::string(name));
  }
  return keys;
}

void DeclaredNameTables::RegisterNestedDeclScope(std::string_view prefix) {
  nested_decl_scopes_.insert(std::string(prefix));
}

void DeclaredNameTables::RegisterChandleVariable(std::string_view name) {
  chandle_vars_.insert(name);
}

bool DeclaredNameTables::IsChandleVariable(std::string_view name) const {
  return chandle_vars_.count(StorageKeyOrName(name)) != 0;
}

void DeclaredNameTables::RegisterUnboundedParam(std::string_view name) {
  unbounded_params_.insert(name);
}

bool DeclaredNameTables::IsUnboundedParam(std::string_view name) const {
  return unbounded_params_.count(StorageKeyOrName(name)) != 0;
}

void DeclaredNameTables::RegisterEnumType(std::string_view name,
                                          const EnumTypeInfo& info) {
  enum_types_[name] = info;
}

const EnumTypeInfo* DeclaredNameTables::FindEnumType(
    std::string_view name) const {
  std::string scoped;
  auto it = enum_types_.find(UnitKeyIn(enum_types_, name, scoped));
  return (it != enum_types_.end()) ? &it->second : nullptr;
}

void DeclaredNameTables::SetVariableEnumType(std::string_view var_name,
                                             std::string_view type_name) {
  var_enum_types_[var_name] = type_name;
}

const EnumTypeInfo* DeclaredNameTables::GetVariableEnumType(
    std::string_view var_name) const {
  auto it = var_enum_types_.find(var_name);
  if (it == var_enum_types_.end()) return nullptr;
  return FindEnumType(it->second);
}

void DeclaredNameTables::SetStorageEnumType(const Variable* var,
                                            std::string_view type_name) {
  storage_enum_types_[var] = type_name;
}

const EnumTypeInfo* DeclaredNameTables::GetStorageEnumType(
    const Variable* var) const {
  auto it = storage_enum_types_.find(var);
  if (it == storage_enum_types_.end()) return nullptr;
  return FindEnumType(it->second);
}

static bool DeclaresMember(const EnumTypeInfo& info, std::string_view member) {
  for (const EnumMemberInfo& m : info.members) {
    if (m.name == member) return true;
  }
  return false;
}

const EnumTypeInfo* DeclaredNameTables::FindEnumTypeDeclaringMember(
    std::string_view member, std::string_view scope) const {
  const EnumTypeInfo* scoped = nullptr;
  for (const auto& [kKey, kInfo] : enum_types_) {
    if (kInfo.is_reference || !DeclaresMember(kInfo, member)) continue;
    auto sep = kKey.find("::");
    if (!scope.empty()) {
      if (sep != std::string_view::npos && kKey.substr(0, sep) == scope)
        return &kInfo;
      continue;
    }
    if (sep == std::string_view::npos) return &kInfo;
    if (scoped == nullptr) scoped = &kInfo;
  }
  return scoped;
}

bool SameStructType(const StructTypeInfo& a, const StructTypeInfo& b) {
  const auto kPlace = [](const SourceLoc& loc) {
    return std::tie(loc.file_id, loc.line, loc.column);
  };
  return kPlace(a.decl_loc) == kPlace(b.decl_loc) &&
         OriginsAgree(a.origin, b.origin);
}

const StructFieldInfo* FindStructField(const StructTypeInfo* info,
                                       std::string_view name) {
  for (const auto& f : info->fields) {
    if (f.name == name) return &f;
  }
  return nullptr;
}

const StructFieldInfo* ResolveStructField(const StructTypeInfo* info,
                                          std::string_view path,
                                          uint32_t* bit_offset) {
  uint32_t acc = 0;
  while (info) {
    auto dot = path.find('.');
    auto seg = dot == std::string_view::npos ? path : path.substr(0, dot);
    const StructFieldInfo* f = FindStructField(info, seg);
    if (!f) return nullptr;
    acc += f->bit_offset;
    if (dot == std::string_view::npos) {
      *bit_offset = acc;
      return f;
    }
    info = f->nested;
    path = path.substr(dot + 1);
  }
  return nullptr;
}

const StructTypeInfo* HeldLayout(const StructFieldInfo& field) {
  return field.nested != nullptr ? field.nested : field.packed_element;
}

bool HoldsElements(const StructFieldInfo& field) {
  return field.is_dynamic || field.is_assoc || field.elem_count > 0;
}

DataTypeKind StoredMemberKind(const StructFieldInfo& field) {
  return HoldsElements(field) ? DataTypeKind::kLogic : field.type_kind;
}

bool ResolveStructFieldPath(const StructTypeInfo* info, std::string_view path,
                            uint32_t* bit_offset, uint32_t* width,
                            DataTypeKind* out_kind) {
  const StructFieldInfo* f = ResolveStructField(info, path, bit_offset);
  if (f == nullptr) return false;
  *width = f->width;
  *out_kind = StoredMemberKind(*f);
  return true;
}

void DeclaredNameTables::RegisterStructType(std::string_view name,
                                            const StructTypeInfo& info) {
  struct_types_[name] = info;
}

const StructTypeInfo* DeclaredNameTables::FindStructType(
    std::string_view name) const {
  std::string scoped;
  auto it = struct_types_.find(UnitKeyIn(struct_types_, name, scoped));
  return (it != struct_types_.end()) ? &it->second : nullptr;
}

void DeclaredNameTables::SetDeclaredStructType(std::string_view var_name,
                                               std::string_view type_name) {
  var_struct_types_[var_name] = type_name;
}

const StructTypeInfo* DeclaredNameTables::GetDeclaredStructType(
    std::string_view var_name) const {
  auto it = var_struct_types_.find(StorageKeyOrName(var_name));
  if (it == var_struct_types_.end()) return nullptr;
  return FindStructType(it->second);
}

std::string_view DeclaredNameTables::DeclaredStructTypeName(
    std::string_view var_name) const {
  auto it = var_struct_types_.find(StorageKeyOrName(var_name));
  return it != var_struct_types_.end() ? it->second : std::string_view{};
}

void DeclaredNameTables::RegisterTypeWidth(std::string_view name,
                                           uint32_t width) {
  type_widths_[name] = width;
}

uint32_t DeclaredNameTables::FindTypeWidth(std::string_view name) const {
  std::string scoped;
  auto it = type_widths_.find(TypeKeyIn(type_widths_, name, scoped));
  return (it != type_widths_.end()) ? it->second : 0;
}

void DeclaredNameTables::RegisterVariableClassTypeParams(
    std::string_view var, const std::vector<DataType>* params) {
  var_class_type_params_[var] = params;
}

const std::vector<DataType>* DeclaredNameTables::FindVariableClassTypeParams(
    std::string_view var) const {
  auto it = var_class_type_params_.find(StorageKeyOrName(var));
  return (it != var_class_type_params_.end()) ? it->second : nullptr;
}

void DeclaredNameTables::RegisterTypeKind(std::string_view name,
                                          DataTypeKind kind) {
  type_kinds_[name] = kind;
}

DataTypeKind DeclaredNameTables::FindTypeKind(std::string_view name) const {
  std::string scoped;
  auto it = type_kinds_.find(TypeKeyIn(type_kinds_, name, scoped));
  return (it != type_kinds_.end()) ? it->second : DataTypeKind::kNamed;
}

void DeclaredNameTables::RegisterTypeSigned(std::string_view name,
                                            bool is_signed) {
  type_signed_[name] = is_signed;
}

bool DeclaredNameTables::FindTypeSigned(std::string_view name) const {
  std::string scoped;
  auto it = type_signed_.find(TypeKeyIn(type_signed_, name, scoped));
  return it != type_signed_.end() && it->second;
}

void DeclaredNameTables::RegisterTypeRange(std::string_view name,
                                           PackedRange range) {
  type_ranges_[name] = range;
}

void DeclaredNameTables::RegisterInstanceType(
    const std::string& key, const RtlirTypeParamFacts& facts) {
  std::string_view held = *instance_type_keys_.insert(key).first;
  type_widths_[held] = facts.width;
  type_kinds_[held] = facts.kind;
  type_signed_[held] = facts.is_signed;
  if (facts.range) {
    type_ranges_[held] = *facts.range;
  } else {
    type_ranges_.erase(held);
  }
  type_param_actuals_[held] = facts.actual;
}

const DataType* DeclaredNameTables::FindTypeParamActual(
    std::string_view name) const {
  std::string scoped;
  auto it =
      type_param_actuals_.find(TypeKeyIn(type_param_actuals_, name, scoped));
  return (it != type_param_actuals_.end()) ? it->second : nullptr;
}

std::optional<PackedRange> DeclaredNameTables::FindTypeRange(
    std::string_view name) const {
  std::string scoped;
  auto it = type_ranges_.find(TypeKeyIn(type_ranges_, name, scoped));
  if (it == type_ranges_.end()) return std::nullopt;
  return it->second;
}

void DeclaredNameTables::RegisterTypeTarget(std::string_view name,
                                            std::string_view target) {
  type_targets_[name] = target;
}

std::string_view DeclaredNameTables::FindTypeTarget(
    std::string_view name) const {
  std::string scoped;
  auto it = type_targets_.find(UnitKeyIn(type_targets_, name, scoped));
  return (it != type_targets_.end()) ? it->second : std::string_view{};
}

void DeclaredNameTables::RegisterTypeDeclaration(std::string_view name,
                                                 const ModuleItem* item) {
  type_declarations_[name] = item;
}

const DataType* DeclaredNameTables::FindTypeDeclaration(
    std::string_view name) const {
  const ModuleItem* item = FindTypedefItem(name);
  return item != nullptr ? &item->typedef_type : nullptr;
}

std::string_view DeclaredNameTables::FindPackageTypedefKey(
    std::string_view name) const {
  for (const auto& [kKey, kItem] : type_declarations_) {
    if (kKey.size() > name.size() + 2 && kKey.ends_with(name) &&
        kKey.substr(kKey.size() - name.size() - 2, 2) == "::") {
      return kKey;
    }
  }
  return {};
}

const DataType* DeclaredNameTables::PackedTypeBehind(
    const DataType& type) const {
  const DataType* d = &type;
  for (size_t hops = 0;
       d != nullptr && d->kind == DataTypeKind::kNamed &&
       d->packed_dim_left == nullptr && hops <= TypeDeclarationCount();
       ++hops) {
    std::string key;
    if (!d->scope_name.empty()) {
      key += d->scope_name;
      key += "::";
    }
    key += d->type_name;
    d = FindTypeDeclaration(key);
  }
  return d;
}

const ModuleItem* DeclaredNameTables::FindTypedefItem(
    std::string_view name) const {
  std::string scoped;
  auto it =
      type_declarations_.find(UnitKeyIn(type_declarations_, name, scoped));
  return (it != type_declarations_.end()) ? it->second : nullptr;
}

void DeclaredNameTables::RecordTypedefScope(const ModuleItem* item,
                                            std::string_view scope) {
  typedef_scopes_[item] = scope;
}

std::string_view DeclaredNameTables::TypedefScope(
    const ModuleItem* item) const {
  auto it = typedef_scopes_.find(item);
  return it != typedef_scopes_.end() ? it->second : std::string_view{};
}

void DeclaredNameTables::RecordTypedefOfTop(const ModuleItem* item) {
  typedefs_of_top_.insert(item);
}

bool DeclaredNameTables::IsTypedefOfTop(const ModuleItem* item) const {
  return typedefs_of_top_.contains(item);
}

void DeclaredNameTables::RegisterImportedTypeName(std::string_view seen,
                                                  std::string_view declared,
                                                  bool replaces) {
  if (replaces) {
    imported_type_names_[seen] = declared;
  } else {
    imported_type_names_.try_emplace(seen, declared);
  }
}

std::string_view DeclaredNameTables::FindImportedTypeName(
    std::string_view seen) const {
  auto it = imported_type_names_.find(seen);
  return it != imported_type_names_.end() ? it->second : std::string_view{};
}

size_t DeclaredNameTables::TypeDeclarationCount() const {
  return type_declarations_.size();
}

void DeclaredNameTables::BindSemaphoreHandle(const Variable* var,
                                             SemaphoreObject* sem) {
  semaphore_handles_[var] = sem;
}

SemaphoreObject* DeclaredNameTables::SemaphoreOfHandle(
    const Variable* var) const {
  auto it = semaphore_handles_.find(var);
  return (it != semaphore_handles_.end()) ? it->second : nullptr;
}

uint64_t DeclaredNameTables::RegisterEventIdentity(Variable* event) {
  auto identity = static_cast<uint64_t>(reinterpret_cast<uintptr_t>(event));
  event_identities_[identity] = event;
  return identity;
}

Variable* DeclaredNameTables::EventOfIdentity(uint64_t identity) const {
  auto it = event_identities_.find(identity);
  return it != event_identities_.end() ? it->second : nullptr;
}

void DeclaredNameTables::RecordContainedSemaphore(SemaphoreObject* sem) {
  if (sem != nullptr) contained_semaphores_[SyncObjectIdentity(sem)] = sem;
}

SemaphoreObject* DeclaredNameTables::ContainedSemaphore(
    uint64_t identity) const {
  auto it = contained_semaphores_.find(identity);
  return it != contained_semaphores_.end() ? it->second : nullptr;
}

void DeclaredNameTables::RecordContainedMailbox(MailboxObject* mbx) {
  if (mbx != nullptr) contained_mailboxes_[SyncObjectIdentity(mbx)] = mbx;
}

std::vector<const MailboxObject*> DeclaredNameTables::HeldMailboxes() const {
  std::vector<const MailboxObject*> held;
  held.reserve(mailbox_handles_.size() + contained_mailboxes_.size());
  for (const auto& [kVar, kMbx] : mailbox_handles_) held.push_back(kMbx);
  for (const auto& [kIdentity, kMbx] : contained_mailboxes_)
    held.push_back(kMbx);
  return held;
}

MailboxObject* DeclaredNameTables::ContainedMailbox(uint64_t identity) const {
  auto it = contained_mailboxes_.find(identity);
  return it != contained_mailboxes_.end() ? it->second : nullptr;
}

void DeclaredNameTables::BindMailboxHandle(const Variable* var,
                                           MailboxObject* mbx) {
  mailbox_handles_[var] = mbx;
}

MailboxObject* DeclaredNameTables::MailboxOfHandle(const Variable* var) const {
  auto it = mailbox_handles_.find(var);
  return (it != mailbox_handles_.end()) ? it->second : nullptr;
}

void DeclaredNameTables::RegisterInstanceType(std::string_view prefix,
                                              std::string_view type) {
  instance_types_[std::string(prefix)] = std::string(type);
}

void DeclaredNameTables::RegisterInstanceConfig(std::string_view prefix,
                                                std::string_view config) {
  instance_configs_[std::string(prefix)] = std::string(config);
}

std::string_view DeclaredNameTables::FindInstanceConfig(
    std::string_view prefix) const {
  auto it = instance_configs_.find(std::string(prefix));
  return it != instance_configs_.end() ? std::string_view(it->second)
                                       : std::string_view{};
}

std::string_view DeclaredNameTables::FindInstanceType(
    std::string_view prefix) const {
  auto it = instance_types_.find(std::string(prefix));
  return (it != instance_types_.end()) ? std::string_view(it->second)
                                       : std::string_view{};
}

std::string DeclaredNameTables::InstantiatingPrefix(
    std::string_view prefix) const {
  std::string parent(prefix);
  while (!parent.empty()) {
    parent.pop_back();
    auto dot = parent.rfind('.');
    parent =
        dot == std::string::npos ? std::string() : parent.substr(0, dot + 1);
    std::string key = parent;
    if (!key.empty()) key.pop_back();
    if (!FindInstanceType(key).empty()) break;
  }
  return parent;
}

void DeclaredNameTables::RegisterInstanceGenBlocks(
    std::string_view prefix, std::vector<std::string> blocks) {
  instance_gen_blocks_[std::string(prefix)] = std::move(blocks);
}

std::vector<std::string> DeclaredNameTables::InstanceGenBlocks(
    std::string_view prefix) const {
  auto it = instance_gen_blocks_.find(std::string(prefix));
  return it != instance_gen_blocks_.end() ? it->second
                                          : std::vector<std::string>{};
}

std::vector<std::string> DeclaredNameTables::NestedDeclOuterScopes(
    std::string_view prefix) const {
  std::vector<std::string> scopes;
  std::string scope(prefix);
  while (!scope.empty() && nested_decl_scopes_.count(scope) != 0) {
    scope = InstantiatingPrefix(scope);
    scopes.push_back(scope);
  }
  return scopes;
}

void DeclaredNameTables::RegisterInstancePath(std::string_view prefix,
                                              std::string path) {
  std::string_view key = prefix;
  if (key.ends_with('.')) key.remove_suffix(1);
  instance_keys_by_path_[path] = std::string(key);
  instance_paths_[std::string(prefix)] = std::move(path);
}

std::string_view DeclaredNameTables::FindInstanceKeyOfPath(
    std::string_view path) const {
  auto it = instance_keys_by_path_.find(std::string(path));
  return (it != instance_keys_by_path_.end()) ? std::string_view(it->second)
                                              : std::string_view{};
}

void DeclaredNameTables::RegisterInterfacePortInstance(
    std::string_view port_key, std::string instance_key) {
  interface_port_instances_[std::string(port_key)] = std::move(instance_key);
}

std::string_view DeclaredNameTables::FindInterfacePortInstance(
    std::string_view port_key) const {
  auto it = interface_port_instances_.find(std::string(port_key));
  return (it != interface_port_instances_.end()) ? std::string_view(it->second)
                                                 : std::string_view{};
}

std::string_view DeclaredNameTables::FindInstancePath(
    std::string_view prefix) const {
  auto it = instance_paths_.find(std::string(prefix));
  return (it != instance_paths_.end()) ? std::string_view(it->second)
                                       : std::string_view{};
}

void DeclaredNameTables::RegisterTopModule(std::string_view name) {
  if (top_module_names_.empty()) first_top_module_ = std::string(name);
  top_module_names_.insert(std::string(name));
}

bool DeclaredNameTables::IsTopModule(std::string_view name) const {
  return top_module_names_.count(std::string(name)) != 0;
}

std::string DeclaredNameTables::PrefixAround(const std::string& prefix) {
  const std::size_t kInstance = prefix.find_last_of('.', prefix.size() - 2);
  return kInstance == std::string::npos ? std::string()
                                        : prefix.substr(0, kInstance + 1);
}

bool DeclaredNameTables::IsInstanceOf(std::string_view prefix,
                                      std::string_view module) const {
  return FindInstanceType(prefix.substr(0, prefix.find_last_of('.'))) == module;
}

void DeclaredNameTables::RegisterParallelTop(std::string_view name) {
  parallel_top_names_.insert(std::string(name));
}

bool DeclaredNameTables::IsParallelTop(std::string_view name) const {
  return parallel_top_names_.contains(std::string(name));
}

std::string DeclaredNameTables::RootedStorageKey(std::string_view rest) const {
  std::size_t dot = rest.find('.');
  if (dot == std::string_view::npos) return std::string(rest);
  std::string_view head = rest.substr(0, dot);
  if (!IsParallelTop(head) && IsTopModule(head)) {
    return std::string(rest.substr(dot + 1));
  }
  return std::string(rest);
}

uint64_t DeclaredNameTables::VirtualInterfaceHandle(std::string_view scope) {
  auto it = vi_instance_handles_.find(std::string(scope));
  if (it != vi_instance_handles_.end()) return it->second;
  vi_instance_scopes_.emplace_back(scope);
  uint64_t handle = vi_instance_scopes_.size();
  vi_instance_handles_[std::string(scope)] = handle;
  return handle;
}

std::string_view DeclaredNameTables::VirtualInterfaceScope(
    uint64_t handle) const {
  if (handle == 0 || handle > vi_instance_scopes_.size()) return {};
  return vi_instance_scopes_[handle - 1];
}

void DeclaredNameTables::RegisterVirtualInterfaceVar(Variable* v) {
  v->is_virtual_interface = true;
}

bool DeclaredNameTables::IsVirtualInterfaceVar(const Variable* v) const {
  return v && v->is_virtual_interface;
}

bool DeclaredNameTables::VirtualInterfaceIsBound(const Variable* v) const {
  return !VirtualInterfaceBinding(v).empty();
}

std::string_view DeclaredNameTables::VirtualInterfaceBinding(
    const Variable* v) const {
  if (!IsVirtualInterfaceVar(v)) return {};
  return VirtualInterfaceScope(v->value.ToUint64());
}

void DeclaredNameTables::DeclareForkjoinTask(std::string_view key) {
  forkjoin_tasks_[std::string(key)];
}

void DeclaredNameTables::AddForkjoinDefinition(std::string_view key,
                                               std::string_view definition) {
  forkjoin_tasks_[std::string(key)].push_back(definition);
}

const std::vector<std::string_view>* DeclaredNameTables::FindForkjoinTask(
    std::string_view key) const {
  auto it = forkjoin_tasks_.find(std::string(key));
  return it != forkjoin_tasks_.end() ? &it->second : nullptr;
}

const Stmt* DeclaredNameTables::FindForkjoinCall(const Expr* call) const {
  auto it = forkjoin_calls_.find(call);
  return it != forkjoin_calls_.end() ? it->second : nullptr;
}

void DeclaredNameTables::RecordForkjoinCall(const Expr* call,
                                            const Stmt* fork) {
  forkjoin_calls_[call] = fork;
}

void DeclaredNameTables::RegisterModportExpression(std::string key,
                                                   ModportExpressionPort port) {
  modport_expressions_[std::move(key)] = std::move(port);
}

const ModportExpressionPort* DeclaredNameTables::FindModportExpression(
    std::string_view key) const {
  auto it = modport_expressions_.find(std::string(key));
  return it != modport_expressions_.end() ? &it->second : nullptr;
}

const Stmt* DeclaredNameTables::FindModportExpressionNba(
    const Stmt* stmt, const ModportExpressionPort* port) const {
  auto it = modport_expression_nbas_.find({stmt, port});
  return it != modport_expression_nbas_.end() ? it->second : nullptr;
}

void DeclaredNameTables::RecordModportExpressionNba(
    const Stmt* stmt, const ModportExpressionPort* port, const Stmt* nba) {
  modport_expression_nbas_[{stmt, port}] = nba;
}

}  // namespace delta
