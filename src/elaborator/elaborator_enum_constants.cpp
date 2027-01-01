#include "elaborator/elaborator_enum_constants.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <span>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/unit_param_values.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {
namespace {

constexpr size_t kScratchBlockSize = 256;

struct EnumMemberFolder {
  const ScopeMap& scope;
  Arena& arena;
  int64_t next_val = 0;
  std::vector<RtlirEnumMember> members = {};

  void Emit(std::string_view name) {
    members.push_back({name, next_val});
    ++next_val;
  }

  void EmitIndexed(std::string_view base, int64_t index) {
    auto s = std::format("{}{}", base, index);
    auto* p = arena.AllocString(s.c_str(), s.size());
    Emit(std::string_view{p, s.size()});
  }

  void EmitInclusiveRange(std::string_view name, int64_t n, int64_t m) {
    int step = (m >= n) ? 1 : -1;
    for (auto i = n;; i += step) {
      EmitIndexed(name, i);
      if (i == m) break;
    }
  }

  void EmitDeclared(const EnumMember& member) {
    if (!member.range_start) {
      Emit(member.name);
      return;
    }
    auto n = ConstEvalInt(member.range_start, scope).value_or(0);
    if (member.range_end) {
      EmitInclusiveRange(member.name, n,
                         ConstEvalInt(member.range_end, scope).value_or(0));
    } else {
      for (int64_t i = 0; i < n; ++i) EmitIndexed(member.name, i);
    }
  }
};

void VisitEnumTypes(const DataType& type, const std::string& path,
                    const EnumTypeVisitor& fn) {
  if (TakesATypeDeclaredElsewhere(type)) return;
  if (type.kind == DataTypeKind::kEnum) fn(path, type);
  for (const auto& sm : type.struct_members) {
    if (sm.nested_type == nullptr) continue;
    std::string member_path =
        path.empty() ? std::string(sm.name) : path + "." + std::string(sm.name);
    VisitEnumTypes(*sm.nested_type, member_path, fn);
  }
}

void AddEnumConstantNames(const DataType& type, const ScopeMap& scope,
                          std::unordered_set<std::string>& names) {
  for (const auto& m : type.enum_members) {
    for (std::string& name : EnumMemberDeclaredNames(m, scope)) {
      names.insert(std::move(name));
    }
  }
}

bool DeclaresConstant(const DataType& enumeration, std::string_view name,
                      const ScopeMap& scope) {
  return std::ranges::any_of(
      enumeration.enum_members, [name, &scope](const EnumMember& member) {
        return member.range_start == nullptr
                   ? member.name == name
                   : std::ranges::contains(
                         EnumMemberDeclaredNames(member, scope), name);
      });
}

EnumTypeVisitor EnumDeclaring(std::string_view name, const ScopeMap& scope,
                              const DataType*& found) {
  return [name, &scope, &found](std::string_view, const DataType& type) {
    if (DeclaresConstant(type, name, scope)) found = &type;
  };
}

std::unordered_set<std::string> NamesDeclaredBefore(
    std::span<ModuleItem* const> items, const ModuleItem* until,
    const ScopeMap& scope) {
  std::unordered_set<std::string> names;
  for (const auto* item : items) {
    if (item == until) break;
    if (item->kind == ModuleItemKind::kParamDecl) names.emplace(item->name);
    if (item->kind == ModuleItemKind::kImportDecl)
      names.emplace(item->import_item.item_name);
    ForEachEnumTypeOfItem(item, [&](std::string_view, const DataType& type) {
      AddEnumConstantNames(type, scope, names);
    });
  }
  return names;
}

}  // namespace

bool TakesATypeDeclaredElsewhere(const DataType& type) {
  return type.taken_through_port ||
         (type.written_type_ref != nullptr &&
          type.written_type_ref->type_value == nullptr);
}

const std::vector<EnumMember>& EnumMembersWrittenIn(const DataType& type) {
  static const std::vector<EnumMember> kNone;
  return TakesATypeDeclaredElsewhere(type) ? kNone : type.enum_members;
}

bool LiteralHasXZ(std::string_view txt) {
  auto apos = txt.find('\'');
  if (apos == std::string_view::npos) return false;
  return txt.substr(apos + 1).find_first_of("xXzZ") != std::string_view::npos;
}

bool ExprContainsXZ(const Expr* e) {
  if (!e) return false;
  if ((e->kind == ExprKind::kIntegerLiteral ||
       e->kind == ExprKind::kUnbasedUnsizedLiteral) &&
      LiteralHasXZ(e->text)) {
    return true;
  }
  if (ExprContainsXZ(e->lhs)) return true;
  if (ExprContainsXZ(e->rhs)) return true;
  for (const auto* elem : e->elements) {
    if (ExprContainsXZ(elem)) return true;
  }
  return ExprContainsXZ(e->repeat_count);
}

void ForEachEnumTypeIn(const DataType& type, const EnumTypeVisitor& fn) {
  VisitEnumTypes(type, "", fn);
}

void ForEachEnumTypeOfItem(const ModuleItem* item, const EnumTypeVisitor& fn) {
  ForEachEnumTypeIn(TypeWrittenIn(*item), fn);
}

void ForEachEnumTypeOfMember(const ClassMember& member,
                             const EnumTypeVisitor& fn) {
  if (member.kind == ClassMemberKind::kProperty)
    ForEachEnumTypeIn(member.data_type, fn);
  if (member.typedef_item != nullptr)
    ForEachEnumTypeIn(member.typedef_item->typedef_type, fn);
}

void ForEachEnumTypeOfClass(const ClassDecl& cls, const EnumTypeVisitor& fn) {
  for (const DataType& type : cls.param_types) ForEachEnumTypeIn(type, fn);
  for (const ClassMember* member : cls.members)
    ForEachEnumTypeOfMember(*member, fn);
}

const DataType* EnumDeclaringConstantOfItems(std::span<ModuleItem* const> items,
                                             std::string_view name,
                                             const ScopeMap& scope) {
  const DataType* found = nullptr;
  const EnumTypeVisitor kFind = EnumDeclaring(name, scope, found);
  for (const ModuleItem* item : items) ForEachEnumTypeOfItem(item, kFind);
  return found;
}

const DataType* EnumDeclaringConstantOfClass(const ClassDecl& cls,
                                             std::string_view name,
                                             const ScopeMap& scope) {
  const DataType* found = nullptr;
  ForEachEnumTypeOfClass(cls, EnumDeclaring(name, scope, found));
  return found;
}

std::vector<RtlirEnumMember> FoldEnumMembers(
    const std::vector<EnumMember>& decl_members, const ScopeMap& scope,
    Arena& arena) {
  ScopeMap with_earlier_members = scope;
  EnumMemberFolder folder{with_earlier_members, arena};
  for (const auto& member : decl_members) {
    if (member.value) {
      folder.next_val = ConstEvalInt(member.value, with_earlier_members)
                            .value_or(folder.next_val);
    }
    const size_t kFirstEmitted = folder.members.size();
    folder.EmitDeclared(member);
    for (size_t i = kFirstEmitted; i < folder.members.size(); ++i)
      folder.members[i].written = member.value;
    if (ExprContainsXZ(member.value) && !member.range_start) {
      folder.members.back().xz_value = member.value;
      continue;
    }
    for (size_t i = kFirstEmitted; i < folder.members.size(); ++i) {
      BindDeclaredConstant(with_earlier_members, folder.members[i].name,
                           folder.members[i].value);
    }
  }
  return std::move(folder.members);
}

EnumTypeVisitor BindingLabelsIn(ScopeMap& scope) {
  return [&scope](std::string_view, const DataType& enumeration) {
    Arena scratch(kScratchBlockSize);
    for (const RtlirEnumMember& label :
         FoldEnumMembers(enumeration.enum_members, scope, scratch)) {
      BindDeclaredConstant(scope, InternedConstantName(label.name),
                           label.value);
    }
  };
}

std::vector<std::string> EnumMemberDeclaredNames(const EnumMember& member,
                                                 const ScopeMap& scope) {
  bool bounds_fold = member.range_start == nullptr ||
                     (ConstEvalInt(member.range_start, scope).has_value() &&
                      (member.range_end == nullptr ||
                       ConstEvalInt(member.range_end, scope).has_value()));
  if (!bounds_fold) return {std::string(member.name)};
  Arena scratch(kScratchBlockSize);
  EnumMemberFolder folder{scope, scratch};
  folder.EmitDeclared(member);
  std::vector<std::string> names;
  names.reserve(folder.members.size());
  for (const auto& m : folder.members) names.emplace_back(m.name);
  return names;
}

std::vector<RtlirEnumMember> BindEnumConstantsOfItem(const ModuleItem* item,
                                                     ScopeMap& scope,
                                                     Arena& arena) {
  std::vector<RtlirEnumMember> bound;
  ForEachEnumTypeOfItem(item, [&](std::string_view, const DataType& type) {
    for (RtlirEnumMember& m :
         FoldEnumMembers(type.enum_members, scope, arena)) {
      BindDeclaredConstant(scope, m.name, m.value);
      m.enumeration = &type;
      bound.push_back(m);
    }
  });
  return bound;
}

void BindImportConstants(std::span<ModuleItem* const> items,
                         const ModuleItem* imp, const ScopeMap& cu_param_scope,
                         ScopeMap& scope) {
  if (imp->kind != ModuleItemKind::kImportDecl) return;
  const ImportItem& item = imp->import_item;
  std::string prefix = std::string(item.package_name) + ".";
  if (!item.is_wildcard) {
    auto it = cu_param_scope.find(prefix + std::string(item.item_name));
    if (it != cu_param_scope.end()) scope[item.item_name] = it->second;
    return;
  }
  std::unordered_set<std::string> own = NamesDeclaredBefore(items, imp, scope);
  for (const auto& [kKey, kValue] : cu_param_scope) {
    if (kKey.substr(0, prefix.size()) != prefix) continue;
    std::string_view name = kKey.substr(prefix.size());
    if (name.find('.') != std::string_view::npos ||
        own.count(std::string(name)) != 0)
      continue;
    scope[name] = kValue;
  }
}

namespace {

struct ExportedConstant {
  std::string_view origin;
  std::string name;
};

bool DeclaresItsOwn(const PackageDecl& pkg, std::string_view name) {
  return std::ranges::contains(pkg.items, name, &ModuleItem::name);
}

std::vector<std::string> ConstantNamesOf(std::string_view origin,
                                         const ScopeMap& cu_param_scope) {
  std::vector<std::string> names;
  const std::string kPrefix = std::string(origin) + ".";
  for (const auto& [kKey, kValue] : cu_param_scope) {
    if (kKey.starts_with(kPrefix))
      names.emplace_back(kKey.substr(kPrefix.size()));
  }
  ImportItem every;
  every.package_name = origin;
  every.is_wildcard = true;
  for (std::string_view name : UnitParamNamesImported(every))
    names.emplace_back(name);
  return names;
}

void AddConstantsImportedBy(
    const ImportItem& imp, const ScopeMap& cu_param_scope,
    const std::unordered_set<std::string_view>& referenced,
    std::vector<ExportedConstant>& exported) {
  if (!imp.is_wildcard) {
    exported.push_back(
        {.origin = imp.package_name, .name = std::string(imp.item_name)});
    return;
  }
  for (std::string& name : ConstantNamesOf(imp.package_name, cu_param_scope)) {
    if (referenced.contains(name))
      exported.push_back({.origin = imp.package_name, .name = std::move(name)});
  }
}

std::vector<ExportedConstant> ConstantsExportedBy(
    const PackageDecl& pkg, const ScopeMap& cu_param_scope) {
  std::vector<ExportedConstant> exported;
  auto add_imports_from = [&](std::string_view origin) {
    for (const ModuleItem* item : pkg.items) {
      const ImportItem& imp = item->import_item;
      const bool kFrom = origin == "*" || imp.package_name == origin;
      if (item->kind == ModuleItemKind::kImportDecl && kFrom)
        AddConstantsImportedBy(imp, cu_param_scope, pkg.names_referred_to,
                               exported);
    }
  };
  for (const ModuleItem* item : pkg.items) {
    if (item->kind != ModuleItemKind::kExportDecl) continue;
    const ImportItem& ex = item->import_item;
    if (ex.is_wildcard) {
      add_imports_from(ex.package_name);
    } else {
      exported.push_back(
          {.origin = ex.package_name, .name = std::string(ex.item_name)});
    }
  }
  return exported;
}

}  // namespace

std::vector<std::string> ConstantNamesExportedBy(
    const PackageDecl& pkg, const ScopeMap& cu_param_scope) {
  std::vector<std::string> names;
  for (ExportedConstant& constant : ConstantsExportedBy(pkg, cu_param_scope)) {
    if (!DeclaresItsOwn(pkg, constant.name))
      names.push_back(std::move(constant.name));
  }
  return names;
}

void RecordPackageExportConstants(const PackageDecl& pkg,
                                  ScopeMap& cu_param_scope, Arena& arena) {
  for (const ExportedConstant& constant :
       ConstantsExportedBy(pkg, cu_param_scope)) {
    if (DeclaresItsOwn(pkg, constant.name)) continue;
    RecordUnitParamExport(pkg.name, constant.origin, constant.name);
    const std::string kFrom =
        std::format("{}.{}", constant.origin, constant.name);
    auto it = cu_param_scope.find(kFrom);
    if (it == cu_param_scope.end()) continue;
    const int64_t kValue = it->second;
    const auto kReading = RecordedTwoStateReading(cu_param_scope, kFrom);
    const std::string_view kTo = *arena.Create<std::string>(
        std::format("{}.{}", pkg.name, constant.name));
    cu_param_scope[kTo] = kValue;
    SetTwoStateReading(cu_param_scope, kTo, kReading);
  }
}

}  // namespace delta
