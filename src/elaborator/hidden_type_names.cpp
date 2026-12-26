#include "elaborator/hidden_type_names.h"

#include <algorithm>
#include <cstddef>
#include <functional>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "parser/member_type.h"

namespace delta {

namespace {

void PutBeforeName(const std::vector<std::string_view>& path, DataType& type) {
  type.scope_name = path.back();
  type.outer_scope_names.assign(path.begin(), path.end() - 1);
}

bool Encloses(const NameScope& outer, const NameScope* inner) {
  while (inner != nullptr && inner != &outer) inner = inner->outer;
  return inner != nullptr;
}

std::string_view NameOfItem(const ModuleItem* item) {
  if (item->kind == ModuleItemKind::kClassDecl) return item->class_decl->name;
  return item->kind == ModuleItemKind::kModuleInst ? item->inst_name
                                                   : item->name;
}

bool RenamesPlainly(const TypeDefinition& hiding) {
  return hiding.item->unpacked_dims.empty() &&
         hiding.type->packed_dim_left == nullptr;
}

class HiddenTypeNames {
 public:
  HiddenTypeNames(const TypeDefinitions& definitions, TypeNameWalk& walk,
                  const ScopeNames& names, Arena& arena)
      : definitions_(definitions), walk_(walk), names_(names), arena_(arena) {}

  void Name() {
    for (const TypeDefinition& definition : definitions_.All()) {
      hiding_ = &definition;
      unnamed_.clear();
      if (MeetsUnnamed(definition)) TakeUnnamed(definition);
    }
  }

 private:
  using Use = std::function<bool(DataType&)>;

  bool AnyMember(StructMember& member, const Use& use) {
    DataType type = TypeOfMember(member);
    const std::size_t kBefore = paths_written_;
    const bool kFound = AnyUse(type, use);
    if (paths_written_ != kBefore) SetMember(member, type);
    return kFound;
  }

  void SetMember(StructMember& member, const DataType& type) {
    ApplyMemberType(member, type);
    const bool kWhole = type.kind == DataTypeKind::kStruct ||
                        type.kind == DataTypeKind::kUnion ||
                        type.kind == DataTypeKind::kEnum ||
                        type.type_ref_expr != nullptr;
    member.nested_type = kWhole ? arena_.Create<DataType>(type) : nullptr;
  }

  bool AnyUse(DataType& type, const Use& use) {
    bool found = use(type);
    for (StructMember& member : type.struct_members)
      found |= AnyMember(member, use);
    for (DataType& given : type.type_params) found |= AnyUse(given, use);
    for (DataType& scope : type.specialized_scopes) {
      for (DataType& given : scope.type_params) found |= AnyUse(given, use);
    }
    return found;
  }

  bool IsHidden(const DataType& type, const TypeDefinition& writer) {
    if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty() ||
        type.type_name != hiding_->name)
      return false;
    const NamedType kNamed = walk_.NamedIn(type, writer);
    return kNamed.scope != nullptr && kNamed.definition != hiding_;
  }

  bool MeetsUnnamed(const TypeDefinition& definition) {
    const auto [kAt, kFresh] = unnamed_.try_emplace(&definition, false);
    if (!kFresh) return kAt->second;
    const bool kMet = AnyUse(*definition.type, [&](DataType& type) {
      return LeavesUnnamed(type, definition);
    });
    unnamed_[&definition] = kMet;
    return kMet;
  }

  bool LeavesUnnamed(DataType& type, const TypeDefinition& writer) {
    const DataType& written = *walk_.Written(type);
    if (!IsHidden(written, writer)) {
      const NamedType kNamed = walk_.NamedIn(written, writer);
      return kNamed.definition != nullptr && MeetsUnnamed(*kNamed.definition);
    }
    const std::vector<std::string_view> kPath =
        PathTo(walk_.NamedIn(written, writer));
    if (kPath.empty()) return true;
    TakeWritten(written, type);
    PutBeforeName(kPath, type);
    ++paths_written_;
    return false;
  }

  static void TakeWritten(const DataType& written, DataType& type) {
    if (&written == &type) return;
    const std::string_view kGivenTo = type.param_arg_name;
    type = written;
    type.param_arg_name = kGivenTo;
  }

  std::vector<std::string_view> PathTo(const NamedType& named) const {
    const bool kIsParameter =
        !named.is_class &&
        (named.definition == nullptr || named.definition->is_parameter);
    if (kIsParameter) return {};
    std::vector<std::string_view> path;
    const NameScope* at = named.scope;
    for (; at->cls != nullptr; at = at->outer) {
      if (!at->cls->params.empty()) return {};
      path.insert(path.begin(), at->cls->name);
    }
    const auto kName = names_.find(at);
    if (kName == names_.end()) return {};
    path.insert(path.begin(), kName->second);
    return path;
  }

  void TakeUnnamed(const TypeDefinition& hiding) {
    if (hiding.item == nullptr) {
      TakeType(*hiding.type, hiding.type->operand_unpacked_dims, hiding);
    } else if (!TakeType(*hiding.type, hiding.item->unpacked_dims, hiding) &&
               RenamesPlainly(hiding)) {
      Drop(hiding);
    }
  }

  bool TakeType(DataType& type, std::vector<Expr*>& dims,
                const TypeDefinition& written_in) {
    const TypeDefinition* writer = &written_in;
    if (NeedsOuterType(type, *writer)) {
      writer = TakeOuterType(type, dims, *writer);
      if (writer == nullptr) return false;
    }
    for (StructMember& member : type.struct_members) {
      DataType of_member = TypeOfMember(member);
      if (TakeType(of_member, member.unpacked_dims, *writer))
        SetMember(member, of_member);
    }
    for (DataType& given : type.type_params)
      TakeType(given, given.operand_unpacked_dims, *writer);
    return true;
  }

  bool NeedsOuterType(const DataType& type, const TypeDefinition& writer) {
    const DataType& written = *walk_.Written(type);
    if (IsHidden(written, writer)) return true;
    const NamedType kNamed = walk_.NamedIn(written, writer);
    if (kNamed.definition == nullptr) return false;
    return MeetsUnnamed(*kNamed.definition) ||
           walk_.NamedIn(written, *hiding_).definition != kNamed.definition;
  }

  const TypeDefinition* TakeOuterType(DataType& type, std::vector<Expr*>& dims,
                                      const TypeDefinition& written_in) {
    DataType taken = *walk_.Written(type);
    std::vector<Expr*> taken_dims = dims;
    const TypeDefinition* writer = &written_in;
    const TypeDefinition* read_in = writer;
    for (NamedType named = walk_.NamedIn(taken, *writer); IsReadHere(named);
         named = walk_.NamedIn(taken, *writer)) {
      writer = named.definition;
      taken = WithElementType(taken, *walk_.Written(*writer->type));
      taken_dims.insert(taken_dims.end(), writer->item->unpacked_dims.begin(),
                        writer->item->unpacked_dims.end());
      if (ReadsTheSame(taken, *writer)) {
        TakeWritten(taken, type);
        dims = taken_dims;
        read_in = writer;
      }
    }
    return IsHidden(taken, *writer) ? nullptr : read_in;
  }

  bool ReadsTheSame(const DataType& taken, const TypeDefinition& writer) {
    if (Encloses(*writer.scope, hiding_->scope))
      return !IsHidden(taken, writer);
    return taken.kind != DataTypeKind::kNamed && taken.struct_members.empty();
  }

  bool IsReadHere(const NamedType& named) const {
    if (named.definition == nullptr || named.definition->is_parameter ||
        IsInterfaceBased(*named.definition))
      return false;
    const NameScope* at = named.scope;
    while (at != nullptr && !Encloses(*at, hiding_->scope)) {
      if (at->cls != nullptr && !at->cls->params.empty()) return false;
      at = at->outer;
    }
    return true;
  }

  static void Drop(const TypeDefinition& hiding) {
    if (hiding.class_members != nullptr) {
      std::erase_if(*hiding.class_members, [&hiding](const ClassMember* m) {
        return m->typedef_item == hiding.item;
      });
    } else if (hiding.block_items != nullptr &&
               std::ranges::count(*hiding.block_items, hiding.name,
                                  NameOfItem) == 1) {
      std::erase(*hiding.block_items, hiding.item);
    }
  }

  const TypeDefinitions& definitions_;
  TypeNameWalk& walk_;
  const ScopeNames& names_;
  Arena& arena_;
  const TypeDefinition* hiding_ = nullptr;
  std::size_t paths_written_ = 0;
  std::unordered_map<const TypeDefinition*, bool> unnamed_;
};

}  // namespace

void NameHiddenTypes(const TypeDefinitions& definitions, TypeNameWalk& walk,
                     const ScopeNames& names, Arena& arena) {
  HiddenTypeNames(definitions, walk, names, arena).Name();
}

}  // namespace delta
