#include "elaborator/second_type_names.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/type_name_marks.h"
#include "elaborator/type_name_paths.h"
#include "elaborator/type_name_walk.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

template <typename Entry, typename ItemOf>
void PutBehind(const ModuleItem* declaration, Entry* added, std::size_t front,
               std::vector<Entry*>& list, const ItemOf& item_of) {
  const auto kDeclared =
      declaration == nullptr
          ? list.end()
          : std::ranges::find_if(list, [&](const Entry* entry) {
              return item_of(*entry) == declaration;
            });
  list.insert(kDeclared == list.end()
                  ? list.begin() + static_cast<std::ptrdiff_t>(front)
                  : kDeclared + 1,
              added);
}

}  // namespace

std::string_view SecondTypeNames::Of(const NamedType& named,
                                     std::string_view name) {
  const auto [kAt, kFresh] = given_.try_emplace({named.seen_in, name});
  if (!kFresh) return kAt->second;
  ModuleItem* second = Declare(named, name);
  kAt->second = second->name;
  stand_for_.emplace(second->name, named);
  const bool kIsDeclaredHere =
      named.seen_in == named.scope && named.definition != nullptr;
  declared_.push_back(
      {.second = second,
       .first = kIsDeclaredHere ? named.definition->item : nullptr,
       .scope = named.seen_in});
  return kAt->second;
}

void SecondTypeNames::PutInPlace() {
  for (const Declared& declared : declared_) PutInPlace(declared);
  declared_.clear();
}

void SecondTypeNames::PutInPlace(const Declared& declared) {
  const DeclaringList& list = lists_.at(declared.scope);
  ModuleItem* second = declared.second;
  if (list.class_members != nullptr) {
    auto* member = arena_.Create<ClassMember>();
    member->kind = ClassMemberKind::kTypedef;
    member->loc = second->loc;
    member->name = second->name;
    member->typedef_item = second;
    PutBehind(declared.first, member, 0, *list.class_members,
              [](const ClassMember& m) { return m.typedef_item; });
  } else if (list.stmts != nullptr) {
    auto* stmt = arena_.Create<Stmt>();
    stmt->kind = StmtKind::kBlockItemDecl;
    stmt->range.start = second->loc;
    stmt->decl_item = second;
    PutBehind(declared.first, stmt, 0, *list.stmts,
              [](const Stmt& s) { return s.decl_item; });
  } else {
    const std::size_t kFront =
        list.items_above_ports == nullptr ? 0 : *list.items_above_ports;
    PutBehind(declared.first, second, kFront, *list.items,
              [](const ModuleItem& item) { return &item; });
  }
}

const NamedType* SecondTypeNames::StandsFor(
    std::string_view second_name) const {
  const auto kFound = stand_for_.find(second_name);
  return kFound == stand_for_.end() ? nullptr : &kFound->second;
}

ModuleItem* SecondTypeNames::Declare(const NamedType& named,
                                     std::string_view name) {
  auto* second = arena_.Create<ModuleItem>();
  second->kind = ModuleItemKind::kTypedef;
  second->name = *arena_.Create<std::string>(
      std::format("{}{}{}", name, kSecondNameMark, stand_for_.size()));
  second->typedef_type.kind = DataTypeKind::kNamed;
  second->typedef_type.type_name = name;
  if (named.definition != nullptr) second->loc = named.definition->loc;
  const std::vector<std::string_view> kPath = PathTo(named, names_);
  second->is_second_name = true;
  second->typedef_type.names_class = named.is_class && kPath.empty();
  if (!kPath.empty()) PutBeforeName(kPath, second->typedef_type);
  return second;
}

}  // namespace delta
