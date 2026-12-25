#include "elaborator/pending_generate.h"

#include <algorithm>
#include <iterator>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/elaborator_helpers.h"
#include "parser/ast_module.h"

namespace delta {

static std::unordered_set<std::string_view> NamesInstantiatedAmong(
    const std::vector<PendingGenerate>& nested) {
  std::unordered_set<std::string_view> among;
  for (const PendingGenerate& entry : nested) {
    const ModuleDecl& decl = *entry.item->nested_module_decl;
    std::unordered_set<std::string_view> names;
    CollectInstantiatedNames(decl.items, names);
    names.erase(decl.name);
    among.merge(names);
  }
  return among;
}

std::vector<PendingGenerate> TakePendingBatch(
    std::vector<PendingGenerate>& pending) {
  auto rest = std::stable_partition(
      pending.begin(), pending.end(), [](const PendingGenerate& entry) {
        return entry.item->kind != ModuleItemKind::kNestedModuleDecl;
      });
  if (rest == pending.begin()) {
    const std::unordered_set<std::string_view> kNamed =
        NamesInstantiatedAmong(pending);
    rest = std::stable_partition(
        pending.begin(), pending.end(), [&](const PendingGenerate& entry) {
          return !kNamed.contains(entry.item->nested_module_decl->name);
        });
    if (rest == pending.begin()) ++rest;
  }
  std::vector<PendingGenerate> batch(std::make_move_iterator(pending.begin()),
                                     std::make_move_iterator(rest));
  pending.erase(pending.begin(), rest);
  return batch;
}

}  // namespace delta
