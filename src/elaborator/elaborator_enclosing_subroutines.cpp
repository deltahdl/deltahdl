#include "elaborator/elaborator_enclosing_subroutines.h"

#include <algorithm>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "elaborator/elaborator_helpers.h"
#include "elaborator/subroutine_names.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"

namespace delta {

bool IsSubroutineItem(const ModuleItem& item) {
  return item.kind == ModuleItemKind::kTaskDecl ||
         item.kind == ModuleItemKind::kFunctionDecl ||
         item.kind == ModuleItemKind::kDpiImport ||
         item.kind == ModuleItemKind::kDpiExport;
}

bool InterfaceDeclaresSubroutine(const CompilationUnit& unit,
                                 std::string_view iface,
                                 std::string_view name) {
  bool declares = false;
  for (const ModuleDecl* decl : unit.interfaces) {
    if (decl->name != iface) continue;
    for (const ModuleItem* item : decl->items) {
      if (IsSubroutineItem(*item) && item->name == name) declares = true;
    }
  }
  return declares;
}

using Items = std::vector<ModuleItem*>;

static void CollectGenerateBodies(const ModuleItem& construct,
                                  std::vector<const Items*>& bodies) {
  for (const ModuleItem* branch = &construct; branch != nullptr;
       branch = branch->gen_else) {
    bodies.push_back(&branch->gen_body);
    for (const GenerateCaseItem& alternative : branch->gen_case_items) {
      bodies.push_back(&alternative.body);
    }
  }
}

static bool Instantiates(const Items& items, std::string_view child) {
  std::unordered_set<std::string_view> children;
  CollectInstantiatedNames(items, children);
  return children.contains(child);
}

static void CollectScopeChainSubroutines(
    const Items& items, std::string_view child,
    std::unordered_set<std::string_view>& names) {
  std::vector<const Items*> bodies;
  for (const ModuleItem* item : items) {
    if (IsSubroutineItem(*item)) names.insert(item->name);
    if (IsGenerateConstruct(item->kind)) CollectGenerateBodies(*item, bodies);
  }
  for (const Items* body : bodies) {
    if (Instantiates(*body, child)) {
      CollectScopeChainSubroutines(*body, child, names);
    }
  }
}

std::unordered_set<std::string_view> EnclosingSubroutineNames(
    const CompilationUnit& unit, std::string_view module) {
  std::unordered_set<std::string_view> names;
  std::unordered_set<std::string_view> reached{module};
  std::vector<std::string_view> work{module};
  while (!work.empty()) {
    const std::string_view kChild = work.back();
    work.pop_back();
    for (const ModuleDecl* parent : unit.modules) {
      std::unordered_set<std::string_view> children;
      CollectInstantiatedNames(parent->items, children);
      if (!children.contains(kChild) || !reached.insert(parent->name).second) {
        continue;
      }
      CollectScopeChainSubroutines(parent->items, kChild, names);
      work.push_back(parent->name);
    }
  }
  return names;
}

static bool CollectEnclosingImports(const std::vector<ModuleItem*>& items,
                                    const ModuleDecl& nested,
                                    EnclosingImports& out) {
  const auto kLeading =
      std::find_if(items.begin(), items.end(), [&](const ModuleItem* item) {
        return item->kind == ModuleItemKind::kNestedModuleDecl &&
               (item->nested_module_decl == &nested ||
                CollectEnclosingImports(item->nested_module_decl->items, nested,
                                        out));
      });
  if (kLeading == items.end()) return false;
  for (auto it = items.begin(); it != items.end(); ++it) {
    if ((*it)->kind != ModuleItemKind::kImportDecl) continue;
    if (it < kLeading) {
      out.above.push_back(*it);
    } else if (!(*it)->import_item.is_wildcard) {
      out.explicit_below.push_back(*it);
    }
  }
  return true;
}

EnclosingImports EnclosingImportsOf(const CompilationUnit& unit,
                                    const ModuleDecl& decl) {
  EnclosingImports imports;
  for (const std::vector<ModuleDecl*>* decls :
       {&unit.modules, &unit.interfaces, &unit.programs}) {
    for (const ModuleDecl* outer : *decls) {
      if (CollectEnclosingImports(outer->items, decl, imports)) return imports;
    }
  }
  return imports;
}

}  // namespace delta
