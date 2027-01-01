#include "elaborator/labelled_blocks.h"

#include <string_view>
#include <vector>

#include "elaborator/elaborator_items_internal.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"

namespace delta {

namespace {

void AddLabelled(const ModuleItem& construct, std::string_view name,
                 std::vector<LabelledBlock>& found);

void AddAlternative(const std::vector<ModuleItem*>& body, bool has_begin_end,
                    bool is_named, std::string_view name,
                    std::vector<LabelledBlock>& found) {
  if (IsDirectlyNestedBlock(body, has_begin_end)) {
    AddLabelled(*body[0], name, found);
  } else if (is_named) {
    found.push_back({.items = &body});
  }
}

void AddLabelled(const ModuleItem& construct, std::string_view name,
                 std::vector<LabelledBlock>& found) {
  const bool kIsNamed = !construct.name_is_generated && construct.name == name;
  if (construct.kind == ModuleItemKind::kGenerateFor) {
    if (kIsNamed) {
      found.push_back({.items = &construct.gen_body,
                       .index = construct.gen_init->lhs->text,
                       .is_loop = true});
    }
    return;
  }
  if (construct.kind == ModuleItemKind::kGenerateIf) {
    AddAlternative(construct.gen_body, construct.gen_body_has_begin_end,
                   kIsNamed, name, found);
  }
  for (const GenerateCaseItem& arm : construct.gen_case_items) {
    AddAlternative(arm.body, arm.has_begin_end,
                   !arm.name_is_generated && arm.label == name, name, found);
  }
  if (construct.gen_else != nullptr)
    AddLabelled(*construct.gen_else, name, found);
}

}  // namespace

std::vector<LabelledBlock> BlocksLabelled(const ModuleItem& construct,
                                          std::string_view name) {
  std::vector<LabelledBlock> found;
  AddLabelled(construct, name, found);
  return found;
}

}  // namespace delta
