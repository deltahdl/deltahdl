#include "elaborator/reached_object.h"

#include <algorithm>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/design_name_lookup.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/labelled_blocks.h"
#include "elaborator/rtlir.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

ObjectFinder::ObjectFinder(const RtlirModule& mod, PathSources sources)
    : mod_(mod), sources_(std::move(sources)) {}

bool ObjectFinder::AppendSteps(const Expr* path,
                               std::vector<Step>& steps) const {
  if (path->kind == ExprKind::kSelect) {
    const std::optional<int64_t> kIndex =
        ConstEvalInt(path->index, sources_.constants);
    if (!kIndex || !AppendSteps(path->base, steps)) return false;
    steps.back().selects += std::format("[{}]", *kIndex);
    return true;
  }
  if (path->kind == ExprKind::kMemberAccess) {
    if (!AppendSteps(path->lhs, steps)) return false;
    steps.push_back({path->rhs->text, {}});
    return true;
  }
  steps.push_back({path->text, {}});
  return path->kind == ExprKind::kIdentifier;
}

const ObjectFinder::Objects& ObjectFinder::ObjectsOf(const RtlirModule& mod) {
  const auto [kAt, kFresh] = objects_.try_emplace(&mod);
  Objects& objects = kAt->second;
  if (!kFresh) return objects;
  for (const RtlirNet& net : mod.nets)
    objects.try_emplace(net.name, DeclaredObject{net.net_type});
  for (const RtlirPort& port : mod.ports) {
    if (port.is_explicit_named || port.is_interface_port) continue;
    DeclaredObject& object = objects[port.name];
    if (port.net_type != NetType::kNone) object.net = port.net_type;
  }
  for (const RtlirVariable& var : mod.variables)
    objects.try_emplace(var.name, DeclaredObject{std::nullopt});
  return objects;
}

static void AddWrittenBelow(
    const std::vector<ModuleItem*>& items, std::string_view name,
    const CompilationUnit& unit,
    std::vector<const std::vector<ModuleItem*>*>& below) {
  for (const ModuleItem* item : items) {
    for (const LabelledBlock& block : BlocksLabelled(*item, name))
      below.push_back(block.items);
    if (item->kind != ModuleItemKind::kModuleInst || item->inst_name != name)
      continue;
    if (const ModuleDecl* decl = FindDefinition(&unit, item->inst_module))
      below.push_back(&decl->items);
  }
}

std::optional<ObjectFinder::Place> ObjectFinder::Below(const Place& at,
                                                       const Step& step) const {
  Place below;
  for (const std::vector<ModuleItem*>* items : at.written)
    AddWrittenBelow(*items, step.name, sources_.unit, below.written);
  if (at.mod != nullptr) {
    const auto kPort =
        std::ranges::find_if(at.mod->ports, [&](const RtlirPort& port) {
          return port.is_interface_port && port.name == step.name;
        });
    const std::string kInstance = std::format("{}{}", step.name, step.selects);
    const auto kChild = std::ranges::find(at.mod->children, kInstance,
                                          &RtlirModuleInst::inst_name);
    if (kPort != at.mod->ports.end()) {
      below.mod = sources_.interface_behind(*at.mod, *kPort);
    } else if (kChild != at.mod->children.end()) {
      below.mod = kChild->resolved;
    } else {
      AddWrittenBelow(at.mod->decl->items, step.name, sources_.unit,
                      below.written);
    }
  }
  if (below.mod == nullptr && below.written.empty()) return std::nullopt;
  return below;
}

std::optional<ObjectFinder::DeclaredObject> ObjectFinder::ObjectIn(
    const Place& at, std::string_view name) {
  if (at.mod != nullptr) {
    const Objects& objects = ObjectsOf(*at.mod);
    const auto kFound = objects.find(name);
    if (kFound == objects.end()) return std::nullopt;
    return kFound->second;
  }
  std::optional<DeclaredObject> object;
  for (const std::vector<ModuleItem*>* items : at.written) {
    for (const ModuleItem* item : *items) {
      if (item->name != name) continue;
      if (item->kind == ModuleItemKind::kNetDecl)
        return DeclaredObject{WrittenNetType(item->data_type)};
      if (item->kind == ModuleItemKind::kVarDecl)
        object = DeclaredObject{std::nullopt};
    }
  }
  return object;
}

std::optional<ObjectFinder::Place> ObjectFinder::HolderNamed(
    const Expr* holder, ReachedObject& object) const {
  Place at{.mod = &mod_, .written = {}};
  std::vector<Step> steps;
  if (!AppendSteps(holder, steps)) return std::nullopt;
  for (const Step& step : steps) {
    std::optional<Place> below = Below(at, step);
    if (!below) {
      if (&step == &steps.front() && step.name == mod_.decl->name) continue;
      return std::nullopt;
    }
    at = std::move(*below);
    object.path += std::format("{}{}.", step.name, step.selects);
    if (at.mod != nullptr)
      object.through.push_back({at.mod, object.path.size()});
  }
  return at;
}

std::optional<ReachedObject> ObjectFinder::Find(const Expr* operand) {
  if (operand->kind == ExprKind::kSelect) return Find(operand->base);
  ReachedObject object{
      .path = {}, .whole = operand, .net = {}, .through = {{&mod_, 0}}};
  std::optional<Place> at = Place{.mod = &mod_, .written = {}};
  const Expr* name = operand;
  if (operand->kind == ExprKind::kMemberAccess &&
      !operand->is_scope_resolution) {
    if (std::optional<ReachedObject> holder = Find(operand->lhs)) return holder;
    at = HolderNamed(operand->lhs, object);
    name = operand->rhs;
  }
  if (!at || name->kind != ExprKind::kIdentifier) return std::nullopt;
  const std::optional<DeclaredObject> kDeclared = ObjectIn(*at, name->text);
  if (!kDeclared) return std::nullopt;
  object.path += name->text;
  object.net = kDeclared->net;
  return object;
}

}  // namespace delta
