#include "elaborator/design_paths.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/types.h"
#include "elaborator/design_scopes.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

std::string PathBelow(const std::string& path, std::string_view name) {
  return std::format("{}.{}", path, name);
}

std::string StoredPrefix(const HierPath& block) {
  std::string prefix;
  for (const HierStep& step : block) {
    prefix +=
        std::format("{}_", step.name.empty() ? step.external_name : step.name);
    if (step.has_index) prefix += std::format("{}_", step.index);
  }
  return prefix;
}

std::vector<std::string> ElementSelects(
    const std::vector<RtlirUnpackedDim>& dims) {
  std::vector<std::string> selects{""};
  for (const RtlirUnpackedDim& dim : dims) {
    const InstArrayDim kRange{.left = dim.left, .right = dim.right};
    std::vector<std::string> longer;
    for (const std::string& shorter : selects) {
      for (int64_t i = 0; i < kRange.Size(); ++i) {
        longer.push_back(
            std::format("{}[{}]", shorter, kRange.IndexFromLeft(i)));
      }
    }
    selects = std::move(longer);
  }
  return selects;
}

const ModuleItem* SubroutineOfModule(const ModuleDecl& decl,
                                     std::string_view name) {
  const auto kFound =
      std::ranges::find_if(decl.items, [&](const ModuleItem* item) {
        return item->name == name && IsSubroutine(*item);
      });
  return kFound == decl.items.end() ? nullptr : *kFound;
}

const ModuleItem* SubroutineOfBlock(const RtlirModule& mod,
                                    const std::string& instance,
                                    const std::string& block,
                                    std::string_view name) {
  const auto kFound = std::ranges::find_if(
      mod.gen_block_subroutines, [&](const RtlirGenBlockSubroutine& sub) {
        return sub.decl->name == name &&
               GenerateBlockPath(instance, sub.gen_block_path) == block;
      });
  return kFound == mod.gen_block_subroutines.end() ? nullptr : kFound->decl;
}

}  // namespace

DesignPaths::DesignPaths(const RtlirDesign& design) {
  for (const RtlirModule* top : design.top_modules)
    AddInstance({.mod = top, .path = std::string(top->name)});
  for (const RtlirModule* top : design.top_modules)
    JoinPortsBelow(*At(std::string(top->name)));
}

void DesignPaths::AddInstance(Place instance) {
  instance.instance = instance.path;
  const Place& place = places_.emplace_back(std::move(instance));
  by_path_[place.path] = &place;
  for (const HierPath& block : place.mod->gen_block_instances)
    AddBlock(place, block);
  for (const RtlirPort& port : place.mod->ports) {
    if (port.is_interface_port) LeaveUnjoined(port, place.path);
  }
  for (const RtlirModuleInst& child : place.mod->children) {
    if (child.resolved == nullptr) continue;
    const std::string kPath = ChildInstancePath(place.path, child);
    AddInstance({.mod = child.resolved,
                 .path = kPath,
                 .above = GenerateBlockPath(place.path, child.gen_block_path),
                 .sees_above = child.is_nested_decl});
    by_stored_name_[PathBelow(place.path, child.inst_name)] = At(kPath);
  }
}

void DesignPaths::LeaveUnjoined(const RtlirPort& port,
                                const std::string& instance) {
  static const Place kNowhere;
  for (const std::string& selects : ElementSelects(port.unpacked_dims))
    by_path_[PathBelow(instance, port.name) + selects] = &kNowhere;
}

void DesignPaths::AddBlock(const Place& instance, const HierPath& block) {
  const HierPath kAround(block.begin(), block.end() - 1);
  const Place& place = places_.emplace_back(
      Place{.mod = instance.mod,
            .path = GenerateBlockPath(instance.path, block),
            .instance = instance.path,
            .prefix = StoredPrefix(block),
            .above = GenerateBlockPath(instance.path, kAround)});
  by_path_[place.path] = &place;
}

const DesignPaths::Place* DesignPaths::At(const std::string& path) const {
  const auto kFound = by_path_.find(path);
  return kFound == by_path_.end() ? nullptr : kFound->second;
}

void DesignPaths::JoinPortsBelow(const Place& instance) {
  for (const RtlirModuleInst& child : instance.mod->children) {
    if (child.resolved == nullptr) continue;
    const std::string kPath = ChildInstancePath(instance.path, child);
    for (const RtlirPortBinding& binding : child.port_bindings) {
      const RtlirPort& port = child.resolved->ports[binding.port_index];
      if (!port.is_interface_port || binding.connection == nullptr) continue;
      JoinPort({instance, port, *binding.connection},
               PathBelow(kPath, port.name));
    }
    JoinPortsBelow(*At(kPath));
  }
}

void DesignPaths::JoinPort(const Joined& joined, const std::string& path) {
  if (joined.port.unpacked_dims.empty()) {
    const Place* scope = ScopeOf(joined.parent, joined.connection);
    if (scope != nullptr) by_path_[path] = scope;
    return;
  }
  const std::vector<std::string> kSelects =
      ElementSelects(joined.port.unpacked_dims);
  const std::vector<const Place*> kElements =
      ElementsOf(joined.parent, joined.connection.text);
  const std::size_t kPairs = std::min(kSelects.size(), kElements.size());
  for (std::size_t i = 0; i < kPairs; ++i)
    by_path_[path + kSelects[i]] = kElements[i];
}

std::vector<const DesignPaths::Place*> DesignPaths::ElementsOf(
    const Place& parent, std::string_view array) const {
  std::vector<const Place*> elements;
  for (const RtlirModuleInst& child : parent.mod->children) {
    if (child.array.path == array)
      elements.push_back(At(ChildInstancePath(parent.path, child)));
  }
  const auto kPort =
      std::ranges::find(parent.mod->ports, array, &RtlirPort::name);
  if (kPort == parent.mod->ports.end()) return elements;
  for (const std::string& selects : ElementSelects(kPort->unpacked_dims))
    elements.push_back(At(PathBelow(parent.path, array) + selects));
  return elements;
}

const DesignPaths::Place* DesignPaths::ScopeOf(const Place& parent,
                                               const Expr& connection) const {
  if (connection.kind != ExprKind::kMemberAccess)
    return ScopeNamed(parent, connection.text);
  const Place* holder = ScopeOf(parent, *connection.lhs);
  if (holder == nullptr) return nullptr;
  const Place* inner = At(PathBelow(holder->path, connection.rhs->text));
  return inner == nullptr ? holder : inner;
}

const DesignPaths::Place* DesignPaths::ScopeNamed(const Place& parent,
                                                  std::string_view name) const {
  const std::string kBelow = PathBelow(parent.path, name);
  const auto kStored = by_stored_name_.find(kBelow);
  if (kStored != by_stored_name_.end()) return kStored->second;
  const Place* found = At(kBelow);
  return found == nullptr ? At(std::string(name)) : found;
}

const DesignPaths::Objects& DesignPaths::ObjectsOf(const RtlirModule& mod) {
  const auto [kAt, kFresh] = objects_.try_emplace(&mod);
  Objects& objects = kAt->second;
  if (!kFresh) return objects;
  for (const RtlirNet& net : mod.nets) {
    if (!net.refers_outward) objects.try_emplace(net.name, net.net_type);
  }
  for (const RtlirPort& port : mod.ports) {
    if (port.is_explicit_named || port.is_interface_port) continue;
    std::optional<NetType>& object = objects[port.name];
    if (port.net_type != NetType::kNone) object = port.net_type;
  }
  for (const RtlirVariable& var : mod.variables)
    objects.try_emplace(var.name, std::nullopt);
  return objects;
}

std::optional<ReachedObject> DesignPaths::Below(
    const Place& from, const std::vector<PathStep>& path, std::size_t first,
    bool may_be_object) {
  const Place* at = &from;
  for (std::size_t i = first; i < path.size(); ++i) {
    if (at->mod == nullptr) return ReachedObject{};
    const std::string kName = at->prefix + std::string(path[i].name);
    const Objects& objects = ObjectsOf(*at->mod);
    const auto kObject = objects.find(kName);
    if ((i > first || may_be_object) && kObject != objects.end()) {
      return ReachedObject{.holder = at->mod,
                           .instance = at->instance,
                           .name = kName,
                           .net = kObject->second,
                           .steps = i + 1};
    }
    if (!path[i].is_fixed) return std::nullopt;
    at = At(PathBelow(at->path, path[i].name) + path[i].selects);
    if (at == nullptr) return std::nullopt;
  }
  return std::nullopt;
}

std::optional<ReachedObject> DesignPaths::Find(
    const std::vector<PathStep>& path, const std::string& from) {
  bool sees_objects = true;
  for (const Place* at = At(from); at != nullptr; at = At(at->above)) {
    if (std::optional<ReachedObject> found = Below(*at, path, 0, sees_objects))
      return found;
    if (at->prefix.empty()) {
      if (path.front().name == at->mod->decl->name) {
        if (std::optional<ReachedObject> found = Below(*at, path, 1, true))
          return found;
      }
      sees_objects &= at->sees_above;
    }
  }
  const std::size_t kTop = path.front().name == kRootOfDesign ? 1 : 0;
  const Place* top = At(std::string(path[kTop].name));
  return top == nullptr ? std::nullopt : Below(*top, path, kTop + 1, true);
}

std::optional<ReachedSubroutine> DesignPaths::SubroutineBelow(
    const Place& from, const std::vector<PathStep>& path,
    std::size_t first) const {
  const Place* at = &from;
  for (std::size_t i = first; i + 1 < path.size(); ++i) {
    if (!path[i].is_fixed) return std::nullopt;
    at = At(PathBelow(at->path, path[i].name) + path[i].selects);
    if (at == nullptr || at->mod == nullptr) return std::nullopt;
  }
  const std::string_view kName = path.back().name;
  const ModuleItem* item =
      at->prefix.empty()
          ? SubroutineOfModule(*at->mod->decl, kName)
          : SubroutineOfBlock(*at->mod, at->instance, at->path, kName);
  if (item == nullptr) return std::nullopt;
  return ReachedSubroutine{.holder = at->mod,
                           .instance = at->instance,
                           .scope = at->path,
                           .item = item};
}

std::optional<ReachedSubroutine> DesignPaths::FindSubroutine(
    const std::vector<PathStep>& path, const std::string& from) const {
  for (const Place* at = At(from); at != nullptr; at = At(at->above)) {
    if (auto found = SubroutineBelow(*at, path, 0)) return found;
    if (at->prefix.empty() && path.front().name == at->mod->decl->name) {
      if (auto found = SubroutineBelow(*at, path, 1)) return found;
    }
  }
  const std::size_t kTop = path.front().name == kRootOfDesign ? 1 : 0;
  const Place* top = At(std::string(path[kTop].name));
  return top == nullptr ? std::nullopt : SubroutineBelow(*top, path, kTop + 1);
}

}  // namespace delta
