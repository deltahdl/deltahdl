#include "elaborator/uwire_drivers.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "elaborator/checker_actual_rules.h"
#include "elaborator/const_eval.h"
#include "elaborator/design_name_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_items_internal.h"
#include "elaborator/elaborator_port_binding_internal.h"
#include "elaborator/elaborator_process_validate.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/net_drivers.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/unit_scope_order.h"
#include "parser/ast_expr.h"
#include "parser/ast_gate_type.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static bool PathsMeet(const UwirePath& a, const UwirePath& b, size_t steps) {
  const size_t kSteps = std::min({a.size(), b.size(), steps});
  for (size_t i = 0; i < kSteps; ++i) {
    if (a[i].member != b[i].member) return false;
    if (a[i].hi < b[i].lo || b[i].hi < a[i].lo) return false;
  }
  return true;
}

void UwireDrivers::Record(std::string_view name, std::string_view declared,
                          const UwirePath& path, SourceLoc loc,
                          DiagEngine& diag) {
  auto unresolved = unresolved_.find(declared);
  const size_t kSteps = unresolved != unresolved_.end()
                            ? unresolved->second.net_dims
                            : path.size();
  std::vector<UwirePath>& earlier = nets_[declared];
  const bool kMeets = std::ranges::any_of(earlier, [&](const UwirePath& other) {
    return PathsMeet(other, path, kSteps);
  });
  earlier.push_back(path);
  if (!kMeets) return;
  if (unresolved != unresolved_.end()) {
    diag.ErrorOnce(loc,
                   std::format("net '{}' of nettype '{}' has no resolution "
                               "function, so it cannot have multiple drivers",
                               name, unresolved->second.nettype),
                   Subclause("6.6.7"));
    return;
  }
  diag.ErrorOnce(loc,
                 std::format("uwire '{}' cannot have multiple drivers", name),
                 Subclause("6.6.2"));
}

static std::string WrittenPath(std::string_view net, const UwirePath& path) {
  std::string written(net);
  for (const UwireStep& step : path) {
    if (!step.member.empty()) {
      written += std::format(".{}", step.member);
    } else if (step.lo == step.hi) {
      written += std::format("[{}]", step.lo);
    } else {
      written += std::format("[{}:{}]", step.lo, step.hi);
    }
  }
  return written;
}

bool UwireDrivers::DrivesPath(const std::string& path) const {
  const auto kMeets = [&](const std::string& other) {
    return PrefixesOverlap(path, other);
  };
  if (std::ranges::any_of(paths_, kMeets)) return true;
  return std::ranges::any_of(nets_, [&](const auto& net) {
    return std::ranges::any_of(net.second, [&](const UwirePath& other) {
      return kMeets(WrittenPath(net.first, other));
    });
  });
}

UnitUwireCounts CountUnitUwireDrivers(const UnitUwireDrivers& units) {
  UnitUwireCounts counts;
  for (const auto& [kUnit, kDrivers] : units) {
    for (const auto& [kNet, kPaths] : kDrivers.Nets())
      counts[kUnit][kNet] = kPaths.size();
  }
  return counts;
}

static std::vector<std::pair<std::string_view, UwirePath>> DriversSince(
    const UwireDrivers& drivers,
    const std::unordered_map<std::string_view, size_t>& counts) {
  std::vector<std::pair<std::string_view, UwirePath>> since;
  for (const auto& [kNet, kPaths] : drivers.Nets()) {
    auto count = counts.find(kNet);
    const size_t kFrom = count != counts.end() ? count->second : 0;
    for (size_t i = kFrom; i < kPaths.size(); ++i)
      since.emplace_back(kNet, kPaths[i]);
  }
  return since;
}

void RepeatUnitUwireDrivers(UnitUwireDrivers& units,
                            const UnitUwireCounts& counts, uint32_t elements,
                            SourceLoc loc, DiagEngine& diag) {
  if (elements <= 1) return;
  static const std::unordered_map<std::string_view, size_t> kNone;
  for (auto& [kUnit, drivers] : units) {
    auto unit_counts = counts.find(kUnit);
    for (const auto& [kNet, kPath] :
         DriversSince(drivers, unit_counts != counts.end() ? unit_counts->second
                                                           : kNone))
      drivers.Record(kNet, kNet, kPath, loc, diag);
  }
}

static std::optional<UwireStep> SelectStep(const Expr* e,
                                           const ScopeMap& constants) {
  std::optional<int64_t> index = ConstEvalInt(e->index, constants);
  if (!index) return std::nullopt;
  if (e->index_end == nullptr) return UwireStep{{}, *index, *index};
  std::optional<int64_t> end = ConstEvalInt(e->index_end, constants);
  if (!end) return std::nullopt;
  if (e->is_part_select_plus) return UwireStep{{}, *index, *index + *end - 1};
  if (e->is_part_select_minus) return UwireStep{{}, *index - *end + 1, *index};
  return UwireStep{{}, std::min(*index, *end), std::max(*index, *end)};
}

static const Expr* RootAndPath(const Expr* target, const ScopeMap& constants,
                               UwirePath& path) {
  const Expr* e = target;
  while (e->kind == ExprKind::kSelect || e->kind == ExprKind::kMemberAccess) {
    if (e->kind == ExprKind::kMemberAccess) {
      path.push_back({e->rhs->text});
      e = e->lhs;
      continue;
    }
    std::optional<UwireStep> step = SelectStep(e, constants);
    if (!step) return nullptr;
    path.push_back(*step);
    e = e->base;
  }
  std::ranges::reverse(path);
  return e->kind == ExprKind::kIdentifier ? e : nullptr;
}

static bool ScopeDeclares(std::string_view name, std::string_view declared,
                          const UwireTargetScope& in) {
  if (in.types.count(name) != 0 || in.names.declared.count(declared) != 0)
    return true;
  return std::ranges::any_of(in.mod->ports, [&](const RtlirPort& port) {
    return port.Declares(name);
  });
}

namespace {

struct UwireTarget {
  UwireDrivers* drivers = nullptr;
  std::string_view name;
  std::string_view declared;
  UwirePath path;
};

}  // namespace

static bool DeclareSharedUnresolved(const ModuleItem* net,
                                    UwireDrivers& drivers,
                                    const UwireTargetScope& in) {
  auto nettype = in.shared_unresolved.find(net);
  if (nettype == in.shared_unresolved.end()) return false;
  drivers.DeclareUnresolved(net->name,
                            {nettype->second, net->unpacked_dims.size()});
  return true;
}

static std::optional<UwireTarget> UnitNetTarget(std::string_view name,
                                                SourceLoc loc, UwirePath& path,
                                                const UwireTargetScope& in) {
  const ModuleItem* net = UnitNetBefore(in.unit, name, loc);
  if (net == nullptr) return std::nullopt;
  UwireDrivers& drivers = in.unit_drivers[in.unit];
  if (!DeclareSharedUnresolved(net, drivers, in) &&
      WrittenNetType(net->data_type) != NetType::kUwire)
    return std::nullopt;
  return UwireTarget{&drivers, name, net->name, std::move(path)};
}

static const ModuleItem* PackageItemNamed(const PackageDecl* pkg,
                                          std::string_view name) {
  for (const ModuleItem* item : pkg->items) {
    if (item->name == name) return item;
  }
  return nullptr;
}

static const PackageDecl* ImportingPackage(std::string_view name,
                                           const UwireTargetScope& in) {
  for (const RtlirImport& imp : in.mod->imports) {
    if (!imp.is_wildcard && imp.item_name != name) continue;
    const PackageDecl* pkg = FindPackage(in.unit, imp.package_name);
    if (pkg != nullptr && PackageItemNamed(pkg, name) != nullptr) return pkg;
  }
  return nullptr;
}

static std::optional<UwireTarget> PackageNetTarget(std::string_view name,
                                                   UwirePath& path,
                                                   const UwireTargetScope& in) {
  const PackageDecl* pkg = ImportingPackage(name, in);
  std::string_view item_name = name;
  if (pkg == nullptr && !path.empty()) {
    pkg = FindPackage(in.unit, name);
    item_name = path.front().member;
    path.erase(path.begin());
  }
  if (pkg == nullptr) return std::nullopt;
  const ModuleItem* net = PackageItemNamed(pkg, item_name);
  UwireDrivers& drivers = in.unit_drivers[pkg];
  if (!DeclareSharedUnresolved(net, drivers, in)) return std::nullopt;
  return UwireTarget{&drivers, item_name, net->name, std::move(path)};
}

static void FindUwireTargets(UwireDrivers& drivers, const Expr* target,
                             SourceLoc loc, const UwireTargetScope& in,
                             std::vector<UwireTarget>& found) {
  if (target->kind == ExprKind::kConcatenation) {
    for (const Expr* element : target->elements)
      FindUwireTargets(drivers, element, loc, in, found);
    return;
  }
  UwirePath path;
  const Expr* root = RootAndPath(target, in.constants, path);
  if (root == nullptr) return;
  std::string_view name = root->text;
  std::string_view declared =
      DeclaredScopedName(name, in.names.scopes, in.names.declared);
  if (drivers.Declares(declared)) {
    found.push_back({&drivers, name, declared, std::move(path)});
    return;
  }
  if (ScopeDeclares(name, declared, in)) return;
  std::optional<UwireTarget> shared = UnitNetTarget(name, loc, path, in);
  if (!shared) shared = PackageNetTarget(name, path, in);
  if (shared) found.push_back(std::move(*shared));
}

static void ReportSecondDriver(const NetPart& part, SourceLoc loc,
                               const RtlirModule& mod, DiagEngine& diag) {
  if (FindSignalNetType(part.net, &mod) != NetType::kUwire) return;
  diag.ErrorOnce(
      loc, std::format("uwire '{}' cannot have multiple drivers", part.name),
      Subclause("6.6.2"));
}

void DriveNet(NetDrivers& drivers, const NetDriver& driver,
              const RtlirModule& mod, DiagEngine& diag) {
  if (drivers.Drive(driver.part, driver.through_port))
    ReportSecondDriver(driver.part, driver.loc, mod, diag);
}

void JoinUwire(NetDrivers& drivers, const NetPart& part, SourceLoc loc,
               const RtlirModule& mod, DiagEngine& diag) {
  if (FindSignalNetType(part.net, &mod) == NetType::kUwire &&
      drivers.Join(part.net)) {
    ReportSecondDriver(part, loc, mod, diag);
  }
}

void RecordUwireTarget(UwireDrivers& drivers, const Expr* target, SourceLoc loc,
                       const UwireTargetScope& in, DiagEngine& diag) {
  std::vector<UwireTarget> found;
  FindUwireTargets(drivers, target, loc, in, found);
  for (const UwireTarget& t : found)
    t.drivers->Record(t.name, t.declared, t.path, loc, diag);
  const std::optional<NetParts> kParts = PartsOfNets(target, in.naming);
  if (!kParts) return;
  for (const NetPart& part : *kParts)
    DriveNet(drivers.EveryNet(), {part, false, loc}, *in.mod, diag);
}

void RecordUnresolvedNettypeDrivers(UwireDrivers& drivers,
                                    const PortConnectionDrivers& connection,
                                    const UwireTargetScope& in,
                                    DiagEngine& diag) {
  std::vector<UwireTarget> found;
  FindUwireTargets(drivers, connection.actual, connection.loc, in, found);
  for (const UwireTarget& t : found) {
    if (!t.drivers->DeclaresUnresolved(t.declared)) continue;
    for (size_t i = 0; i < connection.count; ++i)
      t.drivers->Record(t.name, t.declared, t.path, connection.loc, diag);
  }
}

void RecordUwirePrimitiveOutputs(UwireDrivers& drivers, const ModuleItem* item,
                                 const UwireTargetScope& in, DiagEngine& diag) {
  if (item->kind == ModuleItemKind::kGateInst) {
    GateType type = GateTypeOf(item->gate_kind);
    if (type == GateType::kPassSwitch || type == GateType::kPassEnSwitch)
      return;
  }
  const uint32_t kInstances =
      InstanceArrayLength(item, in.constants).value_or(1);
  for (const Expr* terminal : PrimitiveOutputTerminals(item)) {
    if (terminal == nullptr) continue;
    const bool kShared =
        kInstances > 1 &&
        GateTerminalWidth(terminal, in.mod, in.constants) != kInstances;
    RecordUwireTarget(drivers, terminal, item->loc, in, diag);
    if (kShared) RecordUwireTarget(drivers, terminal, item->loc, in, diag);
  }
}

void RecordUwireCheckerOutputs(UwireDrivers& drivers, const ModuleItem* item,
                               const ModuleDecl* checker,
                               const UwireTargetScope& in, DiagEngine& diag) {
  for (size_t i = 0; i < checker->ports.size(); ++i) {
    if (checker->ports[i].direction != Direction::kOutput) continue;
    const Expr* actual = CheckerActualFor(item, checker, i);
    if (actual != nullptr)
      RecordUwireTarget(drivers, actual, item->loc, in, diag);
  }
}

}  // namespace delta
