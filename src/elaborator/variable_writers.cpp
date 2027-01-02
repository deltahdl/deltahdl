#include "elaborator/variable_writers.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/called_names.h"
#include "elaborator/class_property_driver_names.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/procedure_targets.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

bool AppendSteps(const Expr* path, const ScopeMap& constants,
                 std::vector<PathStep>& steps) {
  if (path->kind == ExprKind::kSelect) {
    if (!AppendSteps(path->base, constants, steps)) return false;
    const std::optional<int64_t> kIndex = ConstEvalInt(path->index, constants);
    steps.back().is_fixed &= kIndex.has_value() && path->index_end == nullptr;
    steps.back().selects += std::format("[{}]", kIndex.value_or(0));
    return true;
  }
  if (path->kind == ExprKind::kMemberAccess && !path->is_scope_resolution) {
    if (!AppendSteps(path->lhs, constants, steps)) return false;
    steps.push_back({.name = path->rhs->text});
    return true;
  }
  const bool kRooted = path->scope_prefix == kRootOfDesign;
  if (kRooted) steps.push_back({.name = kRootOfDesign});
  steps.push_back({.name = path->text});
  return path->kind == ExprKind::kIdentifier &&
         (kRooted || path->scope_prefix.empty());
}

WriterKind KindOfProcedure(ModuleItemKind kind) {
  switch (kind) {
    case ModuleItemKind::kAlwaysCombBlock:
      return WriterKind::kAlwaysComb;
    case ModuleItemKind::kAlwaysLatchBlock:
      return WriterKind::kAlwaysLatch;
    case ModuleItemKind::kAlwaysFFBlock:
      return WriterKind::kAlwaysFF;
    default:
      return WriterKind::kProcedure;
  }
}

const Expr* RootOf(const Expr* target) {
  while (target->kind == ExprKind::kSelect ||
         target->kind == ExprKind::kMemberAccess) {
    target = target->kind == ExprKind::kSelect ? target->base : target->lhs;
  }
  return target;
}

bool SameStep(const HierStep& a, const HierStep& b) {
  return a.name == b.name && a.external_name == b.external_name &&
         a.index == b.index;
}

class WriterCollector {
 public:
  explicit WriterCollector(const WriterSources& sources) : sources_(sources) {
    for (const RtlirModuleInst& child : sources.mod.children) {
      if (child.resolved != nullptr && !child.resolved->is_checker &&
          std::ranges::equal(child.gen_block_path, sources.block, SameStep))
        children_[child.item].push_back(&child);
    }
  }

  std::vector<Writer> TakeOwn(const ModuleItem& subroutine) {
    AddTargets({.kind = WriterKind::kSubroutine, .item = &subroutine},
               subroutine, {});
    return std::move(writers_);
  }

  std::vector<Writer> Take(const std::vector<const ModuleItem*>& items) {
    for (const ModuleItem* item : items) {
      AddContinuous(*item);
      AddInstances(*item);
      AddProcedures(*item);
    }
    return std::move(writers_);
  }

 private:
  struct Scope {
    std::unordered_map<std::string_view, const ModuleItem*> names = {};
    std::vector<ModuleItem*> imports = {};
  };

  static HierPath SeenFrom(const Expr& name, HierPath block) {
    const int kDepth = RootOf(&name)->enclosing_scope_depth;
    if (kDepth >= 0) block.resize(kDepth);
    return block;
  }

  void Add(Writer writer) { Add(std::move(writer), sources_.block); }

  void Add(Writer writer, const HierPath& block) {
    writer.written = sources_.names.WrittenPrefix(writer.target);
    if (writer.written.empty()) return;
    writer.part = sources_.names.PartPrefix(writer.target);
    writer.driver = sources_.names.DriverPrefix(writer.target);
    writer.path = PathOfTarget(*writer.target, sources_.constants);
    writer.seen_from = SeenFrom(*writer.target, block);
    writer.outer = sources_.names.PartOfOuterVariable(writer.target);
    writer.names_net =
        sources_.names_net(std::string_view(writer.written)
                               .substr(0, writer.written.find_first_of(".[")),
                           writer.loc);
    writers_.push_back(std::move(writer));
  }

  void AddContinuous(const ModuleItem& item) {
    if (item.kind == ModuleItemKind::kContAssign) {
      AddParts({.item = &item, .target = item.assign_lhs, .loc = item.loc});
    }
    if (item.kind != ModuleItemKind::kGateInst &&
        item.kind != ModuleItemKind::kUdpInst)
      return;
    for (const Expr* output : PrimitiveOutputTerminals(&item))
      Add({.item = &item, .target = output, .loc = item.loc});
  }

  void AddPorts(const RtlirModuleInst& inst, const ModuleItem& item) {
    for (const RtlirPortBinding& binding : inst.port_bindings) {
      const bool kOutput = binding.direction == Direction::kOutput;
      if (binding.connection == nullptr ||
          (!kOutput && binding.direction != Direction::kInout))
        continue;
      AddParts({.item = &item,
                .target = binding.connection,
                .loc = item.loc,
                .is_port = true,
                .writes_variables = kOutput,
                .drives_outward =
                    binding.connection->kind == ExprKind::kIdentifier ||
                    sources_.drives_outward(inst, binding)});
    }
  }

  void AddParts(const Writer& connected) {
    const std::vector<Expr*>* parts = PartsOfTarget(*connected.target);
    if (parts == nullptr) {
      Add(connected);
      return;
    }
    for (const Expr* part : *parts) {
      Writer writer = connected;
      writer.target = part;
      AddParts(writer);
    }
  }

  void AddInstances(const ModuleItem& item) {
    const auto kInstances = children_.find(&item);
    if (kInstances == children_.end()) return;
    for (const RtlirModuleInst* inst : kInstances->second)
      AddPorts(*inst, item);
  }

  void AddTargets(Writer writer, const ModuleItem& body,
                  const HierPath& block) {
    std::unordered_set<std::string> taken;
    const DriverPrefixer kPrefixOf = [this](const Expr* target) {
      return sources_.names.WrittenPrefix(target);
    };
    const TargetSink kTake = [&](const std::string& prefix,
                                 const Expr* target) {
      if (!taken.insert(prefix).second) return;
      writer.target = target;
      writer.loc = target->range.start;
      Add(writer, block);
    };
    const TargetWalk kWalk{kPrefixOf, kTake};
    if (IsSubroutine(body)) {
      ForEachTargetOfSubroutine(body, kWalk);
    } else {
      ForEachTargetIn(body.body, kWalk);
    }
  }

  void AddProcedures(const ModuleItem& item) {
    const bool kIsSubroutine = IsSubroutine(item);
    if (!kIsSubroutine && !IsProceduralItemKind(item.kind)) return;
    const WriterKind kOwn =
        kIsSubroutine ? WriterKind::kSubroutine : KindOfProcedure(item.kind);
    AddTargets({.kind = kOwn, .item = &item}, item, sources_.block);
    AddCalls(CalledNamesIn(item, nullptr), {.kind = kOwn, .item = &item});
    for (const FunctionArg& formal : item.func_args) {
      if (formal.default_value == nullptr) continue;
      AddCalls(
          CalledNamesOf(*formal.default_value, nullptr),
          {.kind = kOwn, .item = &item, .of_default = formal.default_value});
    }
  }

  void AddCalls(std::vector<CalledName> names, const Writer& caller) {
    const CalledFinder kFind = [&](const CalledName& called) {
      const ModuleItem* found = FindCalled(called, caller);
      const bool kIsRead = called.is_operand && found != nullptr &&
                           found->kind != ModuleItemKind::kLetDecl;
      return kIsRead ? nullptr : found;
    };
    ForEachCalledFrom(std::move(names), kFind, [&](const ModuleItem& called) {
      Writer writer = caller;
      writer.kind = KindWhenCalled(caller.kind, called);
      AddCalled(called, writer);
    });
  }

  void AddCalled(const ModuleItem& called, const Writer& caller) {
    if (const std::optional<std::size_t> kDepth = DepthOf(&called)) {
      AddTargets(caller, called, BlockAt(*kDepth));
      return;
    }
    for (Writer writer : sources_.writers_of_outer(called)) {
      writer.kind = caller.kind;
      writer.item = caller.item;
      writer.of_default = caller.of_default;
      writers_.push_back(std::move(writer));
    }
  }

  const ModuleItem* FindCalled(const CalledName& called, Writer by_path) {
    const Expr& name = *called.name;
    const std::optional<std::size_t> kDepth = DepthOf(called.from);
    const bool kIsSearched = kDepth && IsBareName(name);
    if (!kIsSearched && !SelectsMember(name))
      return sources_.called_outside(name, called.from);
    by_path.seen_from = SeenFrom(name, BlockAt(kDepth.value_or(0)));
    const FoundName kFound =
        kIsSearched ? NearestName(name, by_path.seen_from.size()) : FoundName{};
    if (kFound.is_declared || called.is_operand) return kFound.item;
    by_path.is_call_by_path = true;
    by_path.call = called.call;
    by_path.path = PathOfTarget(name, sources_.constants);
    if (!by_path.path.empty()) writers_.push_back(std::move(by_path));
    return nullptr;
  }

  std::optional<std::size_t> DepthOf(const ModuleItem* subroutine) {
    if (subroutine == nullptr) return sources_.bodies.size();
    OpenScopes();
    const auto kAt = depths_.find(subroutine);
    return kAt == depths_.end() ? std::nullopt : std::optional(kAt->second);
  }

  HierPath BlockAt(std::size_t depth) const {
    HierPath block = sources_.block;
    block.resize(depth);
    return block;
  }

  FoundName NearestName(const Expr& name, std::size_t depth) {
    OpenScopes();
    FoundName found = NameIn(scopes_[depth], name);
    while (depth > 0 && !found.is_declared)
      found = NameIn(scopes_[--depth], name);
    if (found.is_declared || sources_.declared_around(name.text)) return found;
    const ModuleItem* outer = sources_.called_outside(name, nullptr);
    return {.is_declared = outer != nullptr, .item = outer};
  }

  FoundName NameIn(const Scope& scope, const Expr& name) const {
    const auto kOwn = scope.names.find(name.text);
    if (kOwn != scope.names.end())
      return {.is_declared = true, .item = kOwn->second};
    return sources_.imported_by(scope.imports, name);
  }

  void OpenScopes() {
    if (!scopes_.empty()) return;
    OpenScope(sources_.mod.decl->items);
    for (const PortDecl& port : sources_.mod.decl->ports)
      scopes_.front().names.try_emplace(port.name);
    for (const auto& param : sources_.mod.decl->params)
      scopes_.front().names.try_emplace(param.first);
    for (const std::vector<ModuleItem*>* body : sources_.bodies)
      OpenScope(*body);
  }

  void OpenScope(const std::vector<ModuleItem*>& items) {
    Scope& scope = scopes_.emplace_back();
    for (ModuleItem* item : items) {
      if (item->kind == ModuleItemKind::kImportDecl)
        scope.imports.push_back(item);
      DeclareNames(*item, scope);
      if (IsCallee(*item)) depths_.insert_or_assign(item, scopes_.size() - 1);
    }
  }

  static void DeclareNames(const ModuleItem& item, Scope& scope) {
    ForEachEnumTypeOfItem(
        &item, [&](std::string_view, const DataType& enumeration) {
          for (const EnumMember& member : enumeration.enum_members)
            scope.names.try_emplace(member.name);
        });
    scope.names.try_emplace(item.inst_name);
    if (IsCallee(item)) {
      scope.names.insert_or_assign(item.name, &item);
    } else if (item.method_class.empty()) {
      scope.names.try_emplace(item.name);
    }
  }

  const WriterSources& sources_;
  std::unordered_map<const ModuleItem*, std::vector<const RtlirModuleInst*>>
      children_;
  std::vector<Scope> scopes_;
  std::unordered_map<const ModuleItem*, std::size_t> depths_;
  std::vector<Writer> writers_;
};

}  // namespace

bool IsSubroutine(const ModuleItem& item) {
  return (item.kind == ModuleItemKind::kFunctionDecl ||
          item.kind == ModuleItemKind::kTaskDecl) &&
         item.method_class.empty();
}

bool IsCallee(const ModuleItem& item) {
  return IsSubroutine(item) || item.kind == ModuleItemKind::kDpiImport ||
         item.kind == ModuleItemKind::kLetDecl;
}

WriterKind KindWhenCalled(WriterKind caller, const ModuleItem& called) {
  const bool kTaskOfAlone = caller != WriterKind::kSubroutine &&
                            called.kind == ModuleItemKind::kTaskDecl;
  return caller == WriterKind::kProcedure || kTaskOfAlone ? WriterKind::kCalled
                                                          : caller;
}

bool WritesAPart(const Writer& writer) {
  return writer.written.find_first_of(".[") != std::string::npos;
}

std::vector<PathStep> PathOfTarget(const Expr& target,
                                   const ScopeMap& constants) {
  std::vector<PathStep> steps;
  if (!AppendSteps(&target, constants, steps)) steps.clear();
  return steps;
}

std::vector<Writer> WritersAmong(const std::vector<const ModuleItem*>& items,
                                 const WriterSources& sources) {
  return WriterCollector(sources).Take(items);
}

std::vector<Writer> WritersInOuter(const ModuleItem& subroutine,
                                   const WriterSources& sources) {
  return WriterCollector(sources).TakeOwn(subroutine);
}

}  // namespace delta
