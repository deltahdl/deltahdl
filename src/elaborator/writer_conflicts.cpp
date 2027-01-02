#include "elaborator/writer_conflicts.h"

#include <algorithm>
#include <cstddef>
#include <deque>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/types.h"
#include "elaborator/called_names.h"
#include "elaborator/design_paths.h"
#include "elaborator/design_scopes.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/handle_paths.h"
#include "elaborator/net_drivers.h"
#include "elaborator/overlapping_elements.h"
#include "elaborator/rtlir.h"
#include "elaborator/storage_shape.h"
#include "elaborator/type_site_lookup.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

namespace {

std::string TextOfSteps(const std::vector<PathStep>& path, std::size_t steps) {
  std::string text(path.front().name);
  for (std::size_t i = 1; i < steps; ++i)
    text += std::format("{}.{}", path[i - 1].selects, path[i].name);
  return text;
}

const char* NameOfProcedure(WriterKind kind) {
  switch (kind) {
    case WriterKind::kAlwaysFF:
      return "always_ff";
    case WriterKind::kAlwaysLatch:
      return "always_latch";
    default:
      return "always_comb";
  }
}

bool IsAlone(const Writer& writer) {
  return writer.kind == WriterKind::kAlwaysComb ||
         writer.kind == WriterKind::kAlwaysLatch ||
         writer.kind == WriterKind::kAlwaysFF;
}

struct WriterPlace {
  const RtlirModule* mod;
  std::string instance;
  std::string scope;
  bool is_behind_path = false;
};

struct PlacedWriter {
  const Writer* writer;
  const WriterPlace* place;
  std::string element;
  bool is_far;
};

struct WrittenVariable {
  bool is_initialized = false;
  std::vector<PlacedWriter> writers;
};

struct StaticProperty {
  const RtlirModule& mod;
  const std::string& instance;
  std::string_view part;
};

bool ExcludesOthers(const Writer& writer) {
  return writer.kind == WriterKind::kContinuous || IsAlone(writer);
}

std::string_view RootWritten(const Writer& writer) {
  std::string_view written = writer.written;
  written.remove_prefix(written.starts_with("$unit::") ? 7 : 0);
  return written.substr(0, written.find_first_of(".["));
}

bool OfOneProcess(const PlacedWriter& a, const PlacedWriter& b) {
  return a.writer->item == b.writer->item && a.place->scope == b.place->scope;
}

class WriterJudge {
 public:
  WriterJudge(const RtlirDesign& design, const RecordedWriters& writers,
              const DeclaredFacts& facts, DiagEngine& diag)
      : paths_(design),
        handles_(facts.unit),
        writers_(writers.of_modules),
        facts_(facts),
        diag_(diag) {}

  void PlaceInstance(const RtlirModule& mod, const std::string& path) {
    for (const RtlirModuleInst& child : mod.children) {
      if (child.resolved != nullptr)
        PlaceInstance(*child.resolved, ChildInstancePath(path, child));
    }
    for (const ScopeWriters& scope : writers_.at(&mod)) {
      const std::string kScope = GenerateBlockPath(path, scope.block);
      const WriterPlace& place = places_.emplace_back(
          WriterPlace{.mod = &mod, .instance = path, .scope = kScope});
      for (const Writer& writer : scope.writers) Place(writer, place);
    }
  }

  void PlaceOutside(const std::vector<Writer>& writers) {
    static const RtlirModule kNoModule{};
    const WriterPlace& place = places_.emplace_back(
        WriterPlace{.mod = &kNoModule, .instance = {}, .scope = {}});
    for (const Writer& writer : writers) Place(writer, place);
  }

  void JudgeVariables() {
    for (const std::string& key : order_) {
      WrittenVariable& variable = variables_.at(key);
      std::ranges::stable_partition(
          variable.writers, [](const PlacedWriter& writer) {
            return !writer.is_far || writer.place->is_behind_path;
          });
      JudgeInitializer(variable);
      std::vector<WrittenElement> elements;
      elements.reserve(variable.writers.size());
      for (const PlacedWriter& placed : variable.writers)
        elements.push_back({placed.element, ExcludesOthers(*placed.writer)});
      for (const ElementPair& pair : OverlappingElements(elements))
        JudgePair(variable.writers[pair.first], variable.writers[pair.second]);
      JudgeSubroutines();
    }
  }

 private:
  void Place(const Writer& writer, const WriterPlace& place) {
    if (writer.is_call_by_path) {
      PlaceCalled(writer, place);
      return;
    }
    if (writer.driver != writer.part) {
      AddStatic(writer, place,
                {.mod = *place.mod,
                 .instance = place.instance,
                 .part = writer.driver});
      return;
    }
    const std::optional<ReachedObject> kObject =
        writer.path.empty()
            ? std::nullopt
            : paths_.Find(writer.path,
                          GenerateBlockPath(place.instance, writer.seen_from));
    if (writer.outer.variable != nullptr &&
        !(kObject && StandsBelow(*kObject, place))) {
      AddOuter(writer, place);
      return;
    }
    if (!kObject) {
      if (!writer.names_net) AddUnresolved(writer, place);
      return;
    }
    if (kObject->holder == nullptr) return;
    if (!kObject->net) {
      if (writer.writes_variables) PlaceVariable(writer, place, *kObject);
    } else if (kObject->steps > 1 || kObject->instance != place.instance) {
      JudgeFarNet(writer, *kObject);
    }
  }

  static bool StandsBelow(const ReachedObject& object,
                          const WriterPlace& place) {
    return object.steps > 1 &&
           (object.instance + ".").starts_with(place.instance + ".");
  }

  void PlaceCalled(const Writer& call, const WriterPlace& place) {
    const std::optional<ReachedSubroutine> kCalled = paths_.FindSubroutine(
        call.path, GenerateBlockPath(place.instance, call.seen_from));
    if (!kCalled) return;
    const std::string kName =
        std::format("{}.{}", kCalled->scope, kCalled->item->name);
    if (!called_.insert(kName).second) return;
    const WriterPlace& inside =
        places_.emplace_back(WriterPlace{.mod = kCalled->holder,
                                         .instance = kCalled->instance,
                                         .scope = place.scope,
                                         .is_behind_path = true});
    std::vector<const Expr*> run = OmittedDefaults(call.call, *kCalled->item);
    run.push_back(nullptr);
    for (const ScopeWriters& scope : writers_.at(kCalled->holder)) {
      if (GenerateBlockPath(kCalled->instance, scope.block) != kCalled->scope)
        continue;
      for (const Writer& writer : scope.writers) {
        if (writer.item != kCalled->item ||
            !std::ranges::contains(run, writer.of_default))
          continue;
        Writer& taken = taken_over_.emplace_back(writer);
        taken.kind = KindWhenCalled(call.kind, *kCalled->item);
        taken.item = call.item;
        Place(taken, inside);
      }
    }
    called_.erase(kName);
  }

  void AddOuter(const Writer& writer, const WriterPlace& place) {
    const ModuleItem& declared = *writer.outer.variable;
    WrittenVariable& variable = VariableAt(
        std::format("outer {}", static_cast<const void*>(&declared)));
    variable.is_initialized = declared.init_expr != nullptr;
    variable.writers.push_back(
        {&writer, &place, writer.outer.element, place.is_behind_path});
  }

  WrittenVariable& VariableAt(const std::string& key) {
    const auto [kAt, kFresh] = variables_.try_emplace(key);
    if (kFresh) order_.push_back(key);
    return kAt->second;
  }

  void AddUnresolved(const Writer& writer, const WriterPlace& place) {
    const std::string_view kRoot =
        std::string_view(writer.written)
            .substr(0, writer.written.find_first_of(".["));
    VariableAt(std::format("{}\n{}", place.instance, kRoot))
        .writers.push_back({&writer, &place, writer.part, false});
  }

  void PlaceVariable(const Writer& writer, const WriterPlace& place,
                     const ReachedObject& object) {
    const std::optional<HeldObject> kHeld =
        handles_.Follow({.holder = *object.holder,
                         .object = object.name,
                         .path = writer.path,
                         .steps = object.steps});
    if (kHeld) {
      PlaceHeld(writer, place, object, *kHeld);
    } else {
      AddVariable(writer, place, object);
    }
  }

  void PlaceHeld(const Writer& writer, const WriterPlace& place,
                 const ReachedObject& object, const HeldObject& held) {
    const std::string kHandle = TextOfSteps(writer.path, held.handle_steps) +
                                writer.path[held.handle_steps - 1].selects;
    if (writer.part.size() <= kHandle.size()) return;
    std::string element = writer.part.substr(kHandle.size() + 1);
    const std::optional<std::string> kPart =
        held.shared == nullptr
            ? std::nullopt
            : facts_.static_part(*object.holder, held.handle, element);
    if (kPart) {
      AddStatic(
          writer, place,
          {.mod = *object.holder, .instance = object.instance, .part = *kPart});
      return;
    }
    const std::string kNamed = TextOfSteps(writer.path, object.steps);
    VariableAt(std::format("{}\n{}{}->", object.instance, object.name,
                           kHandle.substr(kNamed.size())))
        .writers.push_back({&writer, &place, std::move(element), true});
  }

  void AddStatic(const Writer& writer, const WriterPlace& place,
                 const StaticProperty& property) {
    const std::size_t kOwner = property.part.find('.');
    const ClassDecl& owner =
        facts_.specializations.ClassNamed(property.part.substr(0, kOwner));
    const std::string_view kElement = property.part.substr(kOwner + 1);
    const std::string_view kName =
        kElement.substr(0, kElement.find_first_of(".["));
    WrittenVariable& variable = VariableAt(
        std::format("{}\n{}", ScopeOfClass(owner, property, place),
                    property.part.substr(0, kOwner + 1 + kName.size())));
    variable.is_initialized =
        FindMemberAndOwner(&owner, kName, &facts_.unit).member->init_expr !=
        nullptr;
    variable.writers.push_back({&writer, &place, std::string(kElement), true});
  }

  std::string ScopeOfClass(const ClassDecl& cls, const StaticProperty& property,
                           const WriterPlace& place) const {
    if (DeclaringSite(cls, facts_.unit).kind != SiteKind::kModule) return {};
    const bool kOfModule = std::ranges::contains(property.mod.decl->items, &cls,
                                                 &ModuleItem::class_decl);
    return kOfModule ? property.instance : place.scope;
  }

  void AddVariable(const Writer& writer, const WriterPlace& place,
                   const ReachedObject& object) {
    WrittenVariable& variable =
        VariableAt(std::format("{}\n{}", object.instance, object.name));
    variable.is_initialized =
        facts_.is_initialized(*object.holder, object.name);
    variable.writers.push_back(
        {&writer, &place, PartWritten(writer, object),
         place.is_behind_path || object.instance != place.instance});
  }

  static std::string_view StepsBelow(const ReachedObject& object,
                                     const Writer& writer) {
    return std::string_view(writer.written)
        .substr(TextOfSteps(writer.path, object.steps).size());
  }

  static std::string PartWritten(const Writer& writer,
                                 const ReachedObject& object) {
    return object.name +
           PartByStorage(StepsBelow(object, writer),
                         StorageOfObject(*object.holder, object.name));
  }

  void JudgeFarNet(const Writer& writer, const ReachedObject& net) {
    if (writer.kind != WriterKind::kContinuous) {
      diag_.ErrorOnce(writer.loc,
                      std::format("net '{}' cannot be the target of a "
                                  "procedural assignment",
                                  writer.written),
                      Subclause("10.4"));
      return;
    }
    if (net.net != NetType::kUwire || !writer.drives_outward) return;
    const OperandBits kBits = BitsAt(PathWritten(StepsBelow(net, writer)),
                                     StorageOfObject(*net.holder, net.name))
                                  .value_or(OperandBits{});
    std::vector<OperandBits>& earlier =
        far_uwires_[std::format("{}.{}", net.instance, net.name)];
    const bool kMeets =
        facts_.drives_uwire(*net.holder, net.name, kBits) ||
        std::ranges::any_of(earlier, [&](const OperandBits& other) {
          return Meet(other, kBits);
        });
    earlier.push_back(kBits);
    if (!kMeets) return;
    diag_.ErrorOnce(writer.loc,
                    std::format("uwire '{}' cannot have multiple drivers",
                                TextOfSteps(writer.path, net.steps)),
                    Subclause("6.6.2"));
  }

  static bool DrivesDeclared(const PlacedWriter& placed) {
    const Writer& writer = *placed.writer;
    return writer.kind == WriterKind::kContinuous &&
           (NamesAnother(placed) || WritesAPart(writer));
  }

  static bool NamesAnother(const PlacedWriter& placed) {
    return placed.is_far || placed.writer->outer.variable != nullptr;
  }

  void JudgeInitializer(const WrittenVariable& variable) {
    if (!variable.is_initialized) return;
    for (const PlacedWriter& placed : variable.writers) {
      if (!DrivesDeclared(placed)) continue;
      const std::string& written = placed.writer->written;
      diag_.ErrorOnce(
          placed.writer->loc,
          std::format("variable '{}' has both an initializer and a "
                      "continuous assignment",
                      NamesAnother(placed)
                          ? written
                          : written.substr(0, written.find_first_of(".["))),
          Subclause("10.3.2"));
    }
  }

  void JudgePair(const PlacedWriter& first, const PlacedWriter& second) {
    const bool kFirst = first.writer->kind == WriterKind::kContinuous;
    const bool kSecond = second.writer->kind == WriterKind::kContinuous;
    if (kFirst && kSecond) {
      JudgeTwoContinuous(first, second);
    } else if (kFirst) {
      JudgeMixture(first, second);
    } else if (kSecond) {
      JudgeMixture(second, first);
    } else if (!OfOneProcess(first, second)) {
      JudgeTwoProcedures(*first.writer, *second.writer);
    }
  }

  static bool NamesJudgedElsewhere(const PlacedWriter& continuous,
                                   const PlacedWriter& other) {
    return !WritesAPart(*continuous.writer) && !continuous.is_far &&
           !other.is_far &&
           continuous.place->instance == other.place->instance &&
           RootWritten(*continuous.writer) == RootWritten(*other.writer);
  }

  void JudgeTwoContinuous(const PlacedWriter& first,
                          const PlacedWriter& second) {
    if (NamesJudgedElsewhere(first, second) && !WritesAPart(*second.writer))
      return;
    diag_.ErrorOnce(second.writer->loc,
                    std::format("multiple continuous assignments drive "
                                "overlapping element '{}'",
                                second.writer->written),
                    Subclause("6.5"));
  }

  void JudgeMixture(const PlacedWriter& continuous, const PlacedWriter& other) {
    if (IsAlone(*other.writer)) {
      JudgeBesideAlone(continuous, other);
      return;
    }
    if (NamesJudgedElsewhere(continuous, other)) return;
    if (other.writer->kind == WriterKind::kSubroutine)
      beside_subroutines_.push_back(continuous.writer);
    if (other.writer->kind == WriterKind::kProcedure)
      ReportMixture(*continuous.writer);
  }

  void JudgeSubroutines() {
    for (const Writer* continuous : beside_subroutines_) {
      if (!beside_alone_.contains(continuous)) ReportMixture(*continuous);
    }
    beside_subroutines_.clear();
    beside_alone_.clear();
  }

  void ReportMixture(const Writer& continuous) {
    diag_.ErrorOnce(continuous.loc,
                    std::format("element '{}' has both a continuous assignment "
                                "and a procedural assignment",
                                continuous.written),
                    Subclause("10.3.2"));
  }

  void JudgeBesideAlone(const PlacedWriter& continuous,
                        const PlacedWriter& alone) {
    if (continuous.writer->is_port && NamesJudgedElsewhere(continuous, alone))
      return;
    const Writer& procedure = *alone.writer;
    beside_alone_.insert(continuous.writer);
    diag_.ErrorOnce(
        procedure.item->loc,
        std::format("variable '{}' driven by {} and continuous "
                    "assignment",
                    procedure.written, NameOfProcedure(procedure.kind)),
        Subclause("10.3.2"));
  }

  void JudgeTwoProcedures(const Writer& first, const Writer& second) {
    if (IsAlone(first) && IsAlone(second)) {
      diag_.ErrorOnce(second.item->loc,
                      std::format("variable '{}' driven by multiple "
                                  "always_comb/always_latch/always_ff "
                                  "processes",
                                  first.written),
                      Subclause("9.2.2.2"));
      return;
    }
    const Writer& alone = IsAlone(first) ? first : second;
    const Writer& other = IsAlone(first) ? second : first;
    if (other.kind == WriterKind::kSubroutine) return;
    diag_.ErrorOnce(
        alone.item->loc,
        std::format("variable '{}' driven by {} and another process",
                    alone.written, NameOfProcedure(alone.kind)),
        Subclause(alone.kind == WriterKind::kAlwaysFF ? "9.2.2.4" : "9.2.2.2"));
  }

  DesignPaths paths_;
  HandlePaths handles_;
  const WritersOfModules& writers_;
  const DeclaredFacts& facts_;
  DiagEngine& diag_;
  std::unordered_map<std::string, std::vector<OperandBits>> far_uwires_;
  std::unordered_map<std::string, WrittenVariable> variables_;
  std::vector<std::string> order_;
  std::deque<WriterPlace> places_;
  std::deque<Writer> taken_over_;
  std::unordered_set<std::string> called_;
  std::vector<const Writer*> beside_subroutines_;
  std::unordered_set<const Writer*> beside_alone_;
};

}  // namespace

void JudgeWriters(const RtlirDesign& design, const RecordedWriters& writers,
                  const DeclaredFacts& facts, DiagEngine& diag) {
  WriterJudge judge(design, writers, facts, diag);
  for (const RtlirModule* top : design.top_modules)
    judge.PlaceInstance(*top, std::string(top->name));
  judge.PlaceOutside(writers.of_outer_subroutines);
  judge.JudgeVariables();
}

}  // namespace delta
