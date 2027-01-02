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
#include "elaborator/design_paths.h"
#include "elaborator/design_scopes.h"
#include "elaborator/elaborator_process_validate.h"
#include "elaborator/overlapping_elements.h"
#include "elaborator/rtlir.h"
#include "elaborator/variable_writers.h"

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
  std::string instance;
  std::string scope;
  std::string record;
};

struct PlacedWriter {
  const Writer* writer;
  const WriterPlace* place;
  std::string element;
  bool is_far;
};

struct WrittenVariable {
  const RtlirModule* holder = nullptr;
  std::string name;
  std::vector<PlacedWriter> writers;
};

bool ExcludesOthers(const Writer& writer) {
  return writer.kind == WriterKind::kContinuous || IsAlone(writer);
}

bool OfOneProcess(const PlacedWriter& a, const PlacedWriter& b) {
  return a.writer->item == b.writer->item && a.place->scope == b.place->scope;
}

class WriterJudge {
 public:
  WriterJudge(const RtlirDesign& design, const WritersOfModules& writers,
              const DeclaredFacts& facts, DiagEngine& diag)
      : paths_(design), writers_(writers), facts_(facts), diag_(diag) {}

  void PlaceInstance(const RtlirModule& mod, const std::string& path) {
    for (const RtlirModuleInst& child : mod.children) {
      if (child.resolved != nullptr)
        PlaceInstance(*child.resolved, ChildInstancePath(path, child));
    }
    const auto kWriters = writers_.find(&mod);
    if (kWriters == writers_.end()) return;
    for (const ScopeWriters& scope : kWriters->second) {
      const std::string kScope = GenerateBlockPath(path, scope.block);
      const WriterPlace& place = places_.emplace_back(
          WriterPlace{.instance = path,
                      .scope = kScope,
                      .record = std::format("{}#{}", kScope, places_.size())});
      for (const Writer& writer : scope.writers) Place(writer, place);
    }
  }

  void JudgeVariables() {
    for (const std::string& key : order_) {
      WrittenVariable& variable = variables_.at(key);
      std::ranges::stable_partition(
          variable.writers,
          [](const PlacedWriter& writer) { return !writer.is_far; });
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
    const std::optional<ReachedObject> kObject =
        writer.path.empty()
            ? std::nullopt
            : paths_.Find(writer.path,
                          GenerateBlockPath(place.instance, writer.seen_from));
    if (!kObject) {
      if (!writer.names_net) AddUnresolved(writer, place);
      return;
    }
    if (kObject->holder == nullptr) return;
    if (!kObject->net) {
      if (writer.writes_variables) AddVariable(writer, place, *kObject);
    } else if (kObject->steps > 1 || kObject->instance != place.instance) {
      JudgeFarNet(writer, *kObject);
    }
  }

  WrittenVariable& VariableAt(const std::string& key) {
    const auto [kAt, kFresh] = variables_.try_emplace(key);
    if (kFresh) order_.push_back(key);
    return kAt->second;
  }

  void AddUnresolved(const Writer& writer, const WriterPlace& place) {
    const bool kOfAClass = writer.driver != writer.written;
    const std::string& within = kOfAClass ? place.record : place.instance;
    const std::string kRoot =
        writer.driver.substr(0, writer.driver.find_first_of(".["));
    VariableAt(std::format("{}\n{}", within, kRoot))
        .writers.push_back({&writer, &place, writer.driver, false});
  }

  void AddVariable(const Writer& writer, const WriterPlace& place,
                   const ReachedObject& object) {
    WrittenVariable& variable =
        VariableAt(std::format("{}\n{}", object.instance, object.name));
    variable.holder = object.holder;
    variable.name = object.name;
    variable.writers.push_back({&writer, &place, PartWritten(writer, object),
                                object.instance != place.instance});
  }

  static std::string PartWritten(const Writer& writer,
                                 const ReachedObject& object) {
    const std::string kName = TextOfSteps(writer.path, object.steps);
    return object.name + writer.written.substr(kName.size());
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
    const std::string kPart = PartWritten(writer, net);
    const std::string kPath = std::format("{}.{}", net.instance, kPart);
    const bool kMeets =
        facts_.drives_uwire(*net.holder, kPart) ||
        std::ranges::any_of(far_uwires_, [&](const std::string& earlier) {
          return PrefixesOverlap(earlier, kPath);
        });
    far_uwires_.push_back(kPath);
    if (!kMeets) return;
    diag_.ErrorOnce(writer.loc,
                    std::format("uwire '{}' cannot have multiple drivers",
                                TextOfSteps(writer.path, net.steps)),
                    Subclause("6.6.2"));
  }

  void JudgeInitializer(const WrittenVariable& variable) {
    if (variable.holder == nullptr ||
        !facts_.is_initialized(*variable.holder, variable.name))
      return;
    for (const PlacedWriter& placed : variable.writers) {
      if (!placed.is_far || placed.writer->kind != WriterKind::kContinuous)
        continue;
      diag_.ErrorOnce(placed.writer->loc,
                      std::format("variable '{}' has both an initializer and a "
                                  "continuous assignment",
                                  placed.writer->written),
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
           continuous.place->instance == other.place->instance;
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
  const WritersOfModules& writers_;
  const DeclaredFacts& facts_;
  DiagEngine& diag_;
  std::vector<std::string> far_uwires_;
  std::unordered_map<std::string, WrittenVariable> variables_;
  std::vector<std::string> order_;
  std::deque<WriterPlace> places_;
  std::vector<const Writer*> beside_subroutines_;
  std::unordered_set<const Writer*> beside_alone_;
};

}  // namespace

void JudgeWriters(const RtlirDesign& design, const WritersOfModules& writers,
                  const DeclaredFacts& facts, DiagEngine& diag) {
  WriterJudge judge(design, writers, facts, diag);
  for (const RtlirModule* top : design.top_modules)
    judge.PlaceInstance(*top, std::string(top->name));
  judge.JudgeVariables();
}

}  // namespace delta
