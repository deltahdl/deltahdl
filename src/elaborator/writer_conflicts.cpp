#include "elaborator/writer_conflicts.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/types.h"
#include "elaborator/design_paths.h"
#include "elaborator/design_scopes.h"
#include "elaborator/elaborator_process_validate.h"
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

struct PlacedWriter {
  const Writer* writer;
  std::string element;
};

class WriterJudge {
 public:
  WriterJudge(const RtlirDesign& design, const WritersOfModules& writers,
              const DrivesUwire& drives_uwire, DiagEngine& diag)
      : paths_(design),
        writers_(writers),
        drives_uwire_(drives_uwire),
        diag_(diag) {}

  void JudgeInstance(const RtlirModule& mod, const std::string& path) {
    for (const RtlirModuleInst& child : mod.children) {
      if (child.resolved != nullptr)
        JudgeInstance(*child.resolved, ChildInstancePath(path, child));
    }
    const auto kWriters = writers_.find(&mod);
    if (kWriters == writers_.end()) return;
    for (const ScopeWriters& scope : kWriters->second) {
      const std::string kScope = GenerateBlockPath(path, scope.block);
      for (const Writer& writer : scope.writers) Place(writer, kScope);
      JudgeVariables();
      variables_.clear();
    }
  }

 private:
  void Place(const Writer& writer, const std::string& scope) {
    const std::optional<ReachedObject> kObject = ObjectOf(writer, scope);
    if (kObject) {
      if (kObject->holder == nullptr) return;
      if (kObject->net) {
        if (kObject->steps > 1) JudgeFarNet(writer, *kObject);
        return;
      }
    }
    if (writer.names_net || !writer.writes_variables) return;
    variables_.push_back({&writer, writer.driver});
  }

  std::optional<ReachedObject> ObjectOf(const Writer& writer,
                                        const std::string& scope) {
    if (writer.path.empty()) return std::nullopt;
    return paths_.Find(writer.path, scope);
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
    const std::string kName = TextOfSteps(writer.path, net.steps);
    const std::string kPart = net.name + writer.written.substr(kName.size());
    const std::string kPath = std::format("{}.{}", net.instance, kPart);
    const bool kMeets =
        drives_uwire_(*net.holder, kPart) ||
        std::ranges::any_of(far_uwires_, [&](const std::string& earlier) {
          return PrefixesOverlap(earlier, kPath);
        });
    far_uwires_.push_back(kPath);
    if (!kMeets) return;
    diag_.ErrorOnce(
        writer.loc,
        std::format("uwire '{}' cannot have multiple drivers", kName),
        Subclause("6.6.2"));
  }

  void JudgeVariables() {
    for (std::size_t j = 1; j < variables_.size(); ++j) {
      for (std::size_t i = 0; i < j; ++i) {
        if (PrefixesOverlap(variables_[i].element, variables_[j].element))
          JudgePair(*variables_[i].writer, *variables_[j].writer);
      }
    }
  }

  void JudgePair(const Writer& first, const Writer& second) {
    const bool kFirst = first.kind == WriterKind::kContinuous;
    const bool kSecond = second.kind == WriterKind::kContinuous;
    if (kFirst && kSecond) {
      if (!WritesAPart(first) && !WritesAPart(second)) return;
      diag_.ErrorOnce(second.loc,
                      std::format("multiple continuous assignments drive "
                                  "overlapping element '{}'",
                                  second.written),
                      Subclause("6.5"));
      return;
    }
    const Writer& continuous = kFirst ? first : second;
    const Writer& other = kFirst ? second : first;
    if (kFirst == kSecond || other.kind != WriterKind::kProcedure ||
        !WritesAPart(continuous))
      return;
    diag_.ErrorOnce(continuous.loc,
                    std::format("element '{}' has both a continuous assignment "
                                "and a procedural assignment",
                                continuous.written),
                    Subclause("10.3.2"));
  }

  DesignPaths paths_;
  const WritersOfModules& writers_;
  const DrivesUwire& drives_uwire_;
  DiagEngine& diag_;
  std::vector<std::string> far_uwires_;
  std::vector<PlacedWriter> variables_;
};

}  // namespace

void JudgeWriters(const RtlirDesign& design, const WritersOfModules& writers,
                  const DrivesUwire& drives_uwire, DiagEngine& diag) {
  WriterJudge judge(design, writers, drives_uwire, diag);
  for (const RtlirModule* top : design.top_modules)
    judge.JudgeInstance(*top, std::string(top->name));
}

}  // namespace delta
