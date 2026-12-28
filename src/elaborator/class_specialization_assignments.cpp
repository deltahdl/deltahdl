#include "elaborator/class_specialization_assignments.h"

#include <cstddef>
#include <format>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/class_specialization_walk.h"
#include "elaborator/declaration_patterns.h"
#include "elaborator/type_parameter_values.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

using AssignmentNames = std::vector<std::string_view>;

AssignmentNames NamesOf(const std::vector<DataType>& assignments) {
  AssignmentNames names;
  for (const DataType& value : assignments) {
    names.push_back(value.param_arg_name);
  }
  return names;
}

class SpecializationAssignmentWalk : public ClassSpecializationWalk {
 public:
  SpecializationAssignmentWalk(const CompilationUnit& unit,
                               const DeclPatternScope& patterns,
                               const DeclPatternRules& rules)
      : ClassSpecializationWalk(unit),
        patterns_(patterns),
        rules_(rules),
        diag_(rules.diag) {}

 private:
  void VisitSpecialization(const ClassDecl& cls,
                           const std::vector<DataType>& assignments,
                           const SpecializationSite& site) override {
    if (assignments.empty()) return;
    const AssignmentNames kNames = NamesOf(assignments);
    if (kNames.front().empty()) {
      JudgeCount(cls, kNames.size(), site.loc);
    } else {
      JudgeNames(cls, kNames, site.loc);
    }
    JudgeValues(cls, assignments, site);
  }

  void JudgeValues(const ClassDecl& cls,
                   const std::vector<DataType>& assignments,
                   const SpecializationSite& site) {
    for (std::size_t i = 0; i < assignments.size(); ++i) {
      const DataType& assigned = assignments[i];
      if (AssignsTypeParameter(&cls, assigned, i) &&
          WritesNoType(assigned, Scopes(), site.values)) {
        ReportTypeParamAssignedNoType(
            {AssignedParameter(cls, assigned, i), cls.name}, site.loc, diag_);
      }
      if (WritesValueArgument(&cls, assigned, i)) {
        CheckClassArgumentPattern(cls, AssignedParameter(cls, assigned, i),
                                  assigned.type_ref_expr, patterns_, rules_);
      }
    }
  }

  void JudgeCount(const ClassDecl& cls, std::size_t provided, SourceLoc loc) {
    const std::size_t kAllowed = PortParameters(cls).size();
    if (provided <= kAllowed) return;
    diag_.ErrorOnce(loc,
                    std::format("too many positional parameter overrides for "
                                "class '{}': {} provided, {} allowed",
                                cls.name, provided, kAllowed),
                    Subclause("23.10.2.1"));
  }

  void JudgeNames(const ClassDecl& cls, const AssignmentNames& names,
                  SourceLoc loc) {
    const std::unordered_set<std::string_view> kPortParameters =
        PortParameters(cls);
    std::unordered_set<std::string_view> assigned;
    for (const std::string_view kName : names) {
      if (!kPortParameters.contains(kName)) {
        diag_.ErrorOnce(loc,
                        std::format("class '{}' has no parameter '{}'",
                                    cls.name, FirstNameOf(kName)),
                        Subclause("23.10.2.2"));
      } else if (!assigned.insert(kName).second) {
        diag_.ErrorOnce(loc,
                        std::format("parameter '{}' of class '{}' is assigned "
                                    "more than once",
                                    FirstNameOf(kName), cls.name),
                        Subclause("23.10.2.2"));
      }
    }
  }

  static std::unordered_set<std::string_view> PortParameters(
      const ClassDecl& cls) {
    std::unordered_set<std::string_view> names;
    for (const auto& [kName, kValue] : cls.params) {
      if (!cls.localparam_port_names.contains(kName)) names.insert(kName);
    }
    return names;
  }

  const DeclPatternScope& patterns_;
  const DeclPatternRules& rules_;
  DiagEngine& diag_;
};

}  // namespace

void ReportClassSpecializationAssignments(const CompilationUnit& unit,
                                          const DeclPatternScope& patterns,
                                          const DeclPatternRules& rules) {
  SpecializationAssignmentWalk(unit, patterns, rules).WalkUnit(unit);
}

}  // namespace delta
