#include "elaborator/specialized_overrides.h"

#include <algorithm>
#include <cstddef>
#include <format>
#include <initializer_list>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/argument_place.h"
#include "elaborator/class_specialization_walk.h"
#include "elaborator/declared_classes.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/scoped_walk.h"
#include "elaborator/specialization_comparison.h"
#include "elaborator/value_scopes.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct MethodOfClass {
  const ModuleItem* method = nullptr;
  const NameScope* members = nullptr;
};

struct WrittenType {
  const DataType& type;
  const NameScope& members;
};

bool IsAmong(const std::vector<ScopedValue>& reached,
             const ScopedValue& parent) {
  return std::ranges::any_of(reached, [&parent](const ScopedValue& known) {
    return known.inside == parent.inside && known.given == parent.given;
  });
}

class SpecializedOverrideWalk : public ScopedWalk {
 public:
  SpecializedOverrideWalk(const CompilationUnit& unit,
                          const ConstantsOfDesign& constants, DiagEngine& diag)
      : ScopedWalk(unit),
        diag_(diag),
        declared_(unit),
        types_(Scopes(), constants) {}

 private:
  void VisitExpr(const Expr& e, const NameScope& scope) override {
    if (e.has_param_spec) {
      JudgeSpecialization(Scopes().TypeNamedBy(e, scope), UsedAt(e));
    }
  }

  void VisitType(const DataType& type, SourceLoc loc,
                 const NameScope& scope) override {
    for (const DataType& prefix : type.specialized_scopes) {
      JudgeNamed(prefix, loc, scope);
    }
    JudgeNamed(type, loc, scope);
  }

  void VisitClass(const ClassDecl& cls, const NameScope& scope) override {
    if (cls.base_class.empty()) return;
    const DataType kBase = TypeNamed(cls.base_class_scope, cls.base_class);
    if (Scopes().ClassDeclaredAs(kBase, *scope.outer) != nullptr) {
      JudgeSpecialization(Scopes().BaseValueOf(scope), cls.range.start);
    }
    if (cls.type_param_names.empty()) JudgeMethods(scope, nullptr);
  }

  void JudgeNamed(const DataType& type, SourceLoc loc, const NameScope& scope) {
    if (type.kind == DataTypeKind::kNamed &&
        Scopes().ClassDeclaredAs(type, scope) != nullptr) {
      JudgeSpecialization(Scopes().TypeOf(type, scope), loc);
    }
  }

  void JudgeSpecialization(const ScopedValue& named, SourceLoc loc) {
    if (named.cls != nullptr && !named.cls->type_param_names.empty()) {
      JudgeMethods(Scopes().MembersOf(named), &loc);
    }
  }

  void JudgeMethods(const NameScope& members, const SourceLoc* named_at) {
    for (const ClassMember* member : members.cls->members) {
      if (member->kind != ClassMemberKind::kMethod) continue;
      const MethodOfClass kBase = OverriddenBy(member->method->name, members);
      if (kBase.method != nullptr) {
        Judge({member->method, &members}, kBase, named_at);
      }
    }
  }

  MethodOfClass OverriddenBy(std::string_view name,
                             const NameScope& members) const {
    const NameScope* at = &members;
    BaseClassClimb climb;
    while (!at->cls->base_class.empty() && !climb.NeverEnds(*at)) {
      const ScopedValue kBase = Scopes().BaseValueOf(*at);
      if (kBase.cls == nullptr) break;
      at = &Scopes().MembersOf(kBase);
      for (const ClassMember* member : at->cls->members) {
        if (member->kind == ClassMemberKind::kMethod && member->is_virtual &&
            member->method->name == name) {
          return {member->method, at};
        }
      }
    }
    return {};
  }

  void Judge(const MethodOfClass& over, const MethodOfClass& base,
             const SourceLoc* named_at) {
    const auto& over_args = over.method->func_args;
    const auto& base_args = base.method->func_args;
    const std::string kName =
        std::format("{}::{}", over.members->cls->name, over.method->name);
    const SourceLoc kAt = named_at == nullptr ? over.method->loc : *named_at;
    for (std::size_t i = 0; i < std::min(over_args.size(), base_args.size());
         ++i) {
      const WrittenType kOver{over_args[i].data_type, *over.members};
      const WrittenType kBase{base_args[i].data_type, *base.members};
      if (!IsJudgedHere(kOver, kBase) ||
          !AreOther(ValueOf(kOver), ValueOf(kBase))) {
        continue;
      }
      Report(kAt,
             named_at == nullptr
                 ? std::format("virtual method override argument '{}' has "
                               "mismatched type",
                               over_args[i].name)
                 : std::format("virtual method override argument '{}' of '{}' "
                               "has mismatched type in this specialization",
                               over_args[i].name, kName));
    }
    const WrittenType kOver{over.method->return_type, *over.members};
    const WrittenType kBase{base.method->return_type, *base.members};
    const ScopedValue kReturned = ValueOf(kOver);
    const ScopedValue kExpected = ValueOf(kBase);
    if ((IsJudgedHere(kOver, kBase) || MayDerive(kReturned, kExpected)) &&
        !LeadsTo(kExpected, kReturned)) {
      Report(kAt,
             named_at == nullptr
                 ? "virtual method override has mismatched return type"
                 : std::format("virtual method override '{}' has mismatched "
                               "return type in this specialization",
                               kName));
    }
  }

  bool IsSetHere(const WrittenType& written) const {
    return IsSetOnceElaborated(
        declared_.TypeIn(*written.members.cls, written.type));
  }

  bool IsJudgedHere(const WrittenType& over, const WrittenType& base) const {
    return IsSetHere(over) || IsSetHere(base);
  }

  ScopedValue ValueOf(const WrittenType& written) const {
    return Scopes().TypeOf(written.type, written.members);
  }

  bool AreOther(const ScopedValue& a, const ScopedValue& b) const {
    return types_.AreOtherTypes({a, Elaborated()}, {b, Elaborated()});
  }

  bool LeadsTo(const ScopedValue& base, const ScopedValue& over) const {
    std::vector<ScopedValue> reached{over};
    BaseClassClimb climb;
    for (std::size_t i = 0; i < reached.size(); ++i) {
      if (!AreOther(reached[i], base)) return true;
      if (base.cls == nullptr || reached[i].cls == nullptr) continue;
      const NameScope& members = Scopes().MembersOf(reached[i]);
      if (climb.NeverEnds(members)) continue;
      for (ScopedValue& parent : ParentsOf(members)) {
        if (!IsAmong(reached, parent)) reached.push_back(std::move(parent));
      }
    }
    return false;
  }

  bool MayDerive(const ScopedValue& over, const ScopedValue& base) const {
    return over.cls != nullptr && base.cls != nullptr &&
           declared_.MayDeriveFrom(*over.cls, *base.cls);
  }

  std::vector<ScopedValue> ParentsOf(const NameScope& members) const {
    const ClassDecl& cls = *members.cls;
    std::vector<ScopedValue> parents;
    if (!cls.base_class.empty()) {
      parents.push_back(Scopes().BaseValueOf(members));
    }
    for (const auto* refs : {&cls.extends_interfaces, &cls.implements_types}) {
      for (const InterfaceRef& ref : *refs) {
        DataType named = TypeNamed(ref.scope, ref.name);
        named.type_params = ref.type_params;
        ScopedValue parent = Scopes().TypeOf(named, *members.outer);
        if (parent.given == &named.type_params) parent.given = &ref.type_params;
        parents.push_back(parent);
      }
    }
    return parents;
  }

  void Report(SourceLoc loc, const std::string& message) {
    if (reported_
            .insert(std::format("{}:{}:{}:{}", loc.file_id, loc.line,
                                loc.column, message))
            .second) {
      diag_.Error(loc, message, Subclause("8.20"));
    }
  }

  DiagEngine& diag_;
  DeclaredClasses declared_;
  SpecializationComparison types_;
  std::unordered_set<std::string> reported_;
};

}  // namespace

void ReportSpecializedOverrides(const CompilationUnit& unit,
                                const std::vector<RtlirModule*>& tops,
                                const ConstantsOfDesign& constants,
                                DiagEngine& diag) {
  const bool kOverrides = std::ranges::any_of(
      AllClassDecls(&unit),
      [](const ClassDecl* cls) { return !cls->base_class.empty(); });
  if (kOverrides) {
    SpecializedOverrideWalk(unit, constants, diag).WalkElaborated(unit, tops);
  }
}

}  // namespace delta
