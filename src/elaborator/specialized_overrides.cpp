#include "elaborator/specialized_overrides.h"

#include <algorithm>
#include <cstddef>
#include <deque>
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
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_classes_internal.h"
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

struct Ancestry {
  bool reaches_the_base = false;
  bool extends_a_parameter = false;
};

bool DependsOnAParameter(const WrittenType& written) {
  return NamesTypeParameter(written.type, *written.members.cls);
}

bool ExtendsAParameter(const ClassDecl& cls) {
  return cls.base_class_scope.empty() &&
         cls.type_param_names.contains(cls.base_class);
}

class SpecializedOverrideWalk : public ScopedWalk {
 public:
  SpecializedOverrideWalk(const CompilationUnit& unit,
                          const ConstantsOfDesign& constants, DiagEngine& diag)
      : ScopedWalk(unit), diag_(diag), types_(Scopes(), constants) {}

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
    for (int depth = 0; depth < kDeepestChain; ++depth) {
      if (at->cls->base_class.empty()) break;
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
    const Ancestry kResult = AncestryOf(ValueOf(kOver), ValueOf(kBase));
    if (!kResult.reaches_the_base &&
        (IsJudgedHere(kOver, kBase) || kResult.extends_a_parameter)) {
      Report(kAt,
             named_at == nullptr
                 ? "virtual method override has mismatched return type"
                 : std::format("virtual method override '{}' has mismatched "
                               "return type in this specialization",
                               kName));
    }
  }

  static bool IsJudgedHere(const WrittenType& over, const WrittenType& base) {
    return DependsOnAParameter(over) || DependsOnAParameter(base);
  }

  ScopedValue ValueOf(const WrittenType& written) const {
    return Scopes().TypeOf(written.type, written.members);
  }

  bool AreOther(const ScopedValue& a, const ScopedValue& b) const {
    return types_.AreOtherTypes(InItsInstance(a), InItsInstance(b));
  }

  Ancestry AncestryOf(const ScopedValue& over, const ScopedValue& base) {
    Ancestry found;
    std::vector<ScopedValue> reached{over};
    for (std::size_t i = 0; i < reached.size(); ++i) {
      if (!AreOther(reached[i], base)) {
        found.reaches_the_base = true;
        return found;
      }
      if (base.cls == nullptr || reached[i].cls == nullptr) continue;
      found.extends_a_parameter |= ExtendsAParameter(*reached[i].cls);
      for (ScopedValue& parent : ParentsOf(Scopes().MembersOf(reached[i]))) {
        if (!std::ranges::contains(reached, parent.cls, &ScopedValue::cls)) {
          reached.push_back(std::move(parent));
        }
      }
    }
    return found;
  }

  std::vector<ScopedValue> ParentsOf(const NameScope& members) {
    const ClassDecl& cls = *members.cls;
    std::vector<ScopedValue> parents;
    if (!cls.base_class.empty()) {
      parents.push_back(Scopes().BaseValueOf(members));
    }
    for (const auto* refs : {&cls.extends_interfaces, &cls.implements_types}) {
      for (const InterfaceRef& ref : *refs) {
        DataType& parent =
            interfaces_.emplace_back(TypeNamed(ref.scope, ref.name));
        parent.type_params = ref.type_params;
        parents.push_back(Scopes().TypeOf(parent, *members.outer));
      }
    }
    return parents;
  }

  TypeInInstance InItsInstance(const ScopedValue& value) const {
    return {value, value.instance == nullptr ? Elaborated() : value.instance};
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
  SpecializationComparison types_;
  std::deque<DataType> interfaces_;
  std::unordered_set<std::string> reported_;
};

}  // namespace

void ReportSpecializedOverrides(const CompilationUnit& unit,
                                const std::vector<RtlirModule*>& tops,
                                const ConstantsOfDesign& constants,
                                DiagEngine& diag) {
  const bool kSpecializes = std::ranges::any_of(
      AllClassDecls(&unit),
      [](const ClassDecl* cls) { return !cls->type_param_names.empty(); });
  if (kSpecializes) {
    SpecializedOverrideWalk(unit, constants, diag).WalkElaborated(unit, tops);
  }
}

}  // namespace delta
