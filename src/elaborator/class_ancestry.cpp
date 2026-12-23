#include "elaborator/class_ancestry.h"

#include <algorithm>
#include <cstddef>
#include <string_view>
#include <vector>

#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_classes_internal.h"
#include "elaborator/std_package.h"
#include "elaborator/type_eval.h"
#include "elaborator/type_site_lookup.h"
#include "parser/ast_class.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct Actual {
  const DataType* type = nullptr;
  std::size_t level = 0;
};

struct Level {
  const ClassDecl* cls = nullptr;
  std::vector<Actual> actuals;
};

struct Step {
  const ClassDecl* cls = nullptr;
  const std::vector<DataType>* args = nullptr;
  std::size_t level = 0;
};

class AncestryWalk {
 public:
  explicit AncestryWalk(const AncestryTables& tables) : tables_(tables) {}

  ClassChain From(Step step) {
    ClassChain chain;
    while (step.cls != nullptr && Enter(step)) {
      chain.classes.push_back(step.cls);
      step = BaseOfLast();
      chain.undeclared_base = levels_.back().cls->base_class;
    }
    chain.complete = chain.undeclared_base.empty() ||
                     StdPackageMemberNamed(chain.undeclared_base).has_value();
    return chain;
  }

 private:
  bool Enter(const Step& step) {
    levels_.push_back({step.cls, {}});
    if (step.args == nullptr) {
      levels_.back().actuals.resize(step.cls->params.size());
    } else {
      TakeArguments(step);
    }
    return !Repeats(levels_.back());
  }

  void TakeArguments(const Step& step) {
    const ClassDecl& cls = *step.cls;
    levels_.back().actuals.reserve(cls.params.size());
    std::size_t ordinal = 0;
    for (std::size_t i = 0; i < cls.params.size(); ++i) {
      const std::string_view kName = cls.params[i].first;
      const bool kLocal = cls.localparam_port_names.contains(kName);
      const DataType* arg =
          kLocal ? nullptr : SpecializationArgument(*step.args, ordinal, kName);
      ordinal += kLocal ? 0 : 1;
      levels_.back().actuals.push_back(ActualFor(step, i, arg));
    }
  }

  Actual ActualFor(const Step& step, std::size_t index,
                   const DataType* arg) const {
    if (arg != nullptr && arg->kind != DataTypeKind::kImplicit)
      return Reduced({arg, step.level});
    return Reduced({&step.cls->param_types[index], levels_.size() - 1});
  }

  Actual Reduced(const Actual& written) const {
    if (!written.type->scope_name.empty()) return written;
    const Actual* parameter =
        ParameterAt(written.level, written.type->type_name);
    return parameter != nullptr ? *parameter : written;
  }

  const Actual* ParameterAt(std::size_t level, std::string_view name) const {
    const Level& at = levels_[level];
    for (std::size_t i = 0; i < at.actuals.size(); ++i) {
      if (at.cls->params[i].first == name) return &at.actuals[i];
    }
    return nullptr;
  }

  bool Repeats(const Level& entered) const {
    return std::any_of(
        levels_.begin(), levels_.end() - 1, [&entered](const Level& seen) {
          return seen.cls == entered.cls &&
                 std::ranges::equal(seen.actuals, entered.actuals, {},
                                    &Actual::type, &Actual::type);
        });
  }

  Step BaseOfLast() const {
    const std::size_t kLast = levels_.size() - 1;
    const ClassDecl& cls = *levels_[kLast].cls;
    if (const Actual* outer = ParameterAt(kLast, cls.base_class_scope)) {
      const ClassDecl* scope = ClassGivenBy(*outer).cls;
      return {
          scope == nullptr ? nullptr : FindNestedClass(scope, cls.base_class),
          &cls.base_class_type_params, kLast};
    }
    const Actual* given = cls.base_class_scope.empty()
                              ? ParameterAt(kLast, cls.base_class)
                              : nullptr;
    if (given != nullptr) return ClassGivenBy(*given);
    const ClassDecl* base = FindBaseClass(&cls, tables_.unit);
    if (base != nullptr) return {base, &cls.base_class_type_params, kLast};
    return ThroughTypedefs(cls);
  }

  Step ClassGivenBy(const Actual& actual) const {
    return actual.type == nullptr ? Step{}
                                  : ClassNamed(*actual.type, actual.level);
  }

  Step ClassNamed(const DataType& type, std::size_t level) const {
    const ClassDecl* cls = ClassOfDeclaredType(type, {}, tables_.unit);
    if (cls != nullptr) return {cls, &type.type_params, level};
    return BoundName(type);
  }

  Step BoundName(const DataType& type) const {
    if (tables_.typedefs == nullptr) return {};
    const DataType& last = LastTypeInChain(type, *tables_.typedefs);
    const ClassDecl* cls = ClassOfDeclaredType(last, {}, tables_.unit);
    if (cls == nullptr) return {};
    return {cls, &last.type_params, 0};
  }

  Step ThroughTypedefs(const ClassDecl& cls) const {
    DataType base;
    base.kind = DataTypeKind::kNamed;
    base.scope_name = cls.base_class_scope;
    base.type_name = cls.base_class;
    const CompilationUnit& unit = UnitDeclaring(cls, *tables_.unit);
    const ClassDecl* nested = ClassOfDeclaredType(base, {}, &unit);
    if (nested != nullptr)
      return {nested, &cls.base_class_type_params, levels_.size() - 1};
    FoundItem found = TypedefOf(unit, DeclaringSite(cls, unit), base);
    while (found.item != nullptr) {
      const DataType& type = found.item->typedef_type;
      const ClassDecl* named = ClassOfDeclaredType(type, {}, &unit);
      if (named != nullptr) return {named, &type.type_params, 0};
      found = TypedefOf(unit, found.site, type);
    }
    return BoundName(base);
  }

  AncestryTables tables_;
  std::vector<Level> levels_ = std::vector<Level>(1);
};

}  // namespace

ClassChain ChainOf(const ClassDecl* cls, const std::vector<DataType>* args,
                   const AncestryTables& tables) {
  return AncestryWalk(tables).From({cls, args, 0});
}

}  // namespace delta
