#include <algorithm>
#include <cstddef>
#include <format>
#include <optional>
#include <string_view>

#include "common/diagnostic.h"
#include "elaborator/elaborator_call_targets_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/scoped_array_shape.h"
#include "elaborator/unpacked_array_type.h"
#include "elaborator/value_kind.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

constexpr std::string_view kFindLocators[] = {
    "find",      "find_index",      "find_first", "find_first_index",
    "find_last", "find_last_index",
};
constexpr std::string_view kIndexLocators[] = {
    "find_index", "find_first_index", "find_last_index", "unique_index"};
constexpr std::string_view kComparisons[] = {"min",          "max",  "unique",
                                             "unique_index", "sort", "rsort"};
constexpr std::string_view kOrderings[] = {"sort", "rsort", "reverse",
                                           "shuffle"};
constexpr std::string_view kReductions[] = {"sum", "product", "and", "or",
                                            "xor"};
constexpr std::string_view kAssocMethods[] = {
    "delete", "exists", "first", "last", "next", "num", "prev", "size"};
constexpr std::string_view kQueueMethods[] = {
    "delete",    "insert",     "pop_back", "pop_front",
    "push_back", "push_front", "size"};
constexpr std::string_view kDynamicMethods[] = {"delete", "size"};

template <std::size_t N>
bool Among(const std::string_view (&names)[N], std::string_view name) {
  return std::ranges::find(names, name) != std::end(names);
}

bool IsManipulation(std::string_view name) {
  return Among(kFindLocators, name) || Among(kComparisons, name) ||
         Among(kOrderings, name) || Among(kReductions, name) || name == "map";
}

struct RequiredArguments {
  std::string_view method;
  std::string_view names[2];
};

constexpr RequiredArguments kRequired[] = {
    {"exists", {"index", ""}},   {"first", {"index", ""}},
    {"last", {"index", ""}},     {"next", {"index", ""}},
    {"prev", {"index", ""}},     {"insert", {"index", "item"}},
    {"push_back", {"item", ""}}, {"push_front", {"item", ""}}};

struct MethodSite {
  const Expr& e;
  const Expr& access;
  const ScopedShape& shape;
  UnpackedKind kind;
  const Expr* iterator = nullptr;

  std::string_view Method() const { return access.rhs->text; }
  const Expr* With() const { return e.with_expr; }
};

struct KindWords {
  std::string_view noun;
  std::string_view subclause;
};

KindWords WordsOf(UnpackedKind kind) {
  switch (kind) {
    case UnpackedKind::kAssociative:
      return {"associative array", "7.9"};
    case UnpackedKind::kQueue:
      return {"queue", "7.10.2"};
    case UnpackedKind::kDynamic:
      return {"dynamic array", "7.5"};
    default:
      return {"fixed-size array", "7.12"};
  }
}

bool IsMethodOfKind(UnpackedKind kind, std::string_view name) {
  switch (kind) {
    case UnpackedKind::kAssociative:
      return Among(kAssocMethods, name);
    case UnpackedKind::kQueue:
      return Among(kQueueMethods, name);
    case UnpackedKind::kDynamic:
      return Among(kDynamicMethods, name);
    default:
      return false;
  }
}

std::string_view NameGiven(const Expr& call, std::size_t at,
                           std::string_view by_default) {
  const bool kGiven = at < call.args.size() && call.args[at] != nullptr;
  return kGiven ? call.args[at]->text : by_default;
}

ScopedIterator IteratorOf(const MethodSite& site, const ScopedIterator& outer) {
  return {.name = NameGiven(site.e, 0, "item"),
          .visited = &site.shape,
          .outer = &outer,
          .index_method = NameGiven(site.e, 1, "index")};
}

ValueKind KindVisited(const MethodSite& site, const DataScope& scope,
                      const ScopedIterator& outer) {
  if (site.With() != nullptr) {
    return ValueKindInScope(*site.With(), scope, IteratorOf(site, outer));
  }
  return site.shape.dims.size() > 1 ? ValueKind::kOther
                                    : ElementKindInScope(site.shape, scope);
}

bool ReportMissingWith(const MethodSite& site, DiagEngine& diag) {
  if (site.With() != nullptr) return false;
  if (site.iterator != nullptr) {
    diag.Error(site.iterator->range.start,
               "iterator argument without 'with' clause", Subclause("7.12"));
    return true;
  }
  if (Among(kFindLocators, site.Method())) {
    diag.Error(site.e.range.start,
               std::format("array locator method '{}' requires a 'with' "
                           "clause",
                           site.Method()),
               Subclause("7.12.1"));
    return true;
  }
  if (site.Method() == "map") {
    diag.Error(site.e.range.start,
               "array method 'map' requires a 'with' clause",
               Subclause("7.12.5"));
    return true;
  }
  return false;
}

void ReportReduction(const MethodSite& site, ValueKind visited,
                     DiagEngine& diag) {
  if (site.With() == nullptr && site.shape.dims.size() > 1) {
    diag.Error(site.e.range.start,
               std::format("array reduction method '{}' requires a "
                           "'with' clause over an array whose elements "
                           "are arrays",
                           site.Method()),
               Subclause("7.12.3"));
    return;
  }
  const bool kBitwise = site.Method() != "sum" && site.Method() != "product";
  const bool kLacks = visited == ValueKind::kOther ||
                      visited == ValueKind::kString ||
                      (kBitwise && visited == ValueKind::kReal);
  if (!kLacks) return;
  diag.Error(site.e.range.start,
             std::format("array reduction method '{}' reduces values of "
                         "a type its operation is not defined for",
                         site.Method()),
             Subclause("7.12.3"));
}

void ReportOrdering(const MethodSite& site, DiagEngine& diag) {
  const std::string_view kMethod = site.Method();
  if (site.kind == UnpackedKind::kAssociative) {
    diag.Error(site.e.range.start,
               std::format("array ordering method '{}' cannot be applied to "
                           "associative array {}",
                           kMethod, site.shape.named),
               Subclause("7.12.2"));
    return;
  }
  if (site.With() != nullptr &&
      (kMethod == "reverse" || kMethod == "shuffle")) {
    diag.Error(site.e.range.start,
               std::format("array ordering method '{}' does not accept a "
                           "'with' clause",
                           kMethod),
               Subclause("7.12.2"));
  }
}

bool IsWildcardIndexed(const ScopedShape& array) {
  const Expr* dim = array.dims.front().dim;
  return dim != nullptr && dim->kind == ExprKind::kIdentifier &&
         dim->text == "*";
}

void ReportWildcardIndex(const Expr& access, const ScopedIterator& queried,
                         DiagEngine& diag) {
  if (!IsWildcardIndexed(*queried.visited)) return;
  diag.Error(access.range.start,
             std::format("'{}.{}' queries the iterator index of a wildcard "
                         "associative array",
                         queried.name, queried.index_method),
             Subclause("7.12.4"));
}

void ReportManipulation(const MethodSite& site, const DataScope& scope,
                        const ScopedIterator& outer, DiagEngine& diag) {
  if (Among(kIndexLocators, site.Method()) && IsWildcardIndexed(site.shape)) {
    diag.Error(site.access.range.start,
               std::format("'{}' is not allowed on wildcard associative "
                           "array {}",
                           site.Method(), site.shape.named),
               Subclause("7.8.1"));
  }
  if (ReportMissingWith(site, diag)) return;
  const ValueKind kVisited = KindVisited(site, scope, outer);
  if (Among(kReductions, site.Method())) {
    ReportReduction(site, kVisited, diag);
    return;
  }
  const bool kOrdering = Among(kOrderings, site.Method());
  if (Among(kComparisons, site.Method()) && kVisited == ValueKind::kOther) {
    diag.Error(site.e.range.start,
               std::format("array method '{}' compares values of a type "
                           "without relational operators",
                           site.Method()),
               Subclause(kOrdering ? "7.12.2" : "7.12.1"));
  }
  if (kOrdering) ReportOrdering(site, diag);
}

std::string_view TraversalSubclause(std::string_view method) {
  if (method == "first") return "7.9.4";
  if (method == "last") return "7.9.5";
  if (method == "next") return "7.9.6";
  return method == "prev" ? "7.9.7" : std::string_view();
}

void ReportTraversal(const MethodSite& site, const DataScope& scope,
                     const ScopedIterator& outer, DiagEngine& diag) {
  const std::string_view kRule = TraversalSubclause(site.Method());
  if (kRule.empty()) return;
  if (IsWildcardIndexed(site.shape)) {
    diag.Error(site.e.range.start,
               std::format("traversal method '{}' shall not be used on the "
                           "wildcard-indexed associative array {}",
                           site.Method(), site.shape.named),
               Subclause(kRule));
    return;
  }
  if (site.iterator == nullptr) return;
  const std::optional<ScopedShape> kGiven =
      ShapeInScope(*site.iterator, scope, outer);
  if (!kGiven || TakesIndexInScope(site.shape, *kGiven, scope)) return;
  diag.Error(site.iterator->range.start,
             std::format("traversal method '{}' argument is not "
                         "assignment compatible with the index type of "
                         "associative array {}",
                         site.Method(), site.shape.named),
             Subclause("7.9.8"));
}

void ReportMissingArguments(const MethodSite& site, DiagEngine& diag) {
  const auto* needs =
      std::ranges::find(kRequired, site.Method(), &RequiredArguments::method);
  if (needs == std::end(kRequired)) return;
  const std::size_t kPositional = site.e.args.size() - site.e.arg_names.size();
  for (std::size_t i = 0; i < std::size(needs->names); ++i) {
    const std::string_view kName = needs->names[i];
    if (kName.empty() || IsArgProvided(&site.e, i, kName, kPositional)) {
      continue;
    }
    diag.Error(site.e.range.start,
               std::format("missing argument '{}' in call to '{}'", kName,
                           site.Method()),
               Subclause("13.5.3"));
  }
}

bool IsModuleVarInItsProcess(const MethodSite& site, const DataScope& scope) {
  const Expr& array = *site.access.lhs;
  const bool kMember =
      array.kind == ExprKind::kMemberAccess && !array.is_scope_resolution;
  const Expr& root = kMember ? *array.lhs : array;
  const auto kVar = scope.module_vars.find(root.text);
  if (!scope.in_module_process || root.kind != ExprKind::kIdentifier ||
      !root.scope_prefix.empty() || kVar == scope.module_vars.end() ||
      scope.Declared(root.text) != &kVar->second) {
    return false;
  }
  const DataType& type = *kVar->second.type;
  if (kMember) {
    return site.shape.dims_written && type.kind == DataTypeKind::kNamed;
  }
  return site.shape.dims_written || type.scope_name.empty();
}

void ReportMethod(const MethodSite& site, const DataScope& scope,
                  const ScopedIterator& outer, DiagEngine& diag) {
  if (IsManipulation(site.Method())) {
    ReportManipulation(site, scope, outer, diag);
    return;
  }
  if (IsMethodOfKind(site.kind, site.Method())) {
    ReportTraversal(site, scope, outer, diag);
    ReportMissingArguments(site, diag);
    return;
  }
  if (site.shape.random && site.Method() == "rand_mode") return;
  if (!IsModuleVarInItsProcess(site, scope)) return;
  const KindWords kWords = WordsOf(site.kind);
  diag.Error(site.e.range.start,
             std::format("'{}' is not a built-in method of the {} {}",
                         site.Method(), kWords.noun, site.shape.named),
             Subclause(kWords.subclause));
}

const Expr* MethodAccess(const Expr& e) {
  const Expr* access = e.kind == ExprKind::kCall ? e.lhs : &e;
  const bool kAccess = access != nullptr &&
                       access->kind == ExprKind::kMemberAccess &&
                       !access->is_scope_resolution;
  return kAccess ? access : nullptr;
}

MethodSite SiteOf(const Expr& e, const Expr& access, const ScopedShape& shape,
                  const DataScope& scope) {
  const bool kGiven = e.kind == ExprKind::kCall && !e.args.empty();
  return {.e = e,
          .access = access,
          .shape = shape,
          .kind = DimKindInScope(shape.dims.front(), scope),
          .iterator = kGiven ? e.args.front() : nullptr};
}

void ReportCallsUnder(const Expr* e, const DataScope& scope,
                      const ScopedIterator& outer, DiagEngine& diag) {
  if (e == nullptr) return;
  const Expr* access = MethodAccess(*e);
  const std::optional<ScopedShape> kShape =
      access == nullptr ? std::nullopt
                        : ShapeInScope(*access->lhs, scope, outer);
  const ScopedIterator* queried =
      access == nullptr ? nullptr : IteratorIndexed(*access, outer);
  ScopedIterator within = outer;
  if (queried != nullptr) {
    ReportWildcardIndex(*access, *queried, diag);
  } else if (kShape && !kShape->dims.empty() && !kShape->sliced) {
    const MethodSite kSite = SiteOf(*e, *access, *kShape, scope);
    ReportMethod(kSite, scope, outer, diag);
    within = IteratorOf(kSite, outer);
  }
  const Expr* callee = access != nullptr && access != e ? access : nullptr;
  ForEachExprChild(e, [&](const Expr* child) {
    const Expr* next = child == callee && child != nullptr ? child->lhs : child;
    const bool kInWith = child != nullptr && child == e->with_expr;
    ReportCallsUnder(next, scope, kInWith ? within : outer, diag);
  });
}

}  // namespace

bool IsArrayBuiltinMethodName(std::string_view name) {
  return IsManipulation(name) || Among(kAssocMethods, name) ||
         Among(kQueueMethods, name);
}

void ReportArrayMethodCalls(const Expr* e, const DataScope& scope,
                            DiagEngine& diag) {
  ReportCallsUnder(e, scope, ScopedIterator{}, diag);
}

}  // namespace delta
