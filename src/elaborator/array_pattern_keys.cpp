#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <unordered_set>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "elaborator/assoc_index_type.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/type_key_match.h"
#include "parser/ast_expr.h"

namespace delta {

static std::string IndexText(const ConstVal& index) {
  std::string high;
  for (uint64_t word : index.high_words)
    high.insert(0, std::format("{:016x}", word));
  const size_t kTop = high.find_first_not_of('0');
  if (kTop == std::string::npos) return std::to_string(index.value);
  return std::format("'h{}{:016x}", high.substr(kTop),
                     static_cast<uint64_t>(index.value));
}

std::optional<std::string> ArrayPatternKeyIdentity(const Expr* key,
                                                   const ScopeMap& constants) {
  const std::optional<ConstVal> kIndex = ConstEvalFull(key, constants);
  if (!kIndex) {
    if (key->kind != ExprKind::kIdentifier) return std::nullopt;
    return std::string(key->text);
  }
  const std::optional<ConstVal> kChars = ConstEvalStringLiteral(key, constants);
  return IndexText(kChars && kChars->value == kIndex->value ? *kChars
                                                            : *kIndex);
}

void CheckArrayPatternIndexKeys(const ArrayPatternCheck& check,
                                const Expr* pattern, SourceLoc loc) {
  std::unordered_set<std::string> seen;
  for (const auto* key : pattern->pattern_keys) {
    if (key->text == "default" ||
        IsTypeKey(TypeKeyName(key), check.types.typedefs)) {
      continue;
    }
    if (NamesAVariable(key, check.var_types)) {
      check.diag.Error(key->range.start,
                       "an array pattern's index key is a constant "
                       "expression, which names no variable",
                       Subclause("A.6.7.1"));
      continue;
    }
    auto identity = ArrayPatternKeyIdentity(key, check.constants.of_value);
    if (!identity) continue;
    if (!seen.insert(*identity).second) {
      check.diag.Error(
          loc,
          std::format("duplicate index key '{}' in array pattern", *identity),
          Subclause("10.9.1"));
    }
  }
}

}  // namespace delta
