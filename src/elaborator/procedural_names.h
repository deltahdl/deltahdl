#pragma once

#include <cstdint>
#include <functional>
#include <optional>
#include <span>
#include <string_view>
#include <unordered_set>

#include "elaborator/const_eval.h"

namespace delta {

struct Stmt;

struct ProceduralNames {
  ScopeMap constants;
  std::unordered_set<std::string_view> variables;
  std::unordered_set<std::string_view> locals;

  void DeclareVariable(std::string_view name);

  void DeclareConstant(std::string_view name, std::optional<int64_t> value);
};

using NamedStmtVisitor =
    std::function<void(const Stmt&, const ProceduralNames&)>;

void ForEachStmtWithNames(const Stmt* s, const ProceduralNames& outer,
                          const NamedStmtVisitor& visit);

void ForEachStmtWithNames(std::span<Stmt* const> stmts,
                          const ProceduralNames& outer,
                          const NamedStmtVisitor& visit);

}  // namespace delta
