#include "elaborator/part_reads.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/sensitivity.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct ReadParts {
  std::unordered_set<std::string> whole;
  std::map<std::string, std::vector<StaticReadPart>> parts;
};

struct ReadScope {
  std::string_view name;
  const InferenceFuncs* calls;
  ScopeMap constants;
  std::unordered_set<std::string> locals;
  bool knows_strings = true;
};

struct StaticPrefix {
  Expr* expr = nullptr;
  bool is_static = false;
};

bool IsFieldStep(const Expr& e) {
  return e.kind == ExprKind::kMemberAccess && !e.is_scope_resolution &&
         e.lhs != nullptr && e.rhs != nullptr &&
         e.rhs->kind == ExprKind::kIdentifier;
}

bool NamesObject(const Expr& e) {
  return e.kind == ExprKind::kIdentifier ||
         (e.kind == ExprKind::kMemberAccess && e.is_scope_resolution);
}

const Expr* PrefixOf(const Expr& e) {
  if (e.kind == ExprKind::kSelect) return e.base;
  return IsFieldStep(e) ? e.lhs : nullptr;
}

std::string Dotted(std::string name) {
  for (size_t at = name.find("::"); at != std::string::npos;
       at = name.find("::", at)) {
    name.replace(at, 2, ".");
  }
  return name;
}

std::string NameOf(const Expr& e) {
  if (e.kind == ExprKind::kIdentifier) return Dotted(ListedName(e));
  if (e.kind == ExprKind::kSelect) {
    const auto kIndex = static_cast<uint32_t>(e.index->int_val);
    return NameOf(*e.base) + "[" + std::to_string(kIndex) + "]";
  }
  if (IsFieldStep(e)) return NameOf(*e.lhs) + "." + std::string(e.rhs->text);
  std::string path;
  DottedNamePath(&e, path);
  return Dotted(path);
}

class PartReadWalk {
 public:
  PartReadWalk(ReadScope scope, Arena& arena, ReadParts& out)
      : scope_(std::move(scope)), arena_(arena), out_(out) {}

  void Read(const Expr* expr) {
    if (expr == nullptr) return;
    if (expr->with_expr != nullptr) {
      ReadWithClause(*expr);
      return;
    }
    ReadBesideItsWithClause(*expr);
  }

 private:
  void ReadWithClause(const Expr& host) {
    const std::string kIterator = IteratorOfWithClause(&host);
    const bool kHides = scope_.locals.insert(kIterator).second;
    Read(host.with_expr);
    if (kHides) scope_.locals.erase(kIterator);
    ReadBesideItsWithClause(host);
  }

  void ReadBesideItsWithClause(const Expr& expr) {
    if (expr.kind == ExprKind::kCall) {
      ReadCall(expr);
      return;
    }
    if (expr.kind == ExprKind::kSelect || IsFieldStep(expr) ||
        NamesObject(expr)) {
      Read(expr.stream_range);
      ReadOperand(expr);
      return;
    }
    ForEachExprChild(&expr, [&](const Expr* child) {
      if (child != expr.with_expr) Read(child);
    });
  }

  void ReadCall(const Expr& call) {
    if (call.with_expr == nullptr) {
      for (const Expr* arg : call.args) Read(arg);
    }
    if (call.lhs != nullptr && IsFieldStep(*call.lhs)) Read(call.lhs->lhs);
  }

  void ReadOperand(const Expr& expr) {
    const Expr* head = &expr;
    for (const Expr* next = head; next != nullptr; next = PrefixOf(*head)) {
      head = next;
      if (head->kind != ExprKind::kSelect) continue;
      Read(head->index);
      Read(head->index_end);
      if (head->base == nullptr) return;
    }
    if (!NamesObject(*head)) {
      Read(head);
      return;
    }
    if (scope_.locals.contains(NameOf(*head))) return;
    Record(*LongestPrefix(expr).expr);
  }

  void Record(const Expr& part) {
    if (part.index_end == nullptr) out_.whole.insert(NameOf(part));
    uint32_t steps = 0;
    for (const Expr* at = PrefixOf(part); at != nullptr; at = PrefixOf(*at)) {
      ++steps;
      out_.parts[NameOf(*at)].push_back({.expr = &part, .steps = steps});
    }
  }

  StaticPrefix LongestPrefix(const Expr& expr) {
    if (expr.kind == ExprKind::kSelect) {
      const StaticPrefix kBase = LongestPrefix(*expr.base);
      return kBase.is_static ? SelectPrefix(expr, kBase.expr) : kBase;
    }
    if (!IsFieldStep(expr)) return {.expr = SeenHead(expr), .is_static = true};
    const StaticPrefix kBase = LongestPrefix(*expr.lhs);
    if (!kBase.is_static) return kBase;
    auto* field = arena_.Create<Expr>(expr);
    field->lhs = kBase.expr;
    return {.expr = field, .is_static = true};
  }

  StaticPrefix SelectPrefix(const Expr& select, Expr* base) {
    const StaticPrefix kStop = {.expr = base, .is_static = false};
    Expr* index = KnownIndex(*select.index);
    if (index == nullptr) return kStop;
    auto* known = arena_.Create<Expr>(select);
    known->base = base;
    known->index = index;
    if (select.index_end != nullptr) {
      const std::optional<int64_t> kEnd =
          ConstEvalInt(select.index_end, scope_.constants);
      if (!kEnd.has_value()) return kStop;
      known->index_end = Literal(*kEnd);
    }
    return {.expr = known, .is_static = true};
  }

  Expr* KnownIndex(const Expr& index) {
    const std::optional<ConstVal> kFolded =
        ConstEvalFull(&index, scope_.constants);
    if (!kFolded.has_value()) return nullptr;
    if (index.kind == ExprKind::kStringLiteral || scope_.knows_strings) {
      const std::optional<std::string> kChars =
          ConstEvalString(&index, scope_.constants);
      if (kChars.has_value()) return StringLiteral(*kChars, kFolded->value);
    }
    const bool kFits =
        kFolded->high_words.empty() ||
        (kFolded->value >= 0 &&
         std::ranges::all_of(kFolded->high_words,
                             [](uint64_t word) { return word == 0; }));
    return kFits ? Literal(kFolded->value) : nullptr;
  }

  Expr* StringLiteral(std::string_view chars, int64_t value) {
    std::string text = "\"";
    for (char c : chars) {
      if (c == '"' || c == '\\') text += '\\';
      text += c;
    }
    text += '"';
    Expr* literal = Literal(value);
    literal->kind = ExprKind::kStringLiteral;
    literal->text = *arena_.Create<std::string>(std::move(text));
    return literal;
  }

  Expr* Literal(int64_t value) {
    auto* literal = arena_.Create<Expr>();
    literal->kind = ExprKind::kIntegerLiteral;
    literal->int_val = static_cast<uint64_t>(value);
    return literal;
  }

  Expr* UnitName(std::string_view name) {
    auto* unit_name = arena_.Create<Expr>();
    unit_name->kind = ExprKind::kIdentifier;
    unit_name->scope_prefix = "$unit";
    unit_name->written_name = *arena_.Create<std::string>(name);
    unit_name->text = *arena_.Create<std::string>("$unit." + std::string(name));
    return unit_name;
  }

  Expr* SeenHead(const Expr& head) {
    if (head.kind == ExprKind::kIdentifier && head.scope_prefix == "$unit")
      return UnitName(head.text);
    const bool kAsWritten =
        head.kind != ExprKind::kIdentifier || !head.scope_prefix.empty() ||
        head.enclosing_scope_depth >= 0 || scope_.calls == nullptr;
    if (kAsWritten) return arena_.Create<Expr>(head);
    const std::string kName = NameOf(head);
    const std::string kSeen = NameSeenFrom(scope_.name, *scope_.calls, kName);
    return kSeen == kName ? arena_.Create<Expr>(head) : PathTo(kSeen);
  }

  Expr* NameOfBlock(std::string_view marked) {
    auto* name = arena_.Create<Expr>();
    name->kind = ExprKind::kIdentifier;
    name->text = *arena_.Create<std::string>(WithoutScopeMark(marked));
    const std::string_view kMark =
        marked.substr(0, marked.size() - name->text.size());
    name->enclosing_scope_depth =
        static_cast<int>(BlockDepth(kMark).value_or(0));
    return name;
  }

  Expr* PathTo(std::string_view path) {
    if (path.starts_with(kEnclosingScopeMarker)) return NameOfBlock(path);
    Expr* head = nullptr;
    bool scoped = false;
    for (;;) {
      const size_t kEnd = path.find_first_of(":.");
      auto* name = arena_.Create<Expr>();
      name->kind = ExprKind::kIdentifier;
      name->text = *arena_.Create<std::string>(path.substr(0, kEnd));
      if (head == nullptr) {
        head = name;
      } else {
        auto* access = arena_.Create<Expr>();
        access->kind = ExprKind::kMemberAccess;
        access->lhs = head;
        access->rhs = name;
        access->is_scope_resolution = scoped;
        head = access;
      }
      if (kEnd == std::string_view::npos) return head;
      scoped = path[kEnd] == ':';
      path.remove_prefix(kEnd + (scoped ? 2 : 1));
    }
  }

  ReadScope scope_;
  Arena& arena_;
  ReadParts& out_;
};

struct BodyDeclarations {
  std::unordered_map<std::string_view, size_t> counts;
  std::vector<const Stmt*> params;
};

void CollectDeclarations(const Stmt* stmt, BodyDeclarations& out) {
  if (stmt == nullptr) return;
  if (stmt->kind == StmtKind::kVarDecl) {
    ++out.counts[stmt->var_name];
    if (stmt->var_is_param) out.params.push_back(stmt);
  }
  for (std::string_view name : stmt->foreach_vars) ++out.counts[name];
  ForEachChildStmt(stmt,
                   [&out](Stmt* const& sub) { CollectDeclarations(sub, out); });
}

bool KeepsItsValue(const DataType& type, int64_t value) {
  const bool kIsInt =
      type.kind == DataTypeKind::kInt || type.kind == DataTypeKind::kInteger ||
      (type.kind == DataTypeKind::kImplicit && type.packed_dim_left == nullptr);
  return kIsInt && value >= std::numeric_limits<int32_t>::min() &&
         value <= std::numeric_limits<int32_t>::max();
}

void HideDeclaredNames(const BodyDeclarations& declared, ScopeMap& constants) {
  std::vector<const Stmt*> own;
  for (const Stmt* param : declared.params) {
    if (declared.counts.at(param->var_name) == 1 &&
        !constants.contains(param->var_name)) {
      own.push_back(param);
    }
  }
  for (const auto& [kName, kCount] : declared.counts) constants.erase(kName);
  for (const Stmt* param : own) {
    const std::optional<int64_t> kValue =
        ConstEvalInt(param->var_init, constants);
    if (kValue.has_value() && KeepsItsValue(param->var_decl_type, *kValue)) {
      constants[param->var_name] = *kValue;
    }
  }
}

ScopeMap ConstantsSeenFrom(std::string_view scope, const InferenceFuncs& calls,
                           const ScopeMap& constants) {
  const std::optional<size_t> kDepth = BlockDepth(scope);
  if (kDepth.has_value()) {
    return *kDepth == calls.block_depth ? constants
                                        : calls.constants_at(*kDepth);
  }
  auto cls = calls.class_names.find(scope);
  if (cls != calls.class_names.end()) {
    ScopeMap seen = ConstantsSeenFrom(EnclosingScope(scope), calls, constants);
    for (std::string_view name : cls->second) seen.erase(name);
    return seen;
  }
  ScopeMap seen;
  if (!scope.ends_with("::")) return seen;
  const std::string kPrefix = Dotted(std::string(scope));
  for (const auto& [kName, kValue] : constants) {
    if (kName.starts_with(kPrefix)) seen[kName.substr(kPrefix.size())] = kValue;
  }
  return seen;
}

void HideLeadingDeclarations(const std::vector<Stmt*>& stmts,
                             ReadScope& scope) {
  for (const Stmt* s : stmts) {
    if (s->kind != StmtKind::kVarDecl) return;
    scope.locals.insert(std::string(s->var_name));
  }
}

void ReadStatements(const std::vector<const Stmt*>& stmts, ReadScope scope,
                    Arena& arena, ReadParts& out) {
  BodyDeclarations declared;
  std::unordered_set<std::string> names;
  for (const Stmt* s : stmts) {
    CollectDeclarations(s, declared);
    CollectBlockLocalNames(s, names);
  }
  for (const std::string& name : names) {
    if (!scope.locals.contains(name)) out.whole.insert(name);
  }
  for (const std::string& local : scope.locals) {
    if (!names.contains(local)) scope.constants.erase(local);
  }
  HideDeclaredNames(declared, scope.constants);
  PartReadWalk walk(std::move(scope), arena, out);
  for (const Stmt* s : stmts) {
    ForEachStmtReadExpr(s, [&walk](const Expr* read) { walk.Read(read); });
  }
}

void ReadCalledFunctions(const Stmt* body, const InferenceFuncs& calls,
                         const ScopeMap& constants, Arena& arena,
                         ReadParts& out) {
  ForEachCalledFunction(
      body, calls, [&](std::string_view scope, const ModuleItem& func) {
        ReadScope seen = {
            .name = scope,
            .calls = &calls,
            .constants = ConstantsSeenFrom(scope, calls, constants),
            .locals = {},
            .knows_strings = BlockDepth(scope) == calls.block_depth};
        for (const auto& arg : func.func_args) {
          seen.locals.insert(std::string(arg.name));
        }
        HideLeadingDeclarations(func.func_body_stmts, seen);
        const std::vector<const Stmt*> kStmts(func.func_body_stmts.begin(),
                                              func.func_body_stmts.end());
        ReadStatements(kStmts, std::move(seen), arena, out);
      });
}

}  // namespace

std::vector<PartRead> InferPartReads(const Stmt* body,
                                     const InferenceFuncs* calls,
                                     const ScopeMap& constants, Arena& arena) {
  ReadParts found;
  ReadScope own = {.name = {},
                   .calls = nullptr,
                   .constants = constants,
                   .locals = {},
                   .knows_strings = true};
  if (body != nullptr) HideLeadingDeclarations(body->stmts, own);
  ReadStatements({body}, std::move(own), arena, found);
  if (calls != nullptr) {
    ReadCalledFunctions(body, *calls, constants, arena, found);
  }
  std::vector<PartRead> reads;
  reads.reserve(found.parts.size());
  for (auto& [kName, parts] : found.parts) {
    if (found.whole.contains(kName)) continue;
    reads.push_back(
        {.name = *arena.Create<std::string>(kName), .parts = std::move(parts)});
  }
  return reads;
}

}  // namespace delta
