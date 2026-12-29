#pragma once

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/source_loc.h"
#include "lexer/token.h"

namespace delta {

struct Expr;
struct Stmt;
struct ModuleItem;
struct ModuleDecl;
struct SpecifyItem;
struct BindDirective;
struct ClassMember;
struct PropertyExprNode;
struct DataType;
struct EventExpr;
struct ConstraintDistItem;

enum class ExprKind : uint8_t {
  kIntegerLiteral,
  kRealLiteral,
  kTimeLiteral,
  kStringLiteral,
  kUnbasedUnsizedLiteral,
  kIdentifier,
  kSystemCall,
  kUnary,
  kBinary,
  kTernary,
  kConcatenation,
  kReplicate,
  kSelect,
  kMemberAccess,
  kCall,
  kAssignmentPattern,
  kCast,
  kTypeRef,
  kPostfixUnary,
  kInside,
  kStreamingConcat,
  kMinTypMax,
  kTagged,
};

struct Attribute {
  std::string_view name;
  Expr* value = nullptr;
  SourceLoc loc;
};

struct CallEffect {
  bool changes_state = false;
};

struct Expr {
  ExprKind kind;
  SourceRange range;

  std::string_view text;
  std::string_view scope_prefix;
  std::string_view written_name;
  uint64_t int_val = 0;
  double real_val = 0.0;

  TokenKind op = TokenKind::kEof;
  Expr* lhs = nullptr;
  Expr* rhs = nullptr;

  Expr* condition = nullptr;
  Expr* true_expr = nullptr;
  Expr* false_expr = nullptr;

  std::string_view callee;
  std::vector<Expr*> args;
  std::vector<std::string_view> arg_names;
  bool has_arg_list = false;
  CallEffect* effect = nullptr;

  Expr* base = nullptr;
  Expr* index = nullptr;
  Expr* index_end = nullptr;
  bool is_part_select_plus = false;
  bool is_part_select_minus = false;
  bool has_param_spec = false;
  bool is_scope_resolution = false;

  Expr* with_expr = nullptr;
  bool with_has_parens = false;

  ClassMember* inline_constraint = nullptr;

  std::vector<std::string_view> with_restrict_ids;

  std::vector<Expr*> elements;
  Expr* repeat_count = nullptr;
  bool is_pattern_replication = false;

  std::vector<Expr*> pattern_keys;

  bool is_parenthesized = false;

  bool is_pattern_binding = false;
  bool is_coverage_event_sample = false;

  PropertyExprNode* property_actual = nullptr;
  PropertyExprNode* sequence_reading = nullptr;
  const std::vector<EventExpr>* sampled_clock = nullptr;
  const std::vector<ConstraintDistItem>* dist_items = nullptr;

  DataType* type_value = nullptr;
  std::vector<Attribute> attrs;
  Expr* stream_range = nullptr;
  bool asks_for_object_member = false;
  bool may_name_type = false;
  bool names_outer_type = false;
  bool sized_per_instance = false;
  int enclosing_scope_depth = -1;
};

inline constexpr std::string_view kEnclosingScopeMarker = "$enclosing";
inline constexpr char kEnclosingScopeEnd = ':';
inline constexpr std::string_view kStorageKeyMark = "$enclosing:";

inline bool NamesStorageKey(std::string_view name) {
  return name.starts_with(kStorageKeyMark);
}

inline std::string_view StorageKeyOrName(std::string_view name) {
  return NamesStorageKey(name) ? name.substr(kStorageKeyMark.size()) : name;
}

inline void AppendIdentifierScope(const Expr& e, std::string& out) {
  if (e.enclosing_scope_depth >= 0) {
    out += kEnclosingScopeMarker;
    out += std::to_string(e.enclosing_scope_depth);
    out += kEnclosingScopeEnd;
    return;
  }
  if (e.scope_prefix.empty() || !e.written_name.empty()) return;
  out += e.scope_prefix;
  out += '.';
}

inline std::string_view NameAsWritten(const Expr& id) {
  return id.written_name.empty() ? id.text : id.written_name;
}

inline std::string_view WithoutScopeMark(std::string_view name) {
  return name.starts_with(kEnclosingScopeMarker)
             ? name.substr(name.find(kEnclosingScopeEnd) + 1)
             : name;
}

inline std::string EnclosingScopedName(const Expr& id) {
  std::string name;
  if (id.enclosing_scope_depth >= 0) AppendIdentifierScope(id, name);
  name += id.text;
  return name;
}

inline bool IsSignedLiteral(std::string_view text) {
  auto tick = text.find('\'');
  if (tick == std::string_view::npos) return true;
  if (tick + 1 >= text.size()) return false;
  char c = text[tick + 1];
  return c == 's' || c == 'S';
}

inline bool NamesSuperNew(const Expr* e) {
  return e != nullptr && e->kind == ExprKind::kMemberAccess &&
         e->lhs->text == "super" && e->rhs->text == "new";
}

inline bool IsSuperNew(const Expr& e) {
  return NamesSuperNew(e.kind == ExprKind::kCall ? e.lhs : &e);
}

}  // namespace delta
