#pragma once

#include <cstddef>
#include <vector>

#include "lexer/token.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"

namespace delta {

class Parser;

inline bool OpensBrace(TokenKind kind) {
  return kind == TokenKind::kLBrace || kind == TokenKind::kApostropheLBrace;
}

struct DirectivePlace {
  Expr* condition = nullptr;
  bool in_loop = false;
};

struct DirectiveCursor {
  std::vector<ConstraintDisableSoftRef>& refs;
  size_t next = 0;
  size_t passed = 0;
};

struct ParserConstraintItemHelpers {
  static void Capture(Parser& p, ClassMember* member);
  static void ReportLocalQualifiers(Parser& p);
  static void RecordDirectiveConditions(Parser& p, ClassMember* member);
  static DirectivePlace PlaceUnder(Parser& p, const DirectivePlace& place,
                                   Expr* condition);
  static void RecordConditionsIn(Parser& p,
                                 const std::vector<ConstraintItem*>& items,
                                 const DirectivePlace& place,
                                 DirectiveCursor& at);
  static bool ParseItemsToBrace(Parser& p, std::vector<ConstraintItem*>& out,
                                bool in_set);
  static ConstraintItem* ParseExpressionItem(Parser& p);
  static ConstraintItem* ParseSetItem(Parser& p);
  static bool ParseSet(Parser& p, std::vector<ConstraintItem*>& out);
  static bool ParseIfElse(Parser& p, ConstraintItem& item);
  static bool ParseForeach(Parser& p, ConstraintItem& item);
  static bool ParseUnique(Parser& p, ConstraintItem& item);
  static bool ParseSolveBefore(Parser& p, ConstraintItem& item);
  static bool ParseExpressionOrDist(Parser& p, ConstraintItem& item);
  static bool ParseDistList(Parser& p, ConstraintItem& item);
  static Expr* ParsePrimary(Parser& p);
  static bool ParsePrimaryList(Parser& p, std::vector<Expr*>& out);
};

}  // namespace delta
