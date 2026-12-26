#include <vector>

#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/property_attempts_internal.h"

namespace delta {

namespace {

Decision Later(const Decision& first, const Decision& second) {
  return first.order > second.order ? first : second;
}

Decision With(Tri verdict, const Decision& decision) {
  return decision.verdict == verdict ? decision : Decision{};
}

Decision LastWith(Tri verdict, const std::vector<NodeState*>& nodes) {
  Decision last;
  for (const NodeState* node : nodes) {
    last = Later(last, With(verdict, node->decision));
  }
  return last;
}

Decision LastOf(const NodeState& state) {
  const Tri kVerdict = state.verdict;
  return Later(
      Later(With(kVerdict, state.own), LastWith(kVerdict, state.operands)),
      Later(LastWith(kVerdict, state.consequents),
            LastWith(kVerdict, state.seconds)));
}

}  // namespace

const Expr* DecidingExpr(const PropertyExprNode* node, const NodeState& state) {
  switch (node->kind) {
    case PropertyExprNode::Kind::kNot:
      return state.operands[0]->decision.by;
    case PropertyExprNode::Kind::kIff:
      return Later(state.operands[0]->decision, state.operands[1]->decision).by;
    case PropertyExprNode::Kind::kImplies:
      return Later(With(Not(state.verdict), state.operands[0]->decision),
                   With(state.verdict, state.operands[1]->decision))
          .by;
    case PropertyExprNode::Kind::kIfElse:
    case PropertyExprNode::Kind::kCase:
      return state.selected < state.operands.size()
                 ? state.operands[state.selected]->decision.by
                 : state.own.by;
    default:
      return LastOf(state).by;
  }
}

}  // namespace delta
