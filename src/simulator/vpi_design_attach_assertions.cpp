#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "elaborator/rtlir_scopes.h"
#include "lexer/token.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "simulator/sim_context.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_design_attach_assertion_decls.h"
#include "simulator/vpi_design_attach_build.h"
#include "simulator/vpi_model_helpers1.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {

namespace {

int ConcurrentKindOf(const ModuleItem& item) {
  switch (item.kind) {
    case ModuleItemKind::kAssumeProperty:
      return vpiAssume;
    case ModuleItemKind::kCoverProperty:
    case ModuleItemKind::kCoverSequence:
      return vpiCover;
    case ModuleItemKind::kRestrictProperty:
      return vpiRestrict;
    default:
      return vpiAssert;
  }
}

VpiObject* MakeConcurrentAssertion(const ModuleItem& item, VpiObject* scope,
                                   SimContext& ctx,
                                   const VpiAttachBuild& build) {
  VpiObject* obj = build.alloc();
  obj->type = ConcurrentKindOf(item);
  obj->parent = scope;
  if (!item.name.empty()) {
    obj->name = build.keep(std::string(item.name));
    obj->full_name = VpiScopedFullName(scope, item.name);
  }
  obj->cover_sequence = item.kind == ModuleItemKind::kCoverSequence;
  VpiRecordAssertionLocation(obj, SourceRange{item.loc, item.end}, ctx);
  scope->children.push_back(obj);
  return obj;
}

VpiObject* PropertyOperation(int op_type,
                             const std::vector<VpiObject*>& operands,
                             bool strong, const VpiAttachBuild& build) {
  for (const VpiObject* operand : operands) {
    if (operand == nullptr) return nullptr;
  }
  VpiObject* op = build.alloc();
  op->type = vpiOperation;
  op->op_type = op_type;
  op->op_strong = strong;
  op->children = operands;
  return op;
}

VpiObject* BoundConstant(uint32_t value, const VpiAttachBuild& build) {
  if (value != SeqCycleDelay::kUnbounded) return VpiIntConstant(value, build);
  VpiObject* constant = build.alloc();
  constant->type = vpiConstant;
  constant->const_type = vpiUnboundedConst;
  return constant;
}

void AppendBounds(std::vector<VpiObject*>& operands, uint32_t min, uint32_t max,
                  const VpiAttachBuild& build) {
  operands.push_back(BoundConstant(min, build));
  if (max != min) operands.push_back(BoundConstant(max, build));
}

VpiObject* MatchItemLhs(const SeqMatchAssign& item, VpiObject* assignment,
                        const VpiStmtBuild& with) {
  if (item.target != nullptr) return with.expression(item.target);
  VpiObject* local = with.build.alloc();
  local->type = vpiRefObj;
  local->parent = assignment;
  local->name = with.build.keep(std::string(item.lvar));
  return local;
}

VpiObject* MatchItemObject(const SeqMatchAssign& item, VpiObject* holder,
                           const VpiStmtBuild& with) {
  if (item.call != nullptr) return with.expression(item.call);
  VpiObject* assignment = with.build.alloc();
  assignment->type = vpiAssignment;
  assignment->parent = holder;
  assignment->lhs = MatchItemLhs(item, assignment, with);
  assignment->rhs = with.expression(item.rhs);
  const std::string_view kQuoted = TokenKindName(item.op);
  assignment->op_type =
      VpiAssignmentOpType(kQuoted.substr(1, kQuoted.size() - 2));
  assignment->blocking = true;
  return assignment;
}

VpiObject* WithMatchItems(VpiObject* object,
                          const std::vector<SeqMatchAssign>& items,
                          const VpiStmtBuild& with) {
  if (object == nullptr || items.empty()) return object;
  VpiObject* holder = object;
  if (!VpiIsExprType(object->type)) {
    holder = with.build.alloc();
    holder->type = vpiRefObj;
    holder->name = object->name;
    holder->full_name = object->full_name;
    holder->actual = object;
  }
  for (const SeqMatchAssign& item : items) {
    holder->children.push_back(MatchItemObject(item, holder, with));
  }
  return holder;
}

VpiObject* RepeatedOperand(const SeqLinearBody& body, size_t index,
                           const VpiStmtBuild& with) {
  VpiObject* operand =
      WithMatchItems(VpiSequenceOperandObject(*body.operands[index], with),
                     body.match_items[index], with);
  const SeqRepetition& repetition = body.repetitions[index];
  int op = vpiRepeatOp;
  switch (repetition.kind) {
    case SeqRepetition::Kind::kNone:
      return operand;
    case SeqRepetition::Kind::kConsecutive:
      op = vpiConsecutiveRepeatOp;
      break;
    case SeqRepetition::Kind::kGoto:
      op = vpiGotoRepeatOp;
      break;
    default:
      break;
  }
  std::vector<VpiObject*> operands{operand};
  AppendBounds(operands, repetition.min, repetition.max, with.build);
  return PropertyOperation(op, operands, false, with.build);
}

struct ChainElement {
  SeqCycleDelay before;
  VpiObject* sequence = nullptr;
};

VpiObject* JoinChain(const std::vector<ChainElement>& elements,
                     const VpiStmtBuild& with) {
  if (elements.empty()) return nullptr;
  VpiObject* chain = elements[0].sequence;
  const SeqCycleDelay& lead = elements[0].before;
  if (lead.min != 0 || lead.max != 0 || lead.written) {
    std::vector<VpiObject*> operands{chain};
    AppendBounds(operands, lead.min, lead.max, with.build);
    chain =
        PropertyOperation(vpiUnaryCycleDelayOp, operands, false, with.build);
  }
  for (size_t i = 1; i < elements.size(); ++i) {
    std::vector<VpiObject*> operands{chain, elements[i].sequence};
    AppendBounds(operands, elements[i].before.min, elements[i].before.max,
                 with.build);
    chain = PropertyOperation(vpiCycleDelayOp, operands, false, with.build);
  }
  return chain;
}

const SeqThroughout* ThroughoutAt(const SeqLinearBody& body, size_t index,
                                  const SeqThroughout* inside) {
  const SeqThroughout* outermost = nullptr;
  for (const SeqThroughout& span : body.throughouts) {
    if (&span == inside) break;
    if (span.first == index) outermost = &span;
  }
  return outermost;
}

SeqCycleDelay Shortened(SeqCycleDelay delay, uint32_t ticks) {
  delay.min -= std::min(ticks, delay.min);
  if (delay.max != SeqCycleDelay::kUnbounded) {
    delay.max -= std::min(ticks, delay.max);
  }
  return delay;
}

SeqCycleDelay DelayBefore(const SeqLinearBody& body, size_t index,
                          const SeqThroughout* inside,
                          const SeqThroughout* span) {
  SeqCycleDelay delay = body.delays[index];
  if (inside != nullptr && inside->first == index) {
    delay = Shortened(delay, delay.min - std::min(delay.min, inside->lead));
  }
  if (span != nullptr && !span->begins_at_read) {
    delay.min -= std::min(delay.min, span->lead);
    delay.max = delay.min;
    delay.written = span->follows_written_delay;
  }
  return delay;
}

std::vector<ChainElement> ChainElements(const SeqLinearBody& body, size_t begin,
                                        size_t end, const SeqThroughout* inside,
                                        const VpiStmtBuild& with);

VpiObject* ThroughoutExpr(const SeqLinearBody& body, const SeqThroughout& span,
                          const VpiStmtBuild& with) {
  const size_t kHeld = span.first + (span.begins_at_read ? 1 : 0);
  return PropertyOperation(
      vpiThroughoutOp,
      {with.expression(span.cond),
       JoinChain(ChainElements(body, kHeld, span.last + 1, &span, with), with)},
      false, with.build);
}

std::vector<ChainElement> ChainElements(const SeqLinearBody& body, size_t begin,
                                        size_t end, const SeqThroughout* inside,
                                        const VpiStmtBuild& with) {
  std::vector<ChainElement> elements;
  for (size_t i = begin; i < end;) {
    const SeqThroughout* span = ThroughoutAt(body, i, inside);
    const SeqCycleDelay kBefore = DelayBefore(body, i, inside, span);
    if (span == nullptr) {
      elements.push_back({kBefore, RepeatedOperand(body, i, with)});
      ++i;
      continue;
    }
    elements.push_back({kBefore, ThroughoutExpr(body, *span, with)});
    i = span->last + 1;
  }
  return elements;
}

VpiObject* ChainExpr(const SeqLinearBody& body, const VpiStmtBuild& with) {
  return JoinChain(ChainElements(body, 0, body.operands.size(), nullptr, with),
                   with);
}

SeqLinearBody UnwrappedWithin(const SeqLinearBody& body) {
  SeqLinearBody inner;
  const size_t kLast = body.operands.size() - 1;
  for (size_t i = 1; i < kLast; ++i) {
    inner.operands.push_back(body.operands[i]);
    inner.delays.push_back(i == 1 ? Shortened(body.delays[i], 1)
                                  : body.delays[i]);
    inner.match_items.push_back(body.match_items[i]);
    inner.repetitions.push_back(body.repetitions[i]);
  }
  for (SeqThroughout span : body.throughouts) {
    span.first -= 1;
    span.last -= 1;
    inner.throughouts.push_back(span);
  }
  return inner;
}

VpiObject* ConjunctionExpr(const SeqLinearBody& body,
                           const VpiStmtBuild& with) {
  VpiObject* joined =
      body.within
          ? PropertyOperation(vpiWithinOp,
                              {ChainExpr(UnwrappedWithin(body), with),
                               ChainExpr(body.intersects.front(), with)},
                              false, with.build)
          : ChainExpr(body, with);
  for (size_t i = body.within ? 1 : 0; i < body.intersects.size(); ++i) {
    joined = PropertyOperation(vpiIntersectOp,
                               {joined, ChainExpr(body.intersects[i], with)},
                               false, with.build);
  }
  for (const SeqLinearBody& other : body.conjuncts) {
    joined =
        PropertyOperation(vpiCompAndOp, {joined, ConjunctionExpr(other, with)},
                          false, with.build);
  }
  return joined;
}

VpiObject* SequenceOperand(const ModuleItem* sequence, const VpiStmtBuild& with,
                           const std::vector<EventExpr>* flowing) {
  return VpiSequenceExprObject(sequence->seq_linear, with, flowing);
}

const std::vector<EventExpr>* ConsequentClock(
    const ModuleItem* antecedent, const std::vector<EventExpr>* flowing) {
  if (antecedent->seq_linear.clocks.empty() ||
      antecedent->seq_linear.clock_out.empty()) {
    return flowing;
  }
  return &antecedent->seq_linear.clock_out;
}

bool IsLoneChain(const SeqLinearBody& body) {
  return body.intersects.empty() && body.conjuncts.empty() &&
         body.alternatives.empty() && !body.first_match;
}

VpiObject* ClockedRun(const SeqLinearBody& body, size_t start, size_t end,
                      const std::vector<EventExpr>* clock,
                      const VpiStmtBuild& with) {
  std::vector<ChainElement> run =
      ChainElements(body, start, end, nullptr, with);
  if (start > 0) {
    run[0].before.min = 0;
    run[0].before.max = 0;
    run[0].before.written = false;
  }
  VpiObject* clocked = with.build.alloc();
  clocked->type = vpiClockedSeq;
  if (clock != nullptr) {
    clocked->clocking_event = VpiEventCondition(*clock, with);
  }
  VpiObject* sequence = JoinChain(run, with);
  if (sequence != nullptr) clocked->children.push_back(sequence);
  return clocked;
}

bool ClockWrittenAt(const SeqLinearBody& body, size_t i) {
  if (body.clocks[i].empty()) return false;
  return body.clocks[i - 1].empty() ||
         body.clocks[i - 1][0].signal != body.clocks[i][0].signal;
}

bool InsideThroughout(const SeqLinearBody& body, size_t i) {
  return std::ranges::any_of(body.throughouts, [i](const SeqThroughout& span) {
    return span.first < i && i <= span.last;
  });
}

VpiObject* MulticlockExpr(const SeqLinearBody& body,
                          const std::vector<EventExpr>* flowing,
                          const VpiStmtBuild& with) {
  VpiObject* multiclock = with.build.alloc();
  multiclock->type = vpiMulticlockSequenceExpr;
  const size_t kCount = body.operands.size();
  for (size_t start = 0; start < kCount;) {
    size_t end = start + 1;
    while (end < kCount &&
           (!ClockWrittenAt(body, end) || InsideThroughout(body, end))) {
      ++end;
    }
    const std::vector<EventExpr>* clock =
        body.clocks[start].empty() ? flowing : &body.clocks[start];
    VpiObject* clocked = ClockedRun(body, start, end, clock, with);
    clocked->parent = multiclock;
    multiclock->children.push_back(clocked);
    start = end;
  }
  return multiclock;
}

const std::vector<EventExpr>& FirstOperandsClock(const SeqLinearBody& body) {
  static const std::vector<EventExpr> kNone;
  return body.clocks.empty() ? kNone : body.clocks[body.within ? 1 : 0];
}

VpiObject* OperandOf(const PropertyExprNode& node, size_t index,
                     const VpiStmtBuild& with,
                     const std::vector<EventExpr>* flowing) {
  return VpiPropertyExprObject(node.operands[index], with, flowing);
}

VpiObject* JoinedOperation(int op_type, const PropertyExprNode& node,
                           const VpiStmtBuild& with,
                           const std::vector<EventExpr>* flowing) {
  VpiObject* joined = OperandOf(node, 0, with, flowing);
  for (size_t i = 1; i < node.operands.size(); ++i) {
    joined =
        PropertyOperation(op_type, {joined, OperandOf(node, i, with, flowing)},
                          false, with.build);
  }
  return joined;
}

VpiObject* FollowedByOperation(const PropertyExprNode& node,
                               const VpiStmtBuild& with,
                               const std::vector<EventExpr>* flowing) {
  const PropertyExprNode& implication = *node.operands.front();
  const int kOp =
      implication.strong ? vpiNonOverlapFollowedByOp : vpiOverlapFollowedByOp;
  return PropertyOperation(
      kOp,
      {SequenceOperand(implication.sequence, with, flowing),
       OperandOf(*implication.operands.front(), 0, with,
                 ConsequentClock(implication.sequence, flowing))},
      false, with.build);
}

VpiObject* ConditionalOperation(const PropertyExprNode& node,
                                const VpiStmtBuild& with,
                                const std::vector<EventExpr>* flowing) {
  std::vector<VpiObject*> operands{with.expression(node.boolean),
                                   OperandOf(node, 0, with, flowing)};
  if (node.operands.size() > 1) {
    operands.push_back(OperandOf(node, 1, with, flowing));
  }
  return PropertyOperation(node.operands.size() > 1 ? vpiIfElseOp : vpiIfOp,
                           operands, false, with.build);
}

VpiObject* CountedOperation(int op_type, const PropertyExprNode& node,
                            const VpiStmtBuild& with,
                            const std::vector<EventExpr>* flowing) {
  VpiObject* property = OperandOf(node, 0, with, flowing);
  if (op_type == vpiNexttimeOp) {
    const Expr* count = node.boolean;
    const bool kOne = count != nullptr &&
                      count->kind == ExprKind::kIntegerLiteral &&
                      count->int_val == 1;
    return PropertyOperation(
        op_type, VpiNexttimeOperands(property, with.expression(count), !kOne),
        node.strong, with.build);
  }
  VpiObject* right = node.range_min != nullptr && node.range_unbounded
                         ? BoundConstant(SeqCycleDelay::kUnbounded, with.build)
                         : with.expression(node.range_max);
  return PropertyOperation(
      op_type,
      VpiAlwaysEventuallyOperands(property, with.expression(node.range_min),
                                  right),
      node.strong, with.build);
}

VpiObject* NotOperation(const PropertyExprNode& node, const VpiStmtBuild& with,
                        const std::vector<EventExpr>* flowing) {
  if (node.followed_by) return FollowedByOperation(node, with, flowing);
  return PropertyOperation(vpiNotOp, {OperandOf(node, 0, with, flowing)}, false,
                           with.build);
}

VpiObject* ImplicationOperation(const PropertyExprNode& node,
                                const VpiStmtBuild& with,
                                const std::vector<EventExpr>* flowing) {
  const int kOp = node.strong ? vpiNonOverlapImplyOp : vpiOverlapImplyOp;
  return PropertyOperation(
      kOp,
      {SequenceOperand(node.sequence, with, flowing),
       OperandOf(node, 0, with, ConsequentClock(node.sequence, flowing))},
      false, with.build);
}

int BinaryOp(const PropertyExprNode& node) {
  switch (node.kind) {
    case PropertyExprNode::Kind::kImplies:
      return vpiImpliesOp;
    case PropertyExprNode::Kind::kIff:
      return vpiIffOp;
    default:
      return node.range_unbounded ? vpiUntilWithOp : vpiUntilOp;
  }
}

VpiObject* BinaryOperation(const PropertyExprNode& node,
                           const VpiStmtBuild& with,
                           const std::vector<EventExpr>* flowing) {
  return PropertyOperation(
      BinaryOp(node),
      {OperandOf(node, 0, with, flowing), OperandOf(node, 1, with, flowing)},
      node.strong, with.build);
}

int AbortOp(const PropertyExprNode& node) {
  if (node.accept) return node.synchronous ? vpiSyncAcceptOnOp : vpiAcceptOnOp;
  return node.synchronous ? vpiSyncRejectOnOp : vpiRejectOnOp;
}

VpiObject* CaseProperty(const PropertyExprNode& node, const VpiStmtBuild& with,
                        const std::vector<EventExpr>* flowing) {
  VpiObject* obj = with.build.alloc();
  obj->type = vpiCaseProperty;
  VpiObject* condition = with.expression(node.boolean);
  if (condition != nullptr) obj->children.push_back(condition);
  for (size_t i = 0; i < node.operands.size(); ++i) {
    VpiObject* item = with.build.alloc();
    item->type = vpiCasePropertyItem;
    item->parent = obj;
    if (i < node.case_values.size()) {
      for (const Expr* value : node.case_values[i]) {
        VpiObject* expression = with.expression(value);
        if (expression != nullptr) item->children.push_back(expression);
      }
    }
    item->body = OperandOf(node, i, with, flowing);
    obj->children.push_back(item);
  }
  return obj;
}

VpiObject* WithStrength(VpiObject* sequence, bool strong) {
  if (sequence != nullptr && sequence->type == vpiOperation) {
    sequence->op_strong = strong;
  }
  return sequence;
}

VpiObject* UnclockedPropertyExpr(const PropertyExprNode* node,
                                 const VpiStmtBuild& with,
                                 const std::vector<EventExpr>* flowing) {
  using Kind = PropertyExprNode::Kind;
  switch (node->kind) {
    case Kind::kBoolean:
      return VpiPropertyOperandObject(*node->boolean, with);
    case Kind::kSequence:
      return WithStrength(SequenceOperand(node->sequence, with, flowing),
                          node->strong);
    case Kind::kNot:
      return NotOperation(*node, with, flowing);
    case Kind::kOr:
      return JoinedOperation(vpiCompOrOp, *node, with, flowing);
    case Kind::kAnd:
      return JoinedOperation(vpiCompAndOp, *node, with, flowing);
    case Kind::kIfElse:
      return ConditionalOperation(*node, with, flowing);
    case Kind::kImplication:
      return ImplicationOperation(*node, with, flowing);
    case Kind::kImplies:
    case Kind::kIff:
    case Kind::kUntil:
      return BinaryOperation(*node, with, flowing);
    case Kind::kNexttime:
      return CountedOperation(vpiNexttimeOp, *node, with, flowing);
    case Kind::kAlways:
      return CountedOperation(vpiAlwaysOp, *node, with, flowing);
    case Kind::kEventually:
      return CountedOperation(vpiEventuallyOp, *node, with, flowing);
    case Kind::kAbort:
      return PropertyOperation(
          AbortOp(*node),
          {with.expression(node->boolean), OperandOf(*node, 0, with, flowing)},
          false, with.build);
    default:
      return CaseProperty(*node, with, flowing);
  }
}

}  // namespace

VpiObject* VpiSinglyClockedSequence(VpiObject* sequence,
                                    const std::vector<EventExpr>& clock,
                                    const VpiStmtBuild& with) {
  VpiObject* multiclock = with.build.alloc();
  multiclock->type = vpiMulticlockSequenceExpr;
  VpiObject* clocked = with.build.alloc();
  clocked->type = vpiClockedSeq;
  clocked->parent = multiclock;
  clocked->clocking_event = VpiEventCondition(clock, with);
  clocked->children.push_back(sequence);
  multiclock->children.push_back(clocked);
  return multiclock;
}

VpiObject* VpiSequenceExprObject(const SeqLinearBody& body,
                                 const VpiStmtBuild& with,
                                 const std::vector<EventExpr>* flowing) {
  if (!body.clocks.empty() && IsLoneChain(body)) {
    return MulticlockExpr(body, flowing, with);
  }
  VpiObject* whole = ConjunctionExpr(body, with);
  for (const SeqLinearBody& other : body.alternatives) {
    whole = PropertyOperation(
        vpiCompOrOp, {whole, ConjunctionExpr(other, with)}, false, with.build);
  }
  if (body.first_match) {
    whole = WithMatchItems(
        PropertyOperation(vpiFirstMatchOp, {whole}, false, with.build),
        body.first_match_items, with);
  }
  const std::vector<EventExpr>& clock = FirstOperandsClock(body);
  if (whole == nullptr || clock.empty()) return whole;
  return VpiSinglyClockedSequence(whole, clock, with);
}

VpiObject* VpiPropertyExprObject(const PropertyExprNode* node,
                                 const VpiStmtBuild& with,
                                 const std::vector<EventExpr>* flowing) {
  VpiObject* property = UnclockedPropertyExpr(
      node, with, node->clock.empty() ? flowing : &node->clock);
  if (property == nullptr || node->clock.empty()) return property;
  VpiObject* clocked = with.build.alloc();
  clocked->type = vpiClockedProp;
  clocked->clocking_event = VpiEventCondition(node->clock, with);
  clocked->children.push_back(property);
  return clocked;
}

void VpiRecordAssertionLocation(VpiObject* obj, const SourceRange& range,
                                SimContext& ctx) {
  const SourceManager& sources = ctx.GetDiag().Sources();
  if (sources.IsProtected(range.start)) obj->is_protected = true;
  const SourceLoc kStart = sources.ResolveToOrigin(range.start);
  obj->file = std::string(sources.FilePath(kStart.file_id));
  obj->start_line = static_cast<int>(kStart.line);
  obj->column = static_cast<int>(kStart.column);
  const SourceLoc kEnd = sources.ResolveToOrigin(range.end);
  obj->end_line = static_cast<int>(kEnd.line);
  obj->end_column = static_cast<int>(kEnd.column);
}

void VpiRecordWrittenLocation(VpiObject* obj, SourceLoc loc, SimContext& ctx) {
  if (!loc.IsValid()) return;
  const SourceManager& sources = ctx.GetDiag().Sources();
  if (sources.IsProtected(loc)) obj->is_protected = true;
  const SourceLoc kWritten = sources.ResolveToOrigin(loc);
  obj->line_no = static_cast<int>(kWritten.line);
  obj->file = std::string(sources.FilePath(kWritten.file_id));
}

VpiObject* VpiMakeItemAssertion(const RtlirAssertion& assertion,
                                VpiObject* scope, SimContext& ctx,
                                const VpiStmtBuild& with) {
  const ModuleItem& item = *assertion.item;
  if (item.body != nullptr && item.body->is_deferred) return nullptr;
  VpiObject* obj = MakeConcurrentAssertion(item, scope, ctx, with.build);
  if (item.body != nullptr) {
    VpiFillAssertionClock(obj, *item.body, with);
    if (assertion.leading_clock != nullptr) {
      obj->clocking_event = VpiEventCondition(*assertion.leading_clock, with);
    }
  }
  if (!item.prop_instance_name.empty() && item.assert_expr != nullptr) {
    VpiMakePropertyInst(
        obj, *item.assert_expr,
        item.body != nullptr ? item.body->assert_disable_iff : nullptr, with);
  } else if (item.body != nullptr) {
    VpiMakePropertySpec(obj, *item.body, with);
  }
  with.statement(item.assert_pass_stmt, obj);
  obj->else_stmt = with.statement(item.assert_fail_stmt, obj);
  return obj;
}

}  // namespace delta
