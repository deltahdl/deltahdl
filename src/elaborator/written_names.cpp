#include "elaborator/written_names.h"

#include <algorithm>
#include <cstddef>
#include <initializer_list>
#include <iterator>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "elaborator/assertion_walk.h"
#include "elaborator/elaborator_validate_internal.h"
#include "parser/ast_class.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

void CollectEach(std::initializer_list<Expr*> exprs, WrittenNames& names) {
  for (Expr* e : exprs) CollectWrittenNames(e, names);
}

void CollectAll(const std::vector<Expr*>& exprs, WrittenNames& names) {
  for (Expr* e : exprs) CollectWrittenNames(e, names);
}

void CollectRanges(const std::vector<std::pair<Expr*, Expr*>>& ranges,
                   WrittenNames& names) {
  for (const auto& [kLeft, kRight] : ranges)
    CollectEach({kLeft, kRight}, names);
}

void CollectEvents(const std::vector<EventExpr>& events, WrittenNames& names) {
  for (const EventExpr& event : events)
    CollectEach({event.signal, event.iff_condition}, names);
}

void CollectDelay(const SeqCycleDelay& delay, WrittenNames& names) {
  CollectWrittenNames(delay.min_expr, names);
  if (delay.max_expr != delay.min_expr)
    CollectWrittenNames(delay.max_expr, names);
}

void CollectMatchItems(const std::vector<SeqMatchAssign>& items,
                       WrittenNames& names) {
  for (const SeqMatchAssign& item : items)
    CollectEach({item.target, item.rhs, item.call}, names);
}

void CollectSequence(const SeqLinearBody& body, WrittenNames& names) {
  ForEachBody(body, [&](const SeqLinearBody& part) {
    CollectAll(part.operands, names);
    for (const SeqCycleDelay& delay : part.delays) CollectDelay(delay, names);
    for (const SeqRepetition& count : part.repetitions)
      CollectDelay(count, names);
    for (const SeqThroughout& guard : part.throughouts)
      CollectWrittenNames(guard.cond, names);
    for (const auto& items : part.match_items) CollectMatchItems(items, names);
    CollectMatchItems(part.first_match_items, names);
    for (const auto& clock : part.clocks) CollectEvents(clock, names);
    CollectEvents(part.clock_out, names);
  });
}

void CollectProperty(const PropertyExprNode* tree, WrittenNames& names) {
  ForEachTreeNode(tree, [&](const PropertyExprNode& node) {
    CollectWrittenNames(node.boolean, names);
    CollectWrittenNames(node.range_min, names);
    if (node.range_max != node.range_min)
      CollectWrittenNames(node.range_max, names);
    CollectEvents(node.clock, names);
    for (const auto& values : node.case_values) CollectAll(values, names);
    if (node.sequence == nullptr) return;
    CollectEvents(node.sequence->seq_clock, names);
    CollectSequence(node.sequence->seq_linear, names);
  });
}

std::unordered_set<std::string_view> RandsequenceNames(const Stmt& stmt) {
  std::unordered_set<std::string_view> own;
  for (const RsProduction& production : stmt.rs_productions) {
    own.insert(production.name);
    for (const FunctionArg& port : production.ports) own.insert(port.name);
  }
  return own;
}

void CollectAssertionOfStmt(const Stmt& stmt, WrittenNames& names) {
  CollectWrittenNames(stmt.assert_disable_iff, names);
  CollectEvents(stmt.assert_clock, names);
  CollectProperty(stmt.assert_property, names);
  if (stmt.assert_sequence != nullptr)
    CollectSequence(stmt.assert_sequence->seq_linear, names);
}

void CollectLocals(const std::vector<SeqLocalDecl>& locals,
                   WrittenNames& names) {
  for (const SeqLocalDecl& local : locals) {
    CollectWrittenNames(local.named_type, names);
    CollectRanges(local.packed_dims, names);
    CollectWrittenNames(local.init, names);
  }
}

void CollectValueRanges(const std::vector<CovergroupValueRange>& ranges,
                        WrittenNames& names) {
  for (const CovergroupValueRange& range : ranges)
    CollectEach({range.lo, range.hi}, names);
}

void CollectBins(const BinsOrOptions& bins, WrittenNames& names) {
  CollectEach({bins.option.value, bins.array_size, bins.set_expr, bins.iff},
              names);
  CollectValueRanges(bins.ranges, names);
  for (const TransSet& set : bins.transitions) {
    for (const TransRangeList& step : set.steps) {
      CollectValueRanges(step.items, names);
      CollectEach({step.repeat_lo, step.repeat_hi}, names);
    }
  }
}

void CollectCoverPoint(const CoverPointDecl& point, WrittenNames& names) {
  CollectWrittenNames(point.data_type, names);
  CollectEach({point.expr, point.iff}, names);
  for (const BinsOrOptions& bins : point.bins) CollectBins(bins, names);
}

void CollectConstraints(const std::vector<ConstraintItem*>& items,
                        WrittenNames& names) {
  for (const ConstraintItem* item : items) {
    WrittenNames own;
    CollectWrittenNames(item->expr, own);
    for (const ConstraintDistItem& dist : item->dist)
      CollectEach({dist.value, dist.lo, dist.hi, dist.tolerance, dist.weight},
                  own);
    CollectAll(item->exprs, own);
    CollectAll(item->after, own);
    CollectConstraints(item->body, own);
    CollectConstraints(item->else_body, own);
    std::ranges::copy_if(own, std::back_inserter(names), [&](const Expr* name) {
      return std::ranges::find(item->loop_vars, name->text) ==
             item->loop_vars.end();
    });
  }
}

bool RandomizesItsScope(const Expr& call) {
  if (call.kind != ExprKind::kCall || call.inline_constraint == nullptr)
    return false;
  const Expr* callee = call.lhs;
  if (callee->kind == ExprKind::kIdentifier) return true;
  return callee->lhs->kind == ExprKind::kIdentifier &&
         callee->lhs->text == "std";
}

bool NamesANet(const Expr* e) {
  return e != nullptr && e->kind == ExprKind::kIdentifier &&
         e->scope_prefix.empty();
}

void CollectConnections(const ModuleItem& item, WrittenNames& names) {
  for (std::size_t i = 0; i < item.inst_ports.size(); ++i) {
    Expr* actual = item.inst_ports[i].second;
    if (item.inst_ports_implicit[i] || !NamesANet(actual))
      CollectWrittenNames(actual, names);
  }
  for (const auto* nets : {&item.gate_terminals, &item.alias_nets}) {
    for (Expr* net : *nets)
      if (!NamesANet(net)) CollectWrittenNames(net, names);
  }
}

void CollectClocking(const ModuleItem& item, WrittenNames& names) {
  CollectEvents(item.clocking_event, names);
  CollectEach({item.default_input_skew_delay, item.default_output_skew_delay},
              names);
  for (const ClockingSignalDecl& signal : item.clocking_signals) {
    CollectEach({signal.hier_expr, signal.skew_delay, signal.out_skew_delay},
                names);
  }
}

}  // namespace

void CollectWrittenNames(Expr* e, WrittenNames& names) {
  if (e == nullptr) return;
  if (e->kind == ExprKind::kIdentifier) {
    names.push_back(e);
    return;
  }
  if (e->kind == ExprKind::kMemberAccess) {
    CollectWrittenNames(e->lhs, names);
    return;
  }
  CollectEach({e->lhs, e->rhs, e->base, e->index, e->index_end, e->condition,
               e->true_expr, e->false_expr, e->repeat_count, e->with_expr,
               e->stream_range},
              names);
  CollectAll(e->args, names);
  CollectAll(e->elements, names);
  if (RandomizesItsScope(*e)) {
    CollectConstraints(e->inline_constraint->constraint_items, names);
    CollectAll(e->inline_constraint->constraint_exprs, names);
  }
}

void CollectWrittenNames(const DataType& type, WrittenNames& names) {
  CollectEach({type.type_ref_expr, type.packed_dim_left, type.packed_dim_right},
              names);
  CollectRanges(type.extra_packed_dims, names);
  CollectRanges(type.enum_array_dims, names);
  for (const StructMember& member : type.struct_members) {
    if (member.nested_type != nullptr)
      CollectWrittenNames(*member.nested_type, names);
    CollectEach({member.packed_dim_left, member.packed_dim_right}, names);
    CollectRanges(member.extra_packed_dims, names);
    CollectAll(member.unpacked_dims, names);
    CollectWrittenNames(member.init_expr, names);
  }
}

void CollectWrittenNames(const std::vector<FunctionArg>& formals,
                         WrittenNames& names) {
  for (const FunctionArg& formal : formals) {
    CollectWrittenNames(formal.data_type, names);
    CollectWrittenNames(formal.default_value, names);
    CollectAll(formal.unpacked_dims, names);
  }
}

void CollectWrittenNames(const Stmt& stmt, WrittenNames& names) {
  WrittenNames own;
  CollectWrittenNames(stmt.var_decl_type, own);
  for (const DataType& type : stmt.for_init_types)
    CollectWrittenNames(type, own);
  ForEachChildExpr(&stmt, [&](Expr* e) { CollectWrittenNames(e, own); });
  CollectAssertionOfStmt(stmt, own);
  const std::unordered_set<std::string_view> kProductions =
      RandsequenceNames(stmt);
  std::ranges::copy_if(own, std::back_inserter(names), [&](const Expr* name) {
    return !kProductions.contains(name->text);
  });
}

WrittenNames NamesWrittenInItem(const ModuleItem& item) {
  WrittenNames names;
  CollectWrittenNames(item.data_type, names);
  CollectWrittenNames(item.typedef_type, names);
  CollectAll(item.unpacked_dims, names);
  CollectEach({item.assign_lhs, item.assign_rhs, item.assign_delay,
               item.assign_delay_fall, item.assign_delay_decay, item.net_delay,
               item.net_delay_fall, item.net_delay_decay, item.gate_delay,
               item.gate_delay_fall, item.gate_delay_decay},
              names);
  CollectEvents(item.sensitivity, names);
  for (const auto& [kName, kValue] : item.inst_params)
    CollectWrittenNames(kValue, names);
  CollectRanges(item.inst_dims, names);
  CollectConnections(item, names);
  for (const auto& [kTarget, kValue] : item.defparam_assigns)
    CollectWrittenNames(kValue, names);
  CollectClocking(item, names);
  if (item.method_class.empty()) {
    CollectWrittenNames(item.return_type, names);
    CollectWrittenNames(item.func_args, names);
  }
  if (item.covergroup != nullptr) {
    CollectWrittenNames(item.covergroup->formals, names);
    CollectWrittenNames(item.covergroup->event.sample_formals, names);
  }
  return names;
}

WrittenNames NamesWrittenAsNets(const ModuleItem& item) {
  WrittenNames nets;
  for (std::size_t i = 0; i < item.inst_ports.size(); ++i) {
    Expr* actual = item.inst_ports[i].second;
    if (!item.inst_ports_implicit[i] && NamesANet(actual))
      nets.push_back(actual);
  }
  for (const auto* terminals : {&item.gate_terminals, &item.alias_nets})
    std::ranges::copy_if(*terminals, std::back_inserter(nets), NamesANet);
  return nets;
}

WrittenNames NamesWrittenInAssertion(const ModuleItem& item) {
  WrittenNames names;
  CollectEach({item.assert_expr, item.prop_body_expr, item.prop_disable_iff},
              names);
  CollectLocals(item.prop_locals, names);
  CollectLocals(item.seq_linear.locals, names);
  CollectEvents(item.prop_clock, names);
  CollectEvents(item.seq_clock, names);
  CollectProperty(item.prop_body_tree, names);
  CollectSequence(item.seq_linear, names);
  return names;
}

WrittenNames NamesWrittenInCovergroup(const CovergroupDecl& group) {
  WrittenNames names;
  CollectEvents(group.event.clocking, names);
  for (const CoverageSpecOrOption& item : group.items) {
    CollectWrittenNames(item.option.value, names);
    if (item.cover_point != nullptr)
      CollectCoverPoint(*item.cover_point, names);
    if (item.cover_cross != nullptr)
      CollectWrittenNames(item.cover_cross->iff, names);
  }
  return names;
}

}  // namespace delta
