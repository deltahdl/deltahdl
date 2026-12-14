#include <cstddef>
#include <cstdio>
#include <vector>

#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_constants.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_model_helpers1.h"
#include "simulator/vpi_model_helpers2.h"
#include "simulator/vpi_model_helpers3.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {

bool VpiIsAssertionType(int type) {
  switch (type) {
    case vpiAssert:
    case vpiAssume:
    case vpiCover:
    case vpiRestrict:
    case vpiImmediateAssert:
    case vpiImmediateAssume:
    case vpiImmediateCover:
    case vpiSequenceInst:
    case vpiPropertyInst:
      return true;
    default:
      return false;
  }
}

bool VpiIsConstraintItemType(int type) {
  switch (type) {
    case vpiConstraintOrdering:
    case vpiImplication:
    case vpiConstrIf:
    case vpiConstrIfElse:
    case vpiConstrForEach:
    case vpiDistribution:
    case vpiSoftDisable:
      return true;
    default:
      return VpiIsExprType(type) || VpiIsVariablesType(type);
  }
}

bool VpiIsConstraintExprContainerType(int type) {
  switch (type) {
    case vpiImplication:
    case vpiConstrIf:
    case vpiConstrIfElse:
    case vpiConstrForEach:
      return true;
    default:
      return false;
  }
}

VpiHandle VpiConstraintConditionExpr(VpiHandle container) {
  if (!container) return nullptr;
  switch (container->type) {
    case vpiImplication:
    case vpiConstrIf:
    case vpiConstrIfElse:
      break;
    default:
      return nullptr;
  }
  for (auto* child : container->children) {
    if (VpiIsExprType(child->type) || VpiIsVariablesType(child->type)) {
      return child;
    }
  }
  return nullptr;
}

bool VpiIsClassMethodType(int type) {
  switch (type) {
    case vpiFunction:
    case vpiTask:
      return true;
    default:
      return false;
  }
}

bool VpiIsClassMemberValueType(int type) {
  return VpiIsVariablesType(type) || type == vpiNamedEvent ||
         type == vpiNamedEventArray;
}

bool VpiIsConcurrentAssertionType(int type) {
  switch (type) {
    case vpiAssert:
    case vpiAssume:
    case vpiCover:
    case vpiRestrict:
      return true;
    default:
      return false;
  }
}

bool VpiIsConcurrentAssertionPropertyType(int type) {
  return type == vpiPropertyInst || type == vpiPropertySpec;
}

VpiHandle VpiConcurrentAssertionProperty(VpiHandle assertion) {
  if (!assertion) return nullptr;
  for (auto* child : assertion->children) {
    if (VpiIsConcurrentAssertionPropertyType(child->type)) return child;
  }
  return nullptr;
}

VpiHandle VpiConcurrentAssertionClockingEvent(VpiHandle assertion) {
  return assertion != nullptr ? assertion->clocking_event : nullptr;
}

bool VpiConcurrentAssertionHasPassStmt(int type) {
  switch (type) {
    case vpiAssert:
    case vpiAssume:
    case vpiCover:
      return true;
    default:
      return false;
  }
}

bool VpiConcurrentAssertionHasElseStmt(int type) {
  return type == vpiAssert || type == vpiAssume;
}

static std::vector<VpiHandle> ActionStmts(VpiHandle assertion) {
  std::vector<VpiHandle> stmts;
  for (auto* child : assertion->children) {
    if (VpiIsScopeBodyStmtObject(child)) stmts.push_back(child);
  }
  return stmts;
}

static VpiHandle PassAction(VpiHandle assertion) {
  std::vector<VpiHandle> stmts = ActionStmts(assertion);
  std::erase(stmts, assertion->else_stmt);
  return stmts.empty() ? nullptr : stmts.front();
}

static VpiHandle ElseAction(VpiHandle assertion) {
  if (assertion->else_stmt != nullptr) return assertion->else_stmt;
  std::vector<VpiHandle> stmts = ActionStmts(assertion);
  return stmts.size() < 2 ? nullptr : stmts[1];
}

VpiHandle VpiConcurrentAssertionStmt(VpiHandle assertion) {
  if (!assertion || !VpiConcurrentAssertionHasPassStmt(assertion->type)) {
    return nullptr;
  }
  return PassAction(assertion);
}

VpiHandle VpiConcurrentAssertionElseStmt(VpiHandle assertion) {
  if (!assertion || !VpiConcurrentAssertionHasElseStmt(assertion->type)) {
    return nullptr;
  }
  return ElseAction(assertion);
}

bool VpiIsImmediateAssertionType(int type) {
  switch (type) {
    case vpiImmediateAssert:
    case vpiImmediateAssume:
    case vpiImmediateCover:
      return true;
    default:
      return false;
  }
}

bool VpiImmediateAssertionHasElseStmt(int type) {
  return type == vpiImmediateAssert || type == vpiImmediateAssume;
}

VpiHandle VpiImmediateAssertionExpr(VpiHandle assertion) {
  if (!assertion) return nullptr;
  for (auto* child : assertion->children) {
    if (VpiIsOperandObject(child)) return child;
  }
  return nullptr;
}

VpiHandle VpiImmediateAssertionStmt(VpiHandle assertion) {
  return assertion != nullptr ? PassAction(assertion) : nullptr;
}

VpiHandle VpiImmediateAssertionElseStmt(VpiHandle assertion) {
  if (!assertion) return nullptr;
  if (!VpiImmediateAssertionHasElseStmt(assertion->type)) return nullptr;
  return ElseAction(assertion);
}

bool VpiIsSequenceExprType(int type) {
  switch (type) {
    case vpiOperation:
    case vpiSequenceInst:
    case vpiDistribution:
    case vpiConstant:
    case vpiRefObj:
      return true;
    default:
      return false;
  }
}

std::vector<VpiHandle> VpiSequenceInstArguments(
    const std::vector<VpiSequenceFormal>& formals,
    const std::vector<VpiHandle>& provided) {
  std::vector<VpiHandle> arguments;
  arguments.reserve(formals.size());
  for (size_t i = 0; i < formals.size(); ++i) {
    VpiHandle actual = i < provided.size() ? provided[i] : nullptr;
    arguments.push_back(actual != nullptr ? actual : formals[i].default_value);
  }
  return arguments;
}

VpiHandle VpiSequenceInstDecl(VpiHandle sequence_inst) {
  return sequence_inst == nullptr ? nullptr : sequence_inst->sequence_decl;
}

bool VpiIsMatchItemType(int type) {
  switch (type) {
    case vpiAssignment:
    case vpiFuncCall:
    case vpiTaskCall:
      return true;
    default:
      return false;
  }
}

std::vector<VpiHandle> VpiExprMatchItems(VpiHandle expr) {
  std::vector<VpiHandle> items;
  if (!expr) return items;
  for (auto* child : expr->children) {
    if (VpiIsMatchItemType(child->type)) items.push_back(child);
  }
  return items;
}

bool VpiIsPropertyExprType(int type) {
  switch (type) {
    case vpiOperation:
    case vpiMulticlockSequenceExpr:
    case vpiPropertyInst:
    case vpiClockedProp:
    case vpiCaseProperty:
      return true;
    default:
      return false;
  }
}

std::vector<VpiHandle> VpiNexttimeOperands(VpiHandle property,
                                           VpiHandle constant,
                                           bool constant_differs_from_one) {
  std::vector<VpiHandle> operands = {property};
  if (constant != nullptr && constant_differs_from_one) {
    operands.push_back(constant);
  }
  return operands;
}

std::vector<VpiHandle> VpiAlwaysEventuallyOperands(VpiHandle property,
                                                   VpiHandle left_range,
                                                   VpiHandle right_range) {
  std::vector<VpiHandle> operands = {property};
  if (left_range != nullptr) operands.push_back(left_range);
  if (right_range != nullptr) operands.push_back(right_range);
  return operands;
}

std::vector<VpiHandle> VpiCaseItemConditions(VpiHandle case_item) {
  if (!case_item) return {};
  return case_item->children;
}

VpiHandle VpiCasePropertyConditionExpr(VpiHandle case_property) {
  if (!case_property) return nullptr;
  for (auto* child : case_property->children) {
    if (child->type == vpiCasePropertyItem) continue;
    if (VpiIsExprType(child->type) || child->type == vpiExpr ||
        VpiIsOperandObject(child)) {
      return child;
    }
  }
  return nullptr;
}

VpiHandle VpiClockingEvent(VpiHandle obj) {
  if (!obj) return nullptr;
  if (obj->clocking_event != nullptr) return obj->clocking_event;
  for (auto* child : obj->children) {
    if (child->type == vpiEventControl) return child;
  }
  return nullptr;
}

std::vector<VpiHandle> VpiPropFormals(VpiHandle property_decl) {
  std::vector<VpiHandle> formals;
  if (!property_decl) return formals;
  for (auto* child : property_decl->children) {
    if (child->type == vpiPropFormalDecl) formals.push_back(child);
  }
  return formals;
}

int VpiPropFormalDirection(bool is_local_variable_argument) {
  return is_local_variable_argument ? vpiInput : vpiNoDirection;
}

VpiHandle VpiPropFormalInitExpr(VpiHandle formal) {
  if (!formal) return nullptr;
  for (auto* child : formal->children) {
    if (child->type == vpiNamedEvent || VpiIsPropertyExprType(child->type) ||
        VpiIsOperandObject(child)) {
      return child;
    }
  }
  return nullptr;
}

std::vector<VpiHandle> VpiPropertyInstArguments(
    const std::vector<VpiPropertyFormal>& formals,
    const std::vector<VpiHandle>& provided) {
  std::vector<VpiHandle> arguments;
  arguments.reserve(formals.size());
  for (size_t i = 0; i < formals.size(); ++i) {
    VpiHandle actual = i < provided.size() ? provided[i] : nullptr;
    arguments.push_back(actual != nullptr ? actual : formals[i].default_value);
  }
  return arguments;
}

VpiHandle VpiPropertyInstDecl(VpiHandle property_inst) {
  return property_inst == nullptr ? nullptr : property_inst->property_decl;
}

std::vector<VpiHandle> VpiSeqFormals(VpiHandle sequence_decl) {
  std::vector<VpiHandle> formals;
  if (!sequence_decl) return formals;
  for (auto* child : sequence_decl->children) {
    if (child->type == vpiSeqFormalDecl) formals.push_back(child);
  }
  return formals;
}

VpiHandle VpiSeqDeclBodyExpr(VpiHandle sequence_decl) {
  return sequence_decl == nullptr ? nullptr : sequence_decl->body;
}

VpiHandle VpiSeqFormalInitExpr(VpiHandle formal) {
  if (!formal) return nullptr;
  for (auto* child : formal->children) {
    if (child->type == vpiNamedEvent || VpiIsSequenceExprType(child->type) ||
        VpiIsOperandObject(child)) {
      return child;
    }
  }
  return nullptr;
}

VpiHandle VpiLetFormalDefault(VpiHandle formal) {
  if (!formal) return nullptr;
  for (auto* child : formal->children) {
    if (VpiIsExprType(child->type)) return child;
  }
  return nullptr;
}

std::vector<VpiHandle> VpiLetExprArguments(
    const std::vector<VpiLetFormal>& formals,
    const std::vector<VpiHandle>& provided) {
  std::vector<VpiHandle> arguments;
  arguments.reserve(formals.size());
  for (size_t i = 0; i < formals.size(); ++i) {
    VpiHandle actual = i < provided.size() ? provided[i] : nullptr;
    arguments.push_back(actual != nullptr ? actual : formals[i].default_value);
  }
  return arguments;
}

bool VpiSimpleExprBitSelectConstantSelect(bool all_indices_constant,
                                          bool parent_constant_select) {
  return all_indices_constant && parent_constant_select;
}

bool VpiBitSelectConstantSelectOf(VpiHandle select) {
  if (!select || select->type != vpiBitSelect) return false;

  bool all_indices_constant = select->index_expr == nullptr ||
                              VpiIsElaborationConstant(select->index_expr);
  for (const VpiObject* child : select->children) {
    if (!VpiIsExprType(child->type)) continue;
    if (!VpiIsElaborationConstant(child)) all_indices_constant = false;
  }

  VpiHandle parent = select->parent;
  bool parent_constant_select = false;
  if (parent != nullptr) {
    if (parent->type == vpiBitSelect) {
      parent_constant_select = VpiBitSelectConstantSelectOf(parent);
    } else if (parent->type == vpiVarSelect) {
      parent_constant_select = VpiVarSelectConstantSelectOf(parent);
    } else {
      parent_constant_select = !parent->automatic;
    }
  }

  return VpiSimpleExprBitSelectConstantSelect(all_indices_constant,
                                              parent_constant_select);
}

bool VpiIsDynamicPrefixSourceType(int type) {
  if (VpiIsNetsType(type) || VpiIsVariablesType(type)) return true;
  switch (type) {
    case vpiRefObj:
    case vpiParameter:
    case vpiSpecParam:
    case vpiVarSelect:
    case vpiBitSelect:
    case vpiPartSelect:
    case vpiIndexedPartSelect:
    case vpiNamedEvent:
    case vpiNamedEventArray:
      return true;
    default:
      return false;
  }
}

bool VpiObjectHasActual(int actual_origin, bool has_current_actual) {
  switch (actual_origin) {
    case kVpiActualStaticElab:
    case kVpiActualFrameVar:
      return true;
    case kVpiActualLexicalDefn:
    case kVpiActualClassTypespec:
    case kVpiActualTaskFuncVar:
      return false;
    case kVpiActualBySimTime:
    default:
      return has_current_actual;
  }
}

void VpiCollectConstraintExprs(VpiObject* ref, VpiObject* iter) {
  for (auto* expr : ref->constraint_exprs) {
    iter->children.push_back(expr);
  }
}

}  // namespace delta
