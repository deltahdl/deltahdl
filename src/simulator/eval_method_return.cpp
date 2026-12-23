#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/class_specialization.h"
#include "simulator/declared_class_key.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/variable.h"

namespace delta {

ScopeMap ClassConstantScope(const ClassTypeInfo* cls) {
  std::vector<std::string_view> names;
  names.reserve(cls->decl->params.size());
  for (const auto& [kPname, kPexpr] : cls->decl->params)
    names.push_back(kPname);
  for (const auto* m : cls->decl->members) {
    if (m->kind == ClassMemberKind::kProperty && m->is_param)
      names.push_back(m->name);
  }
  std::erase_if(names, [cls](std::string_view name) {
    return !cls->static_properties.contains(std::string(name));
  });
  ScopeMap scope;
  for (std::string_view name : names) {
    scope[name] = static_cast<int64_t>(
        cls->static_properties.at(std::string(name)).ToUint64());
  }
  return scope;
}

static uint32_t ComputeMethodReturnWidth(const DataType& type, SimContext& ctx,
                                         const ClassTypeInfo* cls) {
  const ScopeMap kScope = ClassConstantScope(cls);
  bool unfolded =
      type.packed_dim_left != nullptr && PackedDimProduct(type, kScope) == 0;
  uint32_t width = unfolded ? 0 : EvalTypeWidth(type, {}, kScope);
  if (width == 0 && !unfolded) width = ctx.FindTypeWidth(type.type_name);
  if (width == 0) width = DeclaredTypeWidth(type, ctx);
  return width == 0 ? 32 : width;
}

Variable* CreateMethodReturnVariable(ClassMethodTarget target,
                                     SimContext& ctx) {
  const ModuleItem* method = target.method;
  const DataType* declared =
      TypeOfThisNamed(&method->return_type, ctx.CurrentMethodClass(), ctx);
  const DataType* own = RunningClassScalarType(*declared, ctx);
  const DataType& type = own != nullptr ? *own : *declared;
  Variable* ret_var = ctx.CreateLocalVariable(
      method->name, ComputeMethodReturnWidth(type, ctx, target.param_cls),
      DeclaredTypeIsSigned(type, ctx));
  ret_var->is_4state = DeclaredTypeIs4State(type, ctx);
  ret_var->is_real = DeclaredTypeIsReal(type, ctx);
  return ret_var;
}

}  // namespace delta
