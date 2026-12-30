#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator_class_lookup.h"
#include "elaborator/type_eval.h"
#include "parser/ast_class.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_class_params.h"
#include "simulator/eval_function_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"

namespace delta {

static const DataType* ClassTypedefNamed(const ClassDecl* cls,
                                         std::string_view name) {
  for (const ClassMember* m : cls->members) {
    if (m->kind == ClassMemberKind::kTypedef && m->name == name)
      return &m->typedef_item->typedef_type;
  }
  return nullptr;
}

using PrefixedTypes = std::map<std::string, DataType>;

static const DataType* NextAlong(const DataType& cur, const ClassDecl* cls,
                                 const TypedefMap& type_params,
                                 PrefixedTypes& prefixed) {
  if (cur.scope_name.empty()) {
    const auto kBound = type_params.find(cur.type_name);
    return kBound != type_params.end() ? &kBound->second
                                       : ClassTypedefNamed(cls, cur.type_name);
  }
  std::optional<DataType> bound = ThroughBoundPrefix(cur, type_params);
  if (!bound) return nullptr;
  return &prefixed.try_emplace(TypeChainKey(cur), std::move(*bound))
              .first->second;
}

DataType ClassPropertyType(const DataType& type, const ClassDecl* cls,
                           const TypedefMap& type_params) {
  if (cls == nullptr || type.kind != DataTypeKind::kNamed ||
      type.packed_dim_left != nullptr || !type.extra_packed_dims.empty())
    return type;
  if (type.scope_name.empty() && !TypeParamNamedBy(cls, type.type_name).empty())
    return type;
  PrefixedTypes prefixed;
  const std::vector<const DataType*> kChain =
      ChainOfTypes(type, [&](const DataType& named) {
        return NextAlong(named, cls, type_params, prefixed);
      });
  const DataType& end = *kChain.back();
  const bool kAggregate =
      end.kind == DataTypeKind::kStruct || end.kind == DataTypeKind::kUnion;
  return kAggregate ? type : end;
}

bool NamesNestedClass(const DataType& type, const ClassTypeInfo& info) {
  if (type.kind != DataTypeKind::kNamed || !type.scope_name.empty())
    return false;
  for (const ClassTypeInfo* scope = &info; scope != nullptr;
       scope = scope->enclosing) {
    for (const ClassTypeInfo* cls = scope; cls != nullptr; cls = cls->parent) {
      if (DeclaresTypeName(*cls->decl, type.type_name))
        return FindNestedClass(cls->decl, type.type_name) != nullptr;
    }
  }
  return false;
}

uint32_t ClassScopedTypeWidth(const DataType& type, const TypedefMap& types,
                              const ScopeMap& scope) {
  if (type.kind != DataTypeKind::kNamed) return EvalTypeWidth(type, {}, scope);
  if (type.packed_dim_left == nullptr || FindNamedType(type, types) == nullptr)
    return 0;
  return EvalTypeWidth(type, types, scope);
}

bool ClassPropertyIs4State(const DataType& type, const TypedefMap& types,
                           const SimContext& ctx) {
  if (type.kind == DataTypeKind::kNamed &&
      FindNamedType(type, types) == nullptr && !DeclaredTypeIsReal(type, ctx))
    return DeclaredTypeIs4State(type, ctx);
  return Is4stateType(type, types);
}

bool ClassPropertyIsSigned(const DataType& type, const TypedefMap& types,
                           const SimContext& ctx) {
  if (type.kind != DataTypeKind::kNamed) return IsSignedType(type, {});
  if (type.packed_dim_left != nullptr) return false;
  return FindNamedType(type, types) != nullptr
             ? IsSignedType(type, types)
             : DeclaredTypeIsSigned(type, ctx);
}

}  // namespace delta
