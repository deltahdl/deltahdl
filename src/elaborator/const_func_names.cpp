#include "elaborator/const_func_names.h"

#include <cstddef>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "elaborator/const_eval_internal.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/type_ref_walks.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

const std::vector<Expr*>* NoUnpackedDims() {
  static const std::vector<Expr*> kNone;
  return &kNone;
}

class NameCollector {
 public:
  NameCollector(const ConstFuncSeverityCall& call, Arena& arena)
      : call_(call), arena_(arena) {}

  ConstFuncNames Collect() {
    const ModuleItem& func = *call_.func;
    names_.values.reserve(func.func_args.size() + 1);
    names_.values.push_back({func.name, &func.return_type, NoUnpackedDims()});
    for (const FunctionArg& formal : func.func_args) {
      names_.values.push_back(
          {formal.name, &formal.data_type, &formal.unpacked_dims});
    }
    bool reached = false;
    for (const Stmt* s : func.func_body_stmts)
      reached = reached || ReachesCall(s);
    return std::move(names_);
  }

 private:
  bool ReachesCall(const Stmt* s) {
    if (s == nullptr) return false;
    if (s->expr == call_.task) return true;
    Declare(*s);
    const size_t kValues = names_.values.size();
    const size_t kTypes = names_.types.size();
    DeclareLoopVariables(*s);
    bool reached = false;
    ForEachChildStmt(
        s, [&](const Stmt* sub) { reached = reached || ReachesCall(sub); });
    if (reached) return true;
    names_.values.resize(kValues);
    names_.types.resize(kTypes);
    return false;
  }

  void Declare(const Stmt& s) {
    if (s.decl_item != nullptr) {
      DeclareEnumConstants(s.decl_item->typedef_type);
      names_.types.push_back(s.decl_item);
    }
    if (s.var_name.empty()) return;
    DeclareEnumConstants(s.var_decl_type);
    names_.values.push_back(
        {s.var_name, &s.var_decl_type, &s.var_unpacked_dims});
  }

  void DeclareLoopVariables(const Stmt& s) {
    for (size_t i = 0; i < s.for_init_types.size(); ++i) {
      if (s.for_init_types[i].kind == DataTypeKind::kImplicit) continue;
      names_.values.push_back({ExprIdent(s.for_inits[i]->lhs),
                               &s.for_init_types[i], NoUnpackedDims()});
    }
  }

  void DeclareEnumConstants(const DataType& type) {
    ForEachEnumTypeIn(type, [this](std::string_view,
                                   const DataType& enumeration) {
      for (const EnumMember& member : enumeration.enum_members) {
        for (std::string& name :
             EnumMemberDeclaredNames(member, call_.locals)) {
          names_.values.push_back({*arena_.Create<std::string>(std::move(name)),
                                   &enumeration, NoUnpackedDims()});
        }
      }
    });
  }

  const ConstFuncSeverityCall& call_;
  Arena& arena_;
  ConstFuncNames names_;
};

}  // namespace

ConstFuncNames NamesVisibleAt(const ConstFuncSeverityCall& call, Arena& arena) {
  return NameCollector(call, arena).Collect();
}

}  // namespace delta
