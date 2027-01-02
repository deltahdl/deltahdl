#pragma once

#include <cstddef>
#include <deque>
#include <optional>
#include <string_view>
#include <vector>

#include "elaborator/elaborator_class_typedef_specialization.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/struct_member_selects.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

struct CompilationUnit;

struct HeldObject {
  std::size_t handle_steps = 0;
  ClassSpecialization handle = {};
  const ClassMember* shared = nullptr;
};

struct ObjectPath {
  const RtlirModule& holder;
  std::string_view object;
  const std::vector<PathStep>& path;
  std::size_t steps;
};

class HandlePaths {
 public:
  explicit HandlePaths(const CompilationUnit& unit) : unit_(unit) {}

  std::optional<HeldObject> Follow(const ObjectPath& written);

 private:
  SitedType MemberAt(const SitedType& aggregate, std::string_view name);
  const ClassDecl* ClassAt(const SitedType& handle,
                           const ObjectPath& written) const;

  const CompilationUnit& unit_;
  std::deque<DataType> member_types_;
};

bool ReachesBehindHandle(const CompilationUnit& unit, const RtlirModule& mod,
                         const GenBlockPrefixes& blocks, const Expr& target);

}  // namespace delta
