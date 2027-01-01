#pragma once

#include <cstddef>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/types.h"
#include "elaborator/const_eval.h"
#include "elaborator/rtlir.h"
#include "parser/ast_design.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

struct ScopeOnPath {
  const RtlirModule* mod = nullptr;
  std::size_t path_from = 0;
};

struct ReachedObject {
  std::string path;
  const Expr* whole = nullptr;
  std::optional<NetType> net;
  std::vector<ScopeOnPath> through;
};

using InterfaceBehindPort = std::function<const RtlirModule*(
    const RtlirModule& holder, const RtlirPort& port)>;

struct PathSources {
  const CompilationUnit& unit;
  const ScopeMap& constants;
  InterfaceBehindPort interface_behind;
};

class ObjectFinder {
 public:
  ObjectFinder(const RtlirModule& mod, PathSources sources);

  std::optional<ReachedObject> Find(const Expr* operand);

 private:
  struct Step {
    std::string_view name;
    std::string selects;
  };

  struct Place {
    const RtlirModule* mod = nullptr;
    std::vector<const std::vector<ModuleItem*>*> written = {};
  };

  struct DeclaredObject {
    std::optional<NetType> net;
  };

  using Objects = std::unordered_map<std::string_view, DeclaredObject>;

  bool AppendSteps(const Expr* path, std::vector<Step>& steps) const;

  std::optional<Place> Below(const Place& at, const Step& step) const;

  std::optional<Place> HolderNamed(const Expr* holder,
                                   ReachedObject& object) const;

  const Objects& ObjectsOf(const RtlirModule& mod);

  std::optional<DeclaredObject> ObjectIn(const Place& at,
                                         std::string_view name);

  const RtlirModule& mod_;
  PathSources sources_;
  std::unordered_map<const RtlirModule*, Objects> objects_;
};

}  // namespace delta
