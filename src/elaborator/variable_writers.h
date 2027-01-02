#pragma once

#include <cstdint>
#include <functional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/outer_part.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"

namespace delta {

class ClassPropertyDriverNames;

enum class WriterKind : std::uint8_t {
  kContinuous,
  kProcedure,
  kAlwaysComb,
  kAlwaysLatch,
  kAlwaysFF,
  kCalled,
  kSubroutine,
};

inline constexpr std::string_view kRootOfDesign = "$root";

struct PathStep {
  std::string_view name;
  std::string selects = {};
  bool is_fixed = true;
};

struct Writer {
  WriterKind kind = WriterKind::kContinuous;
  const ModuleItem* item = nullptr;
  const Expr* target = nullptr;
  std::vector<PathStep> path = {};
  std::string written = {};
  std::string part = {};
  std::string driver = {};
  SourceLoc loc = {};
  HierPath seen_from = {};
  bool is_port = false;
  bool writes_variables = true;
  bool drives_outward = true;
  bool names_net = false;
  OuterPart outer = {};
  bool is_call_by_path = false;
  const Expr* call = nullptr;
  const Expr* of_default = nullptr;
};

bool IsSubroutine(const ModuleItem& item);

bool IsCallee(const ModuleItem& item);

WriterKind KindWhenCalled(WriterKind caller, const ModuleItem& called);

bool WritesAPart(const Writer& writer);

std::vector<PathStep> PathOfTarget(const Expr& target,
                                   const ScopeMap& constants);

struct ScopeWriters {
  HierPath block = {};
  std::vector<Writer> writers = {};
};

using WritersOfModules =
    std::unordered_map<const RtlirModule*, std::vector<ScopeWriters>>;

struct FoundName {
  bool is_declared = false;
  const ModuleItem* item = nullptr;
};

struct WriterSources {
  const RtlirModule& mod;
  const HierPath& block;
  std::vector<const std::vector<ModuleItem*>*> bodies = {};
  const ScopeMap& constants;
  ClassPropertyDriverNames& names;
  std::function<bool(std::string_view root, SourceLoc loc)> names_net;
  std::function<bool(const RtlirModuleInst&, const RtlirPortBinding&)>
      drives_outward = {};
  std::function<FoundName(const std::vector<ModuleItem*>& imports,
                          const Expr& name)>
      imported_by = {};
  std::function<bool(std::string_view name)> declared_around = {};
  std::function<const ModuleItem*(const Expr& name, const ModuleItem* caller)>
      called_outside = {};
  std::function<const std::vector<Writer>&(const ModuleItem& subroutine)>
      writers_of_outer = {};
};

std::vector<Writer> WritersAmong(const std::vector<const ModuleItem*>& items,
                                 const WriterSources& sources);

std::vector<Writer> WritersInOuter(const ModuleItem& subroutine,
                                   const WriterSources& sources);

}  // namespace delta
