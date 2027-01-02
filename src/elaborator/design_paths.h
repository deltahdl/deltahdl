#pragma once

#include <cstddef>
#include <deque>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/types.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_scopes.h"
#include "elaborator/variable_writers.h"
#include "parser/ast_expr.h"

namespace delta {

struct ReachedObject {
  const RtlirModule* holder = nullptr;
  std::string instance = {};
  std::string name = {};
  std::optional<NetType> net = std::nullopt;
  std::size_t steps = 0;
};

struct ReachedSubroutine {
  const RtlirModule* holder = nullptr;
  std::string instance = {};
  std::string scope = {};
  const ModuleItem* item = nullptr;
};

class DesignPaths {
 public:
  explicit DesignPaths(const RtlirDesign& design);

  std::optional<ReachedObject> Find(const std::vector<PathStep>& path,
                                    const std::string& from);

  std::optional<ReachedSubroutine> FindSubroutine(
      const std::vector<PathStep>& path, const std::string& from) const;

 private:
  struct Place {
    const RtlirModule* mod = nullptr;
    std::string path = {};
    std::string instance = {};
    std::string prefix = {};
    std::string above = {};
    bool sees_above = false;
  };

  struct Joined {
    const Place& parent;
    const RtlirPort& port;
    const Expr& connection;
  };

  using Objects = std::unordered_map<std::string_view, std::optional<NetType>>;

  void AddInstance(Place instance);
  void AddBlock(const Place& instance, const HierPath& block);
  void LeaveUnjoined(const RtlirPort& port, const std::string& instance);
  void JoinPortsBelow(const Place& instance);
  void JoinPort(const Joined& joined, const std::string& path);
  std::vector<const Place*> ElementsOf(const Place& parent,
                                       std::string_view array) const;
  const Place* ScopeOf(const Place& parent, const Expr& connection) const;
  const Place* ScopeNamed(const Place& parent, std::string_view name) const;
  const Place* At(const std::string& path) const;
  const Objects& ObjectsOf(const RtlirModule& mod);
  std::optional<ReachedObject> Below(const Place& from,
                                     const std::vector<PathStep>& path,
                                     std::size_t first, bool may_be_object);
  std::optional<ReachedSubroutine> SubroutineBelow(
      const Place& from, const std::vector<PathStep>& path,
      std::size_t first) const;

  std::deque<Place> places_;
  std::unordered_map<std::string, const Place*> by_path_;
  std::unordered_map<std::string, const Place*> by_stored_name_;
  std::unordered_map<const RtlirModule*, Objects> objects_;
};

}  // namespace delta
