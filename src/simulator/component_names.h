#pragma once

#include <cstdint>
#include <map>
#include <unordered_map>
#include <utility>
#include <vector>

namespace delta {

struct Expr;
struct Stmt;

enum class Naming : uint8_t { kStrict, kAhead };

struct NamedPath {
  Expr* node = nullptr;
  uint64_t scope = 0;
};

using NamedOperands = std::vector<Expr*>;

struct ComponentCopies {
  std::map<std::pair<const Expr*, uint64_t>, NamedPath> reached;
  std::map<std::pair<const Expr*, NamedOperands>, Expr*> exprs;
  std::map<std::pair<const Stmt*, NamedOperands>, Stmt*> stmts;
};

class ComponentNames {
 public:
  void Enable() { enabled_ = true; }
  bool Enabled() const { return enabled_; }

  bool LeavesAPathToName(const Expr* expr);
  const Expr* AsWritten(const Expr* expr) const;
  void NoteCopy(const Expr* copy, const Expr* written, Naming naming);

  ComponentCopies& Copies(Naming naming) {
    return naming == Naming::kStrict ? strict_ : ahead_;
  }

 private:
  struct NodeFacts {
    bool leaves_a_path = false;
    const Expr* written = nullptr;
  };

  bool enabled_ = false;
  std::unordered_map<const Expr*, NodeFacts> facts_;
  ComponentCopies strict_;
  ComponentCopies ahead_;
};

}  // namespace delta
