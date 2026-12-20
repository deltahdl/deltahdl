#pragma once

#include <functional>
#include <string_view>
#include <vector>

namespace delta {

struct Expr;
class Arena;
class SimContext;

struct UnpackStep {
  const Expr* target = nullptr;
  std::function<void()> write_back = {};
};

struct UnpackPlan {
  std::vector<UnpackStep> steps = {};
  std::vector<std::string_view> written = {};
  bool holds_cycle = false;
  bool skips_a_value = false;
  bool leaves_an_array = false;
  bool names_an_assoc = false;
};

void PlanUnpackInto(const Expr* target, SimContext& ctx, Arena& arena,
                    UnpackPlan& plan);

}  // namespace delta
