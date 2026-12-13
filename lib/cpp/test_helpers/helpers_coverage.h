#pragma once

#include <string>
#include <string_view>

#include "simulator/coverage.h"
#include "simulator/coverage_types.h"
#include "simulator/covergroup_instance.h"
#include "simulator/sim_context.h"
#include "simulator/variable.h"

using namespace delta;

inline const CoverGroup* CoverGroupHeldBy(SimContext& ctx,
                                          std::string_view variable) {
  const Variable* handle = ctx.FindVariable(variable);
  if (handle == nullptr) return nullptr;
  const CovergroupInstance* inst =
      ctx.Covergroups().Held(handle->value.ToUint64());
  return inst == nullptr ? nullptr : inst->group;
}

inline std::string FirstCoverpointHits(SimContext& ctx,
                                       std::string_view variable) {
  const CoverGroup* group = CoverGroupHeldBy(ctx, variable);
  if (group == nullptr || group->coverpoints.empty()) return "no coverpoint";
  std::string hits;
  for (const CoverBin& bin : group->coverpoints[0].bins) {
    hits += bin.name + "=" + std::to_string(bin.hit_count) + " ";
  }
  return hits;
}

inline CoverGroup* SetupTwoPointCross(CoverageDB& db) {
  auto* g = db.CreateGroup("cg");
  CoverageDB::AddCoverPoint(g, "a");
  CoverageDB::AddCoverPoint(g, "b");
  CrossCover cross;
  cross.name = "aXb";
  cross.coverpoint_names = {"a", "b"};
  CrossBin cb;
  cb.name = "a0_b0";
  cb.value_sets = {{0}, {0}};
  cross.bins.push_back(cb);
  cb.name = "a1_b1";
  cb.value_sets = {{1}, {1}};
  cross.bins.push_back(cb);
  CoverageDB::AddCross(g, cross);
  return g;
}
