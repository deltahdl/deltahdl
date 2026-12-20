#pragma once

#include <string_view>
#include <unordered_map>
#include <vector>

#include "common/types.h"
#include "elaborator/part_reads.h"

namespace delta {

struct Expr;
struct Process;
class SimContext;

using PartGates =
    std::unordered_map<std::string_view, std::vector<const Expr*>>;

void GatePartReads(const std::vector<PartRead>& reads, SimContext& ctx,
                   std::vector<std::string_view>& names, PartGates& gates);

class PartWatch {
 public:
  PartWatch(const std::vector<const Expr*>& parts, Process* proc,
            SimContext& ctx);

  bool Moved() const;

 private:
  std::vector<Logic4Snapshot> Read() const;

  const std::vector<const Expr*>* parts_;
  Process* proc_;
  SimContext* ctx_;
  std::vector<Logic4Snapshot> held_;
};

}  // namespace delta
