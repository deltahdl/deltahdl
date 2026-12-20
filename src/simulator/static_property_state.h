#pragma once

#include <map>
#include <string>
#include <string_view>
#include <vector>

#include "common/types.h"
#include "simulator/assoc_index.h"

namespace delta {

struct ClassTypeInfo;
class SimContext;

bool StaticPropertySharesItsContents(const ClassTypeInfo& cls,
                                     std::string_view member, SimContext& ctx);

bool StaticPropertyKeepsElementsApart(const ClassTypeInfo& cls,
                                      std::string_view member, SimContext& ctx);

class StaticPropertyState {
 public:
  StaticPropertyState(const ClassTypeInfo& cls, std::string_view member,
                      SimContext& ctx);

  bool Moved() const;

 private:
  struct Contents {
    std::map<std::string, Logic4Snapshot> values;
    std::vector<AssocIndex> indexes;
  };

  Contents Read() const;

  const ClassTypeInfo* cls_;
  std::string member_;
  bool is_shared_;
  Contents held_;
};

}  // namespace delta
