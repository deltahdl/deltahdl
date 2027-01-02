#pragma once

#include <string_view>

#include "common/source_loc.h"

namespace delta {

struct AssertionRead {
  std::string_view name;
  SourceLoc loc;
  bool heads_member_access = false;
  bool may_name_type = false;
  bool may_name_sequence = false;
};

struct AssertionInstanceArg {
  std::string_view callee;
  SourceLoc loc;
};

}  // namespace delta
