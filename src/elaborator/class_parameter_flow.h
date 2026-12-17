#pragma once

#include <map>
#include <string_view>
#include <vector>

#include "common/source_loc.h"

namespace delta {

struct ClassDecl;

struct ClassParameter {
  const ClassDecl* cls = nullptr;
  std::string_view name = {};

  auto operator<=>(const ClassParameter&) const = default;
};

class ClassParameterFlow {
 public:
  void KeepBound(const ClassParameter& read, SourceLoc bound);

  void Pass(const ClassParameter& from, const ClassParameter& into);

  std::vector<SourceLoc> BoundsReached(const ClassParameter& from) const;

 private:
  std::map<ClassParameter, std::vector<SourceLoc>> bounds_;
  std::map<ClassParameter, std::vector<ClassParameter>> passes_;
};

}  // namespace delta
