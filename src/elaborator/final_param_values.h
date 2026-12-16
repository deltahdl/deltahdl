#pragma once

#include <string>
#include <unordered_map>

namespace delta {

struct CompilationUnit;
struct RtlirModule;
struct RtlirParamDecl;

using ModulePaths = std::unordered_map<const RtlirModule*, std::string>;

class FinalParamValues {
 public:
  void Learn(const ModulePaths& paths);
  void Give(const std::string& inst_path, RtlirParamDecl& param) const;

 private:
  std::unordered_map<std::string, const RtlirParamDecl*> by_path_;
};

bool WritesADefparam(const CompilationUnit& unit);

}  // namespace delta
