#pragma once

#include <cstddef>
#include <optional>
#include <vector>

#include "elaborator/const_eval.h"

namespace delta {

struct Expr;
struct ModuleItem;
struct RtlirModule;

class GenerateBodyScope {
 public:
  GenerateBodyScope(const std::vector<ModuleItem*>& items,
                    const RtlirModule& mod);
  ~GenerateBodyScope();
  GenerateBodyScope(const GenerateBodyScope&) = delete;
  GenerateBodyScope& operator=(const GenerateBodyScope&) = delete;

  void Declare(const ModuleItem& item);

 private:
  bool built_;
  RegisteredGenScopeGuard blocks_;
  std::size_t enclosing_;
};

std::optional<bool> UnbuiltMethodIsConstant(const Expr& call);

}  // namespace delta
