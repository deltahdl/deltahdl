#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

#include "common/packed_range.h"

namespace delta {

class Arena;
class SimContext;
struct Expr;
struct Variable;

struct SelectedShape {
  uint32_t width = 0;
  size_t unpacked = 0;
  std::vector<PackedRange> packed = {};
  bool is_string = false;
};

std::optional<size_t> UnpackedDimsNamed(std::string_view name, SimContext& ctx);

std::optional<SelectedShape> ClassPropertyShape(const Expr* root,
                                                SimContext& ctx);

uint32_t SelectExprWidth(const Variable& var, const Expr* sel, SimContext& ctx,
                         Arena& arena);

uint32_t DeclaredSelectWidth(const Expr* sel, SimContext& ctx, Arena& arena);

}  // namespace delta
