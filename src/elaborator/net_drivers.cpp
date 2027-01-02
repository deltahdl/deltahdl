#include "elaborator/net_drivers.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <optional>
#include <ranges>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/operand_bits.h"
#include "elaborator/storage_shape.h"
#include "parser/ast_expr.h"

namespace delta {

static OperandBits Overlap(const OperandBits& a, const OperandBits& b) {
  const uint64_t kLow = std::max(a.low, b.low);
  const uint64_t kEnd = std::min(a.low + a.width, b.low + b.width);
  return {kLow, kEnd > kLow ? kEnd - kLow : 0};
}

bool Meet(const OperandBits& a, const OperandBits& b) {
  return Overlap(a, b).width != 0;
}

std::optional<NetParts> PartsOfNets(const Expr* operand,
                                    const NetNaming& naming) {
  NetParts parts;
  if (operand->kind == ExprKind::kConcatenation) {
    for (const Expr* element : operand->elements) {
      std::optional<NetParts> inner = PartsOfNets(element, naming);
      if (!inner) return std::nullopt;
      std::ranges::move(*inner, std::back_inserter(parts));
    }
    return parts;
  }
  const Expr* root = RootOfOperand(operand);
  if (root->kind != ExprKind::kIdentifier) return std::nullopt;
  const std::optional<OperandBits> kBits = naming.bits_of(operand);
  if (!kBits) return std::nullopt;
  parts.push_back({root->text, naming.stored_as(root->text), *kBits});
  return parts;
}

uint64_t WidthOfParts(const NetParts& parts) {
  uint64_t width = 0;
  for (const NetPart& part : parts) width += part.bits.width;
  return width;
}

NetParts PartsUnder(const NetParts& parts, const OperandBits& bits) {
  NetParts under;
  uint64_t at = 0;
  for (const NetPart& part : parts | std::views::reverse) {
    const OperandBits kShared = Overlap(bits, {at, part.bits.width});
    if (kShared.width != 0) {
      under.push_back({part.name,
                       part.net,
                       {part.bits.low + kShared.low - at, kShared.width}});
    }
    at += part.bits.width;
  }
  return under;
}

std::vector<OperandBits> WithoutRepeats(std::vector<OperandBits> spans) {
  std::ranges::sort(spans, {}, &OperandBits::low);
  std::vector<OperandBits> apart;
  for (const OperandBits& span : spans) {
    if (apart.empty() || !Meet(apart.back(), span)) {
      apart.push_back(span);
      continue;
    }
    OperandBits& last = apart.back();
    last.width =
        std::max(last.low + last.width, span.low + span.width) - last.low;
  }
  return apart;
}

bool NetDrivers::Drive(const NetPart& part, bool through_port) {
  std::vector<Driver>& drivers = drivers_[part.net];
  const bool kCountsAll = through_port || joined_.contains(part.net);
  const bool kMeets = std::ranges::any_of(drivers, [&](const Driver& earlier) {
    return (kCountsAll || earlier.through_port) &&
           Meet(earlier.bits, part.bits);
  });
  drivers.push_back({part.bits, through_port});
  return kMeets;
}

bool NetDrivers::Drives(std::string_view net, const OperandBits& bits) const {
  const auto kDrivers = drivers_.find(net);
  return kDrivers != drivers_.end() &&
         std::ranges::any_of(kDrivers->second, [&](const Driver& driver) {
           return Meet(driver.bits, bits);
         });
}

bool NetDrivers::Join(std::string_view net) {
  if (!joined_.insert(net).second) return false;
  const std::vector<Driver>& drivers = drivers_[net];
  for (size_t i = 0; i < drivers.size(); ++i) {
    for (size_t j = i + 1; j < drivers.size(); ++j) {
      if (Meet(drivers[i].bits, drivers[j].bits)) return true;
    }
  }
  return false;
}

void NetDrivers::StandFor(const Expr* port_expr, NetParts parts) {
  port_parts_.insert_or_assign(port_expr, std::move(parts));
}

const NetParts* NetDrivers::StoodForBy(const Expr* port_expr) const {
  auto found = port_parts_.find(port_expr);
  return found != port_parts_.end() ? &found->second : nullptr;
}

std::vector<OperandBits> NetDrivers::DrivenBitsOf(const NetParts& port) const {
  std::vector<OperandBits> driven;
  uint64_t at = 0;
  for (const NetPart& part : port | std::views::reverse) {
    auto found = drivers_.find(part.net);
    if (found != drivers_.end()) {
      for (const Driver& driver : found->second) {
        const OperandBits kShared = Overlap(driver.bits, part.bits);
        if (kShared.width != 0)
          driven.push_back({at + kShared.low - part.bits.low, kShared.width});
      }
    }
    at += part.bits.width;
  }
  return driven;
}

void NetDrivers::Clear() {
  drivers_.clear();
  joined_.clear();
  port_parts_.clear();
}

}  // namespace delta
