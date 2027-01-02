#pragma once

#include <cstdint>
#include <functional>
#include <limits>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "elaborator/storage_shape.h"
#include "parser/ast_expr.h"

namespace delta {

struct NetPart {
  std::string_view name;
  std::string_view net;
  OperandBits bits;
};

using NetParts = std::vector<NetPart>;

struct NetNaming {
  std::function<std::string_view(std::string_view)> stored_as;
  std::function<std::optional<OperandBits>(const Expr*)> bits_of;
};

std::optional<NetParts> PartsOfNets(const Expr* operand,
                                    const NetNaming& naming);

bool Meet(const OperandBits& a, const OperandBits& b);

uint64_t WidthOfParts(const NetParts& parts);

NetParts PartsUnder(const NetParts& parts, const OperandBits& bits);

std::vector<OperandBits> WithoutRepeats(std::vector<OperandBits> spans);

class NetDrivers {
 public:
  static constexpr OperandBits kEveryBit{0,
                                         std::numeric_limits<uint64_t>::max()};

  bool Drive(const NetPart& part, bool through_port);

  [[nodiscard]] bool Drives(std::string_view net,
                            const OperandBits& bits) const;

  bool Join(std::string_view net);

  void StandFor(const Expr* port_expr, NetParts parts);

  [[nodiscard]] const NetParts* StoodForBy(const Expr* port_expr) const;

  [[nodiscard]] std::vector<OperandBits> DrivenBitsOf(
      const NetParts& port) const;

  void Clear();

 private:
  struct Driver {
    OperandBits bits;
    bool through_port = false;
  };

  std::unordered_map<std::string_view, std::vector<Driver>> drivers_;
  std::unordered_set<std::string_view> joined_;
  std::unordered_map<const Expr*, NetParts> port_parts_;
};

}  // namespace delta
