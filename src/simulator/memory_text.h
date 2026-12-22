#pragma once

#include <cstdint>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/memory_selection.h"

namespace delta {

enum class MemoryToken : uint8_t { kNumber, kAddress, kEnd, kFault };

class MemoryTextScanner {
 public:
  MemoryTextScanner(const MemoryTask& task, std::string_view text)
      : task_(task), rest_(text) {}

  MemoryToken Kind() const { return kind_; }
  std::string_view Digits() const { return digits_; }

  void Advance();

 private:
  const MemoryTask& task_;
  std::string_view rest_;
  std::string_view digits_;
  MemoryToken kind_ = MemoryToken::kEnd;

  void ReportToken(std::string_view token) const;
};

Logic4Vec ParseMemoryNumber(Arena& arena, std::string_view digits, bool is_hex,
                            uint32_t least_width);

}  // namespace delta
