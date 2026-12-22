#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <ostream>
#include <sstream>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/types.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

struct MemoryVcd {
  Arena arena;
  std::stringbuf text;
  VcdWriter vcd{std::make_unique<std::ostream>(&text)};

  std::string Added(const std::function<void(VcdWriter&)>& write) {
    const std::size_t kBefore = text.str().size();
    write(vcd);
    return text.str().substr(kBefore);
  }

  Logic4Vec Bits(std::string_view digits) {
    Logic4Vec value =
        MakeLogic4Vec(arena, static_cast<uint32_t>(digits.size()));
    for (std::size_t i = 0; i < digits.size(); ++i) {
      const char kDigit = digits[digits.size() - 1 - i];
      const uint64_t kMask = uint64_t{1} << (i % 64);
      if (kDigit == '1' || kDigit == 'x') value.words[i / 64].aval |= kMask;
      if (kDigit == 'z' || kDigit == 'x') value.words[i / 64].bval |= kMask;
    }
    return value;
  }

  Variable* Holding(std::string_view digits) {
    auto* var = arena.Create<Variable>();
    var->value = Bits(digits);
    return var;
  }
};

struct VcdStep {
  const char* name;
  void (*write)(VcdWriter&);
  const char* text;
};

inline constexpr std::array<VcdStep, 7> kDumpingSteps = {{
    {"every value", [](VcdWriter& vcd) { vcd.DumpAllValues(); },
     "$dumpvars\n$end\n"},
    {"every value at a time", [](VcdWriter& vcd) { vcd.DumpAllValues(5); },
     "#5\n$dumpvars\n$end\n"},
    {"the values of a scope",
     [](VcdWriter& vcd) { vcd.DumpScopeSelectedValues({"top"}, 0); },
     "$dumpvars\n$end\n"},
    {"the values of a scope at a time",
     [](VcdWriter& vcd) { vcd.DumpScopeSelectedValues({"top"}, 0, 6); },
     "#6\n$dumpvars\n$end\n"},
    {"a checkpoint", [](VcdWriter& vcd) { vcd.DumpAll(); }, "$dumpall\n$end\n"},
    {"a checkpoint at a time", [](VcdWriter& vcd) { vcd.DumpAll(7); },
     "#7\n$dumpall\n$end\n"},
    {"a time", [](VcdWriter& vcd) { vcd.WriteTimestamp(8); }, "#8\n"},
}};
