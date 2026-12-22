#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <format>
#include <optional>
#include <string>
#include <string_view>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/types.h"
#include "common/whole_file.h"
#include "parser/ast_expr.h"
#include "simulator/assoc_index.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/memory_selection.h"
#include "simulator/memory_text.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/statement_assign_internal.h"

namespace delta {

namespace {

void SettleUnknownBits(Logic4Vec& number) {
  for (uint32_t w = 0; w < number.nwords; ++w) {
    number.words[w].aval &= ~number.words[w].bval;
    number.words[w].bval = 0;
  }
}

bool HasOnesAbove(const Logic4Vec& number, uint32_t width) {
  uint64_t above = 0;
  for (uint32_t w = 0; w < number.nwords; ++w) {
    const Logic4Word& word = number.words[w];
    const uint64_t kWithin = w * 64 < width ? WordMaskWithinWidth(width, w) : 0;
    above |= word.aval & ~word.bval & ~kWithin;
  }
  return above != 0;
}

bool IsEnumerator(const EnumTypeInfo& type, const Logic4Vec& number) {
  const uint64_t kMask = WordMaskWithinWidth(type.width, 0);
  const uint64_t kValue = number.words[0].aval & kMask;
  const uint64_t kUnknown = number.words[0].bval & kMask;
  return std::ranges::any_of(type.members, [&](const EnumMemberInfo& member) {
    return (member.value & kMask) == kValue && member.xz == kUnknown;
  });
}

class MemoryLoader {
 public:
  MemoryLoader(const MemoryTask& task, const MemorySelection& selection,
               std::string_view text)
      : task_(task),
        memory_(selection.memory),
        range_(selection.range),
        words_(task, selection.memory),
        scanner_(task, text),
        address_(range_.start.value_or(memory_.low)) {}

  void Run();

 private:
  const MemoryTask& task_;
  const NamedMemory& memory_;
  const MemoryRange& range_;
  MemoryWords words_;
  MemoryTextScanner scanner_;
  AssocIndex address_;
  bool text_has_address_ = false;
  bool has_surplus_ = false;

  bool Proceed();
  bool MoveToAddress();
  bool FillWord();
  std::optional<Logic4Vec> WordValue() const;
  void Report(std::string_view fault, Subclause clause) const;
  void WarnOfWordCount() const;
};

void MemoryLoader::Run() {
  scanner_.Advance();
  bool going = true;
  while (going) going = Proceed();
  if (scanner_.Kind() == MemoryToken::kEnd) WarnOfWordCount();
}

bool MemoryLoader::Proceed() {
  if (scanner_.Kind() == MemoryToken::kNumber) return FillWord();
  return scanner_.Kind() == MemoryToken::kAddress && MoveToAddress();
}

bool MemoryLoader::MoveToAddress() {
  address_ = memory_.AddressInText(
      ParseMemoryNumber(task_.arena, scanner_.Digits(), true, 0));
  text_has_address_ = true;
  const bool kHeld = memory_.Holds(address_, task_.arena);
  const bool kPastTheMemory = !range_.finish.has_value() && !kHeld;
  if (range_.start.has_value() &&
      (range_.Before(address_) || range_.Past(address_) || kPastTheMemory)) {
    Report("file address outside the range given by the task",
           Subclause("21.4"));
    return false;
  }
  if (words_.HasInnerDimensions() && !kHeld) {
    Report("file address outside the highest dimension's range",
           Subclause("21.4.3"));
    return false;
  }
  scanner_.Advance();
  return true;
}

bool MemoryLoader::FillWord() {
  if (range_.Past(address_)) {
    has_surplus_ = true;
    scanner_.Advance();
    return true;
  }
  const bool kHeld = memory_.Holds(address_, task_.arena);
  bool readable = true;
  const bool kWhole = words_.Visit(address_, [&](const Expr* word) {
    if (scanner_.Kind() != MemoryToken::kNumber) return false;
    const std::optional<Logic4Vec> kValue = WordValue();
    if (!kValue.has_value()) {
      readable = false;
      return false;
    }
    if (kHeld) PerformBlockingAssign(word, *kValue, task_.ctx, task_.arena);
    scanner_.Advance();
    return true;
  });
  if (kWhole) address_ = address_.Stepped(range_.down);
  return readable;
}

std::optional<Logic4Vec> MemoryLoader::WordValue() const {
  Logic4Vec number = ParseMemoryNumber(task_.arena, scanner_.Digits(),
                                       task_.is_hex, memory_.width);
  if (!memory_.is_4state) SettleUnknownBits(number);
  const bool kTooWide = HasOnesAbove(number, memory_.width);
  if (memory_.enumeration != nullptr) {
    if (kTooWide || !IsEnumerator(*memory_.enumeration, number)) {
      Report("value out of range for the enumerated type", Subclause("21.4.2"));
      return std::nullopt;
    }
  } else if (kTooWide && !memory_.is_4state) {
    Report("value out of range for the 2-state element type",
           Subclause("21.4.2"));
    return std::nullopt;
  }
  return ResizeToWidth(number, memory_.width, task_.arena);
}

void MemoryLoader::Report(std::string_view fault, Subclause clause) const {
  task_.ctx.GetDiag().Error(task_.loc, std::format("{}: {}", task_.name, fault),
                            clause);
}

void MemoryLoader::WarnOfWordCount() const {
  if (!range_.finish.has_value() || text_has_address_) return;
  if (!has_surplus_ && range_.Past(address_)) return;
  task_.ctx.GetDiag().Warning(
      task_.loc,
      std::format("{}: number of data words differs from the address range",
                  task_.name),
      Subclause("21.4"));
}

}  // namespace

void LoadMemory(const MemoryTask& task, const MemorySelection& selection,
                std::string_view text) {
  MemoryLoader(task, selection, text).Run();
}

Logic4Vec EvalReadmem(const Expr* expr, SimContext& ctx, Arena& arena) {
  const MemoryTask kTask = MemoryTaskOf(*expr, ctx, arena);
  const LhsIndexPin kPin(expr->args[1], ctx, arena);
  const std::optional<MemorySelection> kSelection =
      SelectMemory(kTask, MemoryRequestOf(*expr, 1));
  if (!kSelection.has_value()) return MakeLogic4VecVal(arena, 1, 0);

  const std::string kFilename = EvalStringArg(expr->args[0], ctx, arena);
  const WholeFile kFile = ReadWholeFile(std::fopen(kFilename.c_str(), "rb"));
  if (kFile.Read()) {
    LoadMemory(kTask, *kSelection, kFile.text);
  } else {
    ctx.GetDiag().Warning(
        expr->args[0]->range.start,
        std::format("{}: {}", kTask.name,
                    kFile.Failure("file '" + kFilename + "'")),
        Subclause::None());
  }
  return MakeLogic4VecVal(arena, 1, 0);
}

}  // namespace delta
