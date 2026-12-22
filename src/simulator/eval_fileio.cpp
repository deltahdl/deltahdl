#include <array>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/types.h"
#include "parser/ast_expr.h"
#include "simulator/eval_class_array.h"
#include "simulator/eval_member_path.h"
#include "simulator/eval_string.h"
#include "simulator/eval_systask_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/statement_assign.h"
#include "simulator/variable.h"

namespace delta {

static uint32_t FdFromArg(const Expr* arg, SimContext& ctx, Arena& arena) {
  return static_cast<uint32_t>(EvalExpr(arg, ctx, arena).ToUint64());
}

static FILE* ReadableHandle(uint32_t fd, SimContext& ctx) {
  if (!ctx.IsFdReadable(fd)) {
    ctx.SetFileIoError(fd, EBADF, "file descriptor is not open for reading");
    return nullptr;
  }
  ctx.ClearFileIoError(fd);
  return ctx.GetFileHandle(fd);
}

static std::string ReadFgetsLine(FILE* fp, bool string_dest,
                                 uint32_t capacity) {
  std::string line;
  line.reserve(string_dest ? 0 : capacity);
  while (string_dest || line.size() < capacity) {
    int ch = std::fgetc(fp);
    if (ch == EOF) break;
    line.push_back(static_cast<char>(ch));
    if (ch == '\n') break;
  }
  return line;
}

static Logic4Vec EvalFgets(const Expr* expr, SimContext& ctx, Arena& arena) {
  uint32_t fd = FdFromArg(expr->args[1], ctx, arena);
  FILE* fp = ReadableHandle(fd, ctx);
  if (!fp) return MakeLogic4VecVal(arena, 32, 0);

  const Expr* dest = expr->args[0];
  Variable* var = nullptr;
  if (dest->kind == ExprKind::kIdentifier) var = ctx.FindVariable(dest->text);
  bool string_dest = var != nullptr && ctx.IsStringVariable(dest->text);
  uint32_t capacity = var ? var->value.width / 8 : 0;
  bool assign_dest = var == nullptr;
  if (assign_dest) {
    Logic4Vec held = EvalExpr(dest, ctx, arena);
    string_dest = held.is_string || NamesStringProperty(dest, ctx);
    capacity = held.width / 8;
  }
  if (!string_dest && capacity == 0) return MakeLogic4VecVal(arena, 32, 0);

  std::string line = ReadFgetsLine(fp, string_dest, capacity);

  if (line.empty()) return MakeLogic4VecVal(arena, 32, 0);

  uint32_t width = string_dest ? static_cast<uint32_t>(line.size()) * 8
                               : (var ? var->value.width : capacity * 8);
  Logic4Vec value = ScanStringToVec(arena, line, width);
  value.is_string = string_dest;
  if (assign_dest) {
    PerformBlockingAssign(dest, value, ctx, arena);
    return MakeLogic4VecVal(arena, 32, static_cast<uint64_t>(line.size()));
  }
  var->value = value;
  var->NotifyWatchers();
  return MakeLogic4VecVal(arena, 32, static_cast<uint64_t>(line.size()));
}

static Logic4Vec EvalFgetc(const Expr* expr, SimContext& ctx, Arena& arena) {
  uint32_t fd = FdFromArg(expr->args[0], ctx, arena);
  std::string& pushed = ctx.FdPushback(fd);
  if (!pushed.empty()) {
    auto ch = static_cast<unsigned char>(pushed.back());
    pushed.pop_back();
    ctx.ClearFileIoError(fd);
    return MakeLogic4VecVal(arena, 32, ch);
  }
  FILE* fp = ReadableHandle(fd, ctx);
  if (!fp) return MakeLogic4VecVal(arena, 32, 0xFFFFFFFF);

  int ch = std::fgetc(fp);
  if (ch == EOF) return MakeLogic4VecVal(arena, 32, 0xFFFFFFFF);
  return MakeLogic4VecVal(arena, 32, static_cast<uint64_t>(ch));
}

static Logic4Vec EvalFflush(const Expr* expr, SimContext& ctx, Arena& arena) {
  if (expr->args.empty()) {
    std::fflush(nullptr);
    return MakeLogic4VecVal(arena, 1, 0);
  }
  uint32_t descriptor = FdFromArg(expr->args[0], ctx, arena);
  if ((descriptor & SimContext::kFdMsb) != 0) {
    if (FILE* fp = ctx.GetFileHandle(descriptor)) std::fflush(fp);
  } else {
    for (FILE* fp : ctx.GetMcdFiles(descriptor)) std::fflush(fp);
  }
  return MakeLogic4VecVal(arena, 1, 0);
}

static Logic4Vec EvalFeof(const Expr* expr, SimContext& ctx, Arena& arena) {
  uint32_t fd = FdFromArg(expr->args[0], ctx, arena);
  FILE* fp = ctx.GetFileHandle(fd);
  bool detected =
      (fp != nullptr && std::feof(fp) != 0) || ctx.FdEofDetected(fd);
  return MakeLogic4VecVal(arena, 32, detected ? 1 : 0);
}

static Logic4Vec EvalFerror(const Expr* expr, SimContext& ctx, Arena& arena) {
  uint32_t fd = FdFromArg(expr->args[0], ctx, arena);

  int32_t code = 0;
  std::string msg;
  if (const auto* err = ctx.GetFileIoError(fd)) {
    code = err->code;
    msg = err->msg;
  } else if (FILE* fp = ctx.GetFileHandle(fd); fp && std::ferror(fp) != 0) {
    code = errno != 0 ? errno : EIO;
    msg = std::strerror(code);
  }

  StoreStringResult(expr->args[1], msg, ctx, arena);
  return MakeLogic4VecVal(arena, 32, static_cast<uint32_t>(code));
}

static Logic4Vec PositioningFailure(uint32_t fd, int32_t code, const char* what,
                                    SimContext& ctx, Arena& arena) {
  ctx.SetFileIoError(fd, code, what);
  return MakeLogic4VecVal(arena, 64, static_cast<uint64_t>(-1));
}

struct FilePlace {
  long offset;
  int whence;
};

static Logic4Vec Reposition(uint32_t fd, const FilePlace& place,
                            SimContext& ctx, Arena& arena) {
  FILE* fp = ctx.GetFileHandle(fd);
  if (!fp) {
    return PositioningFailure(
        fd, EBADF, "reposition on an invalid file descriptor", ctx, arena);
  }
  if (std::fseek(fp, place.offset, place.whence) != 0) {
    return PositioningFailure(fd, errno, std::strerror(errno), ctx, arena);
  }
  ctx.ClearFileIoError(fd);
  ctx.SetFdEofDetected(fd, false);
  ctx.FdPushback(fd).clear();
  return MakeLogic4VecVal(arena, 64, 0);
}

static Logic4Vec EvalFseek(const Expr* expr, SimContext& ctx, Arena& arena) {
  constexpr std::array<int, 3> kWhence = {SEEK_SET, SEEK_CUR, SEEK_END};
  uint32_t fd = FdFromArg(expr->args[0], ctx, arena);
  int64_t offset = LongintValue(EvalExpr(expr->args[1], ctx, arena));
  uint64_t operation = EvalExpr(expr->args[2], ctx, arena).ToUint64();
  if (operation >= kWhence.size()) {
    return PositioningFailure(fd, EINVAL, "invalid $fseek operation value", ctx,
                              arena);
  }
  return Reposition(
      fd,
      {.offset = static_cast<long>(offset), .whence = kWhence.at(operation)},
      ctx, arena);
}

static Logic4Vec EvalFtell(const Expr* expr, SimContext& ctx, Arena& arena) {
  uint32_t fd = FdFromArg(expr->args[0], ctx, arena);
  FILE* fp = ctx.GetFileHandle(fd);
  if (!fp) {
    return PositioningFailure(
        fd, EBADF, "position query on an invalid file descriptor", ctx, arena);
  }
  long pos = std::ftell(fp);
  if (pos < 0) {
    return PositioningFailure(fd, errno, std::strerror(errno), ctx, arena);
  }
  ctx.ClearFileIoError(fd);
  return MakeLogic4VecVal(arena, 64, static_cast<uint64_t>(pos));
}

static Logic4Vec EvalRewind(const Expr* expr, SimContext& ctx, Arena& arena) {
  return Reposition(FdFromArg(expr->args[0], ctx, arena),
                    {.offset = 0, .whence = SEEK_SET}, ctx, arena);
}

static Logic4Vec PushBackOntoUnreadableFd(int ch, uint32_t fd, SimContext& ctx,
                                          Arena& arena) {
  if (ctx.GetFileHandle(fd) == nullptr) {
    ctx.SetFileIoError(fd, EBADF, "file descriptor is not open");
    return MakeLogic4VecVal(arena, 32, 0xFFFFFFFF);
  }
  if (ch == EOF) {
    ctx.SetFileIoError(fd, EINVAL, "character push back was refused");
    return MakeLogic4VecVal(arena, 32, 0xFFFFFFFF);
  }
  ctx.FdPushback(fd).push_back(
      static_cast<char>(static_cast<unsigned char>(ch)));
  ctx.ClearFileIoError(fd);
  ctx.SetFdEofDetected(fd, false);
  return MakeLogic4VecVal(arena, 32, 0);
}

static Logic4Vec EvalUngetc(const Expr* expr, SimContext& ctx, Arena& arena) {
  auto ch = static_cast<int>(EvalExpr(expr->args[0], ctx, arena).ToUint64());
  uint32_t fd = FdFromArg(expr->args[1], ctx, arena);
  if (!ctx.IsFdReadable(fd)) {
    return PushBackOntoUnreadableFd(ch, fd, ctx, arena);
  }
  int result = std::ungetc(ch, ReadableHandle(fd, ctx));
  if (result == EOF) {
    ctx.SetFileIoError(fd, EINVAL, "character push back was refused");
    return MakeLogic4VecVal(arena, 32, 0xFFFFFFFF);
  }
  ctx.SetFdEofDetected(fd, false);
  return MakeLogic4VecVal(arena, 32, 0);
}

static std::string ReadFileContent(FILE* fp) {
  std::string content;
  int c = 0;
  while ((c = std::fgetc(fp)) != EOF) {
    content += static_cast<char>(c);
  }
  return content;
}

static bool ScanArgHasUnknownBits(const Expr* arg, SimContext& ctx,
                                  Arena& arena) {
  if (arg->kind == ExprKind::kStringLiteral) return false;
  Logic4Vec v = EvalExpr(arg, ctx, arena);
  for (uint32_t w = 0; w < v.nwords; ++w) {
    if (v.words[w].bval != 0) return true;
  }
  return false;
}

static bool IsScanSpace(char c) {
  return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f' ||
         c == '\v';
}

static Logic4Vec EvalFscanf(const Expr* expr, SimContext& ctx, Arena& arena) {
  if (expr->args.size() < 3) return MakeLogic4VecVal(arena, 32, 0);

  if (ScanArgHasUnknownBits(expr->args[1], ctx, arena)) {
    return MakeLogic4VecVal(arena, 32, 0xFFFFFFFF);
  }

  uint32_t fd = FdFromArg(expr->args[0], ctx, arena);
  FILE* fp = ReadableHandle(fd, ctx);
  if (!fp) return MakeLogic4VecVal(arena, 32, 0);

  long start = std::ftell(fp);
  std::string input = ReadFileContent(fp);
  std::fseek(fp, start, SEEK_SET);

  std::string fmt = ResolveFormatArg(expr->args[1], ctx, arena);
  size_t consumed = 0;
  bool hit_end = false;
  ScanRequest req{input,
                  fmt,
                  expr->args.data() + 2,
                  expr->args.size() - 2,
                  consumed,
                  expr->range.start,
                  &hit_end};
  uint32_t matched = RunScanf(req, ctx, arena);

  std::fseek(fp, start + static_cast<long>(consumed), SEEK_SET);

  ctx.SetFdEofDetected(fd, hit_end);

  if (matched == 0) {
    size_t p = consumed;
    while (p < input.size() && IsScanSpace(input[p])) ++p;
    if (p >= input.size()) return MakeLogic4VecVal(arena, 32, 0xFFFFFFFF);
  }
  return MakeLogic4VecVal(arena, 32, matched);
}

struct FileWord {
  Logic4Vec value;
  uint64_t bytes;
};

static size_t BytesOfWord(uint32_t width) {
  return (static_cast<size_t>(width) + 7) / 8;
}

static FileWord ReadFileWord(uint32_t width, FILE* fp, Arena& arena) {
  std::vector<uint8_t> bytes(BytesOfWord(width));
  const size_t kRead = std::fread(bytes.data(), 1, bytes.size(), fp);
  Logic4Vec whole =
      MakeLogic4VecVal(arena, static_cast<uint32_t>(bytes.size() * 8), 0);
  for (size_t i = 0; i < kRead; ++i) {
    const size_t kBit = (bytes.size() - 1 - i) * 8;
    whole.words[kBit / 64].aval |= uint64_t{bytes[i]} << (kBit % 64);
  }
  return {.value = ResizeToWidth(whole, width, arena), .bytes = kRead};
}

static FileWord ReadFileMembers(const StructTypeInfo& layout,
                                const Logic4Vec& held, FILE* fp, Arena& arena) {
  const size_t kMembers = layout.is_union ? 1 : layout.fields.size();
  FileWord loaded{.value = ExtractBitField(arena, held, 0, held.width),
                  .bytes = 0};
  for (size_t i = 0; i < kMembers; ++i) {
    const StructFieldInfo& member = layout.fields[i];
    const FileWord kWord = ReadFileWord(member.width, fp, arena);
    DepositBitField(loaded.value, member.bit_offset, kWord.value, member.width);
    loaded.bytes += kWord.bytes;
    if (kWord.bytes < BytesOfWord(member.width)) break;
  }
  return loaded;
}

static uint64_t LoadVariable(const Expr* dst, FILE* fp, SimContext& ctx,
                             Arena& arena) {
  const std::string kName = ArrayArgPath(dst, ctx, arena);
  if (ctx.FindQueue(kName) != nullptr || ctx.FindAssocArray(kName) != nullptr)
    return 0;
  const Logic4Vec kHeld = EvalExpr(dst, ctx, arena);
  const StructTypeInfo* layout = StructLayoutOfOperand(dst, ctx);
  const FileWord kLoaded = layout != nullptr && !layout->is_packed
                               ? ReadFileMembers(*layout, kHeld, fp, arena)
                               : ReadFileWord(kHeld.width, fp, arena);
  PerformBlockingAssign(dst, kLoaded.value, ctx, arena);
  return kLoaded.bytes;
}

struct FileMemory {
  int64_t low;
  uint32_t size;
  uint32_t width;
  std::function<void(uint32_t, const Logic4Vec&)> store;
};

static FileMemory MemoryOfVariables(const std::string& name,
                                    const ArrayInfo& info, SimContext& ctx) {
  const uint32_t kLow = info.lo;
  return {.low = static_cast<int32_t>(kLow),
          .size = info.size,
          .width = info.elem_width,
          .store = [name, kLow, &ctx](uint32_t at, const Logic4Vec& word) {
            Variable* element =
                ctx.FindVariable(name + "[" + std::to_string(kLow + at) + "]");
            if (element == nullptr) return;
            element->value = word;
            element->NotifyWatchers();
          }};
}

static std::optional<FileMemory> MemoryNamed(const Expr* dst, SimContext& ctx,
                                             Arena& arena) {
  const std::string kName = ArrayArgPath(dst, ctx, arena);
  if (const ArrayInfo* info = ctx.FindArrayInfo(kName))
    return MemoryOfVariables(kName, *info, ctx);
  ClassArrayRef ref;
  if (!ResolveClassArray(dst, ctx, arena, ref)) return std::nullopt;
  return FileMemory{
      .low = ref.lo,
      .size = ref.size,
      .width = ref.prop->width,
      .store = [ref, &ctx, &arena](uint32_t at, const Logic4Vec& word) {
        StoreClassArrayElement(ref, ref.lo + at, word, ctx, arena);
      }};
}

struct FileWindow {
  uint64_t first;
  uint64_t most;
};

static FileWindow WindowOfFread(const Expr* expr, int64_t low, SimContext& ctx,
                                Arena& arena) {
  FileWindow window{.first = 0, .most = std::numeric_limits<uint64_t>::max()};
  if (expr->args.size() > 2 && expr->args[2] != nullptr) {
    window.first = static_cast<uint64_t>(
        LongintValue(EvalExpr(expr->args[2], ctx, arena)) - low);
  }
  if (expr->args.size() > 3)
    window.most = EvalExpr(expr->args[3], ctx, arena).ToUint64();
  return window;
}

static uint64_t LoadMemory(const FileMemory& memory, const FileWindow& window,
                           FILE* fp, Arena& arena) {
  uint64_t total = 0;
  for (uint64_t at = window.first;
       at < memory.size && at - window.first < window.most; ++at) {
    const FileWord kWord = ReadFileWord(memory.width, fp, arena);
    if (kWord.bytes == 0) break;
    memory.store(static_cast<uint32_t>(at), kWord.value);
    total += kWord.bytes;
  }
  return total;
}

static Logic4Vec EvalFread(const Expr* expr, SimContext& ctx, Arena& arena) {
  uint32_t fd = FdFromArg(expr->args[1], ctx, arena);
  FILE* fp = ReadableHandle(fd, ctx);
  if (!fp) return MakeLogic4VecVal(arena, 32, 0);

  const Expr* dst = expr->args[0];
  const std::optional<FileMemory> kMemory = MemoryNamed(dst, ctx, arena);
  const uint64_t kBytes =
      kMemory.has_value()
          ? LoadMemory(*kMemory, WindowOfFread(expr, kMemory->low, ctx, arena),
                       fp, arena)
          : LoadVariable(dst, fp, ctx, arena);
  return MakeLogic4VecVal(arena, 32, kBytes);
}

Logic4Vec EvalFileIOSysCall(const Expr* expr, SimContext& ctx, Arena& arena,
                            std::string_view name) {
  if (name == "$fgets") return EvalFgets(expr, ctx, arena);
  if (name == "$fgetc") return EvalFgetc(expr, ctx, arena);
  if (name == "$fflush") return EvalFflush(expr, ctx, arena);
  if (name == "$feof") return EvalFeof(expr, ctx, arena);
  if (name == "$ferror") return EvalFerror(expr, ctx, arena);
  if (name == "$fseek") return EvalFseek(expr, ctx, arena);
  if (name == "$ftell") return EvalFtell(expr, ctx, arena);
  if (name == "$rewind") return EvalRewind(expr, ctx, arena);
  if (name == "$ungetc") return EvalUngetc(expr, ctx, arena);
  if (name == "$fscanf") return EvalFscanf(expr, ctx, arena);
  return EvalFread(expr, ctx, arena);
}

}  // namespace delta
