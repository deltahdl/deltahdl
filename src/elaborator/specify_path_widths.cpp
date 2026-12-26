#include "elaborator/specify_path_widths.h"

#include <algorithm>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/packed_range.h"
#include "common/source_loc.h"
#include "elaborator/bit_stream_width.h"
#include "elaborator/const_eval.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/specify_constants.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"

namespace delta {

std::optional<BitSpan> SelectedSpan(const SpecifyTerminal& t,
                                    const SpecifyConstants& constants) {
  const Expr* last = t.range_right != nullptr ? t.range_right : t.range_left;
  const std::optional<int64_t> kFirst = constants.Value(t.range_left);
  const std::optional<int64_t> kSecond = constants.Value(last);
  if (!kFirst || !kSecond) return std::nullopt;
  const PartSelectIndices kEnds = PartSelectTargetIndices(
      *kFirst, *kSecond, t.range_kind == SpecifyRangeKind::kPlusIndexed,
      t.range_kind == SpecifyRangeKind::kMinusIndexed);
  return BitSpan{.low = std::min(kEnds.first, kEnds.second),
                 .high = std::max(kEnds.first, kEnds.second)};
}

bool IsSimplePath(const SpecifyPathDecl& path) {
  return path.edge == SpecifyEdge::kNone && path.data_source == nullptr;
}

namespace {

class PathWidthCheck {
 public:
  PathWidthCheck(const RtlirModule& instance, const ScopeMap& constants,
                 const ExprTypeScope& types, DiagEngine& diag)
      : constants_(instance, constants), types_(types), diag_(diag) {}

  void Judge(const SpecifyItem& item) {
    if (item.kind != SpecifyItemKind::kPathDecl) return;
    if (item.path.path_kind != SpecifyPathKind::kParallel) return;
    if (item.path.src_ports.size() != 1 || item.path.dst_ports.size() != 1) {
      return;
    }
    const SpecifyTerminal& destination = item.path.dst_ports.front();
    if (!IsSimplePath(item.path)) {
      JudgeEdgePathDestination(destination, item.loc);
      return;
    }
    const std::optional<int64_t> kFrom = WidthOf(item.path.src_ports.front());
    const std::optional<int64_t> kTo = WidthOf(destination);
    if (kFrom && kTo && *kFrom != *kTo) {
      ReportOnce(item.loc,
                 "parallel path source and destination must have "
                 "equal bit widths",
                 Subclause("30.4.5"));
    }
  }

 private:
  struct Measure {
    int64_t bits = 1;
    bool is_array = false;
  };

  void JudgeEdgePathDestination(const SpecifyTerminal& t, SourceLoc loc) {
    const std::string_view kForm = FormOtherThanOneBit(t);
    if (kForm.empty()) return;
    ReportOnce(loc,
               std::format("destination '{}' of an edge-sensitive parallel "
                           "path is {}, where a scalar port or a bit-select "
                           "is required",
                           t.name, kForm),
               Subclause("30.4.3"));
  }

  std::string_view FormOtherThanOneBit(const SpecifyTerminal& t) const {
    if (NamesSeveral(t)) return "a part-select";
    const std::optional<Measure> kEach = MeasureOfEach(t);
    if (!kEach || kEach->bits <= 1) return {};
    if (t.range_kind == SpecifyRangeKind::kBitSelect)
      return "an element of several bits";
    return kEach->is_array ? "an array" : "a vector";
  }

  static bool NamesSeveral(const SpecifyTerminal& t) {
    return t.range_kind != SpecifyRangeKind::kNone &&
           t.range_kind != SpecifyRangeKind::kBitSelect;
  }

  std::optional<int64_t> WidthOf(const SpecifyTerminal& t) const {
    const std::optional<Measure> kEach = MeasureOfEach(t);
    if (!kEach) return std::nullopt;
    if (!NamesSeveral(t)) return kEach->bits;
    const std::optional<BitSpan> kSpan = SelectedSpan(t, constants_);
    if (!kSpan) return std::nullopt;
    return (kSpan->high - kSpan->low + 1) * kEach->bits;
  }

  std::optional<Measure> MeasureOfEach(const SpecifyTerminal& t) const {
    if (!t.interface_name.empty()) {
      if (t.range_kind == SpecifyRangeKind::kNone) return std::nullopt;
      return Measure{};
    }
    const std::optional<UnpackedArrayType> kWritten =
        ExprSelfArrayType(WholeOrElement(t), types_);
    if (!kWritten) return std::nullopt;
    const UnpackedArrayType kType = WithTypedefDims(
        kWritten->element, kWritten->dims, *types_.array_tables);
    int64_t bits =
        EvalTypeWidth(kType.element, types_.typedefs, types_.constants);
    for (const Expr* dim : kType.dims) {
      const std::optional<uint32_t> kElements =
          FixedDimElementCount(dim, types_.constants);
      if (!kElements) return std::nullopt;
      bits *= *kElements;
    }
    return Measure{.bits = bits, .is_array = !kType.dims.empty()};
  }

  const Expr* WholeOrElement(const SpecifyTerminal& t) const {
    auto* name = types_.arena.Create<Expr>();
    name->kind = ExprKind::kIdentifier;
    name->text = t.name;
    if (t.range_kind == SpecifyRangeKind::kNone) return name;
    auto* element = types_.arena.Create<Expr>();
    element->kind = ExprKind::kSelect;
    element->base = name;
    element->index = t.range_left;
    return element;
  }

  void ReportOnce(SourceLoc loc, std::string message, Subclause subclause) {
    const bool kReported =
        std::ranges::any_of(diag_.Diagnostics(), [&](const Diagnostic& d) {
          return std::tie(d.loc.file_id, d.loc.line, d.loc.column, d.message) ==
                 std::tie(loc.file_id, loc.line, loc.column, message);
        });
    if (!kReported) diag_.Error(loc, std::move(message), subclause);
  }

  SpecifyConstants constants_;
  const ExprTypeScope& types_;
  DiagEngine& diag_;
};

}  // namespace

void ReportParallelPathWidths(const RtlirModule& instance,
                              const ScopeMap& constants,
                              const ExprTypeScope& types, DiagEngine& diag) {
  PathWidthCheck check(instance, constants, types, diag);
  for (const ModuleItem* block : instance.specify_blocks) {
    for (const SpecifyItem* item : block->specify_items) check.Judge(*item);
  }
}

}  // namespace delta
