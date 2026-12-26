#include "elaborator/specify_path_widths.h"

#include <algorithm>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>

#include "common/diagnostic.h"
#include "common/packed_range.h"
#include "common/source_loc.h"
#include "elaborator/const_eval.h"
#include "elaborator/rtlir.h"
#include "elaborator/specify_constants.h"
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
                 DiagEngine& diag)
      : instance_(instance), constants_(instance, constants), diag_(diag) {}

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
  void JudgeEdgePathDestination(const SpecifyTerminal& t, SourceLoc loc) {
    std::string_view form;
    if (t.range_kind == SpecifyRangeKind::kNone) {
      if (WidthOf(t).value_or(1) > 1) form = "a vector";
    } else if (t.range_kind != SpecifyRangeKind::kBitSelect) {
      form = "a part-select";
    }
    if (form.empty()) return;
    ReportOnce(loc,
               std::format("destination '{}' of an edge-sensitive parallel "
                           "path is {}, where a scalar port or a bit-select "
                           "is required",
                           t.name, form),
               Subclause("30.4.3"));
  }

  std::optional<int64_t> WidthOf(const SpecifyTerminal& t) const {
    if (t.range_kind == SpecifyRangeKind::kBitSelect) return 1;
    if (t.range_kind == SpecifyRangeKind::kNone) return WidthOfWhole(t);
    const std::optional<BitSpan> kSpan = SelectedSpan(t, constants_);
    if (!kSpan) return std::nullopt;
    return kSpan->high - kSpan->low + 1;
  }

  std::optional<int64_t> WidthOfWhole(const SpecifyTerminal& t) const {
    if (!t.interface_name.empty()) return std::nullopt;
    for (const RtlirPort& port : instance_.ports) {
      if (port.name == t.name && port.port_expr == nullptr) return port.width;
    }
    for (const RtlirNet& net : instance_.nets) {
      if (net.name == t.name) return net.width;
    }
    for (const RtlirVariable& variable : instance_.variables) {
      if (variable.name == t.name) return variable.width;
    }
    return std::nullopt;
  }

  void ReportOnce(SourceLoc loc, std::string message, Subclause subclause) {
    const bool kReported =
        std::ranges::any_of(diag_.Diagnostics(), [&](const Diagnostic& d) {
          return std::tie(d.loc.file_id, d.loc.line, d.loc.column, d.message) ==
                 std::tie(loc.file_id, loc.line, loc.column, message);
        });
    if (!kReported) diag_.Error(loc, std::move(message), subclause);
  }

  const RtlirModule& instance_;
  SpecifyConstants constants_;
  DiagEngine& diag_;
};

}  // namespace

void ReportParallelPathWidths(const RtlirModule& instance,
                              const ScopeMap& constants, DiagEngine& diag) {
  PathWidthCheck check(instance, constants, diag);
  for (const ModuleItem* block : instance.specify_blocks) {
    for (const SpecifyItem* item : block->specify_items) check.Judge(*item);
  }
}

}  // namespace delta
