#include "simulator/part_read_watch.h"

#include <algorithm>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/types.h"
#include "elaborator/part_reads.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"
#include "simulator/awaiters_event_control.h"
#include "simulator/class_object.h"
#include "simulator/eval_array_class_assoc.h"
#include "simulator/eval_array_class_queue.h"
#include "simulator/eval_member_path.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_always_comb.h"
#include "simulator/process.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/static_property_state.h"
#include "simulator/variable.h"

namespace delta {

using Steps = std::span<const Expr* const>;

static std::vector<const Expr*> StepsFromTheName(const StaticReadPart& part) {
  std::vector<const Expr*> steps(part.steps);
  const Expr* at = part.expr;
  for (size_t i = steps.size(); i > 0; --i) {
    steps[i - 1] = at;
    at = at->kind == ExprKind::kSelect ? at->base : at->lhs;
  }
  return steps;
}

static bool ReadsComparableBits(Steps steps, SimContext& ctx) {
  return std::ranges::all_of(steps, [&ctx](const Expr* step) {
    if (step->kind == ExprKind::kSelect) return true;
    const StructFieldInfo* field = ResolveStructMember(step, ctx);
    return field != nullptr && !field->is_dynamic && !field->is_assoc &&
           field->type_kind != DataTypeKind::kEvent;
  });
}

static int64_t SelectBound(const Expr& literal) {
  return static_cast<int64_t>(literal.int_val);
}

static bool SelectsIndex(const Expr& select, int64_t index) {
  const int64_t kFirst = SelectBound(*select.index);
  if (select.index_end == nullptr) return index == kFirst;
  int64_t last = SelectBound(*select.index_end);
  if (select.is_part_select_plus) last = kFirst + last - 1;
  if (select.is_part_select_minus) last = kFirst - last + 1;
  return index >= std::min(kFirst, last) && index <= std::max(kFirst, last);
}

static std::vector<int64_t> ElementIndexes(std::string_view suffix) {
  std::vector<int64_t> indexes;
  for (size_t open = suffix.find('['); open != std::string_view::npos;
       open = suffix.find('[', open + 1)) {
    uint32_t index = 0;
    std::from_chars(suffix.data() + open + 1, suffix.data() + suffix.size(),
                    index);
    indexes.push_back(static_cast<int32_t>(index));
  }
  return indexes;
}

static bool PartNamesElement(Steps steps, const std::vector<int64_t>& indexes) {
  const size_t kShared = std::min(steps.size(), indexes.size());
  for (size_t d = 0; d < kShared; ++d) {
    if (!SelectsIndex(*steps[d], indexes[d])) return false;
  }
  return true;
}

namespace {

class ArrayElementGates {
 public:
  ArrayElementGates(const PartRead& read, std::string_view name,
                    SimContext& ctx)
      : read_(read),
        name_(name),
        ctx_(ctx),
        elements_(UnpackedElementNames(name, ctx)) {
    steps_.reserve(read.parts.size());
    for (const StaticReadPart& part : read.parts) {
      steps_.push_back(StepsFromTheName(part));
    }
  }

  bool Applies() const {
    return !elements_.empty() &&
           std::ranges::all_of(elements_,
                               [this](std::string_view element) {
                                 return ctx_.FindVariable(element) != nullptr;
                               }) &&
           std::ranges::all_of(steps_, [](const auto& steps) {
             return steps.front()->kind == ExprKind::kSelect;
           });
  }

  void Place(std::unordered_set<std::string_view>& unread, PartGates& gates) {
    unread.insert(name_);
    for (std::string_view element : elements_) {
      const std::vector<int64_t> kIndexes =
          ElementIndexes(element.substr(name_.size()));
      std::vector<const Expr*> parts;
      bool is_read = false;
      bool is_read_whole = KeepsElementsApart(element, ctx_);
      for (size_t i = 0; i < steps_.size(); ++i) {
        const Steps kSteps = steps_[i];
        if (!PartNamesElement(kSteps, kIndexes)) continue;
        is_read = true;
        const Steps kBelow =
            kSteps.subspan(std::min(kSteps.size(), kIndexes.size()));
        if (kBelow.empty() || !ReadsComparableBits(kBelow, ctx_)) {
          is_read_whole = true;
        }
        parts.push_back(read_.parts[i].expr);
      }
      if (!is_read) {
        unread.insert(element);
      } else if (!is_read_whole) {
        gates.emplace(element, std::move(parts));
      }
    }
  }

 private:
  const PartRead& read_;
  std::string_view name_;
  SimContext& ctx_;
  std::vector<std::string_view> elements_;
  std::vector<std::vector<const Expr*>> steps_;
};

}  // namespace

static bool HoldsPlainElements(const QueueObject& queue) {
  return !queue.elements_are_queues && !queue.holds_events &&
         queue.element_array_size == 0;
}

static bool HoldsPlainEntries(const AssocArrayObject& assoc) {
  return !assoc.elements_are_queues && !assoc.element_queue_handles &&
         assoc.element_array_size == 0 && assoc.element_assoc == nullptr;
}

static bool NamesEntryOf(const AssocArrayObject& assoc, const Expr& key) {
  if (assoc.is_string_key) return key.kind == ExprKind::kStringLiteral;
  return assoc.is_wildcard ? SelectBound(key) >= 0 : assoc.index_width <= 64;
}

static bool GateFields(const PartRead& read, SimContext& ctx,
                       std::vector<const Expr*>& gated) {
  for (const StaticReadPart& part : read.parts) {
    if (!ReadsComparableBits(StepsFromTheName(part), ctx)) return false;
    gated.push_back(part.expr);
  }
  return true;
}

static size_t LeadingElementSelects(const StaticReadPart& part) {
  const std::vector<const Expr*> kSteps = StepsFromTheName(part);
  const auto kEnd = std::ranges::find_if(kSteps, [](const Expr* step) {
    return step->kind != ExprKind::kSelect || step->index_end != nullptr;
  });
  return static_cast<size_t>(kEnd - kSteps.begin());
}

static bool SelectsOneElementEach(const PartRead& read, size_t dims = 1) {
  return std::ranges::all_of(read.parts, [dims](const StaticReadPart& part) {
    return LeadingElementSelects(part) >= dims;
  });
}

static bool GateEntries(const AssocArrayObject& assoc, const PartRead& read,
                        SimContext& ctx, std::vector<const Expr*>& gated) {
  return HoldsPlainEntries(assoc) && SelectsOneElementEach(read) &&
         std::ranges::all_of(read.parts,
                             [&assoc](const StaticReadPart& part) {
                               return NamesEntryOf(
                                   assoc,
                                   *StepsFromTheName(part).front()->index);
                             }) &&
         GateFields(read, ctx, gated);
}

static bool GateElements(const QueueObject& queue, const PartRead& read,
                         SimContext& ctx, std::vector<const Expr*>& gated) {
  return HoldsPlainElements(queue) && SelectsOneElementEach(read) &&
         GateFields(read, ctx, gated);
}

static size_t UnpackedDimsOf(const ClassTypeInfo::PropertyInfo* property) {
  if (property == nullptr) return 0;
  return std::max<size_t>(property->dim_sizes.size(),
                          property->IsArray() ? 1 : 0);
}

static bool GateStaticProperty(std::string_view name, const PartRead& read,
                               SimContext& ctx,
                               std::vector<const Expr*>& gated) {
  const size_t kScope = name.rfind("::");
  if (kScope == std::string_view::npos) return false;
  const ClassTypeInfo* cls = ctx.FindClassType(name.substr(0, kScope));
  if (cls == nullptr) return false;
  const std::string_view kMember = name.substr(kScope + 2);
  cls = cls->StaticPropertyDeclarer(kMember);
  if (cls == nullptr || StaticPropertySharesItsContents(*cls, kMember, ctx)) {
    return false;
  }
  if (const auto* assoc = ClassAssocProperty(nullptr, cls, kMember, ctx)) {
    return GateEntries(*assoc, read, ctx, gated);
  }
  if (const auto* queue = ClassQueueProperty(nullptr, cls, kMember, ctx)) {
    return GateElements(*queue, read, ctx, gated);
  }
  return SelectsOneElementEach(read,
                               UnpackedDimsOf(cls->FindProperty(kMember))) &&
         GateFields(read, ctx, gated);
}

static bool GateWholeName(std::string_view name, const PartRead& read,
                          SimContext& ctx, std::vector<const Expr*>& gated) {
  gated.reserve(read.parts.size());
  if (const AssocArrayObject* assoc = ctx.FindAssocArray(name)) {
    return GateEntries(*assoc, read, ctx, gated);
  }
  if (const QueueObject* queue = ctx.FindQueue(name)) {
    return GateElements(*queue, read, ctx, gated);
  }
  if (ctx.FindArrayInfo(name) != nullptr) return false;
  const Variable* var = ctx.FindVariable(name);
  if (var == nullptr) return GateStaticProperty(name, read, ctx, gated);
  return !var->is_event && GateFields(read, ctx, gated);
}

static std::string Dotted(std::string_view name) {
  std::string dotted(name);
  for (size_t at = dotted.find("::"); at != std::string::npos;
       at = dotted.find("::", at)) {
    dotted.replace(at, 2, ".");
  }
  return dotted;
}

void GatePartReads(const std::vector<PartRead>& reads, SimContext& ctx,
                   std::vector<std::string_view>& names, PartGates& gates) {
  if (reads.empty()) return;
  std::unordered_map<std::string, std::string_view> listed;
  listed.reserve(names.size());
  for (std::string_view name : names) listed.emplace(Dotted(name), name);
  std::unordered_set<std::string_view> unread;
  for (const PartRead& read : reads) {
    auto found = listed.find(std::string(read.name));
    if (found == listed.end() || gates.contains(found->second)) continue;
    const std::string_view kName = found->second;
    ArrayElementGates elements(read, kName, ctx);
    if (elements.Applies()) {
      elements.Place(unread, gates);
      continue;
    }
    std::vector<const Expr*> gated;
    if (GateWholeName(kName, read, ctx, gated)) {
      gates.emplace(kName, std::move(gated));
    }
  }
  std::erase_if(names, [&unread](std::string_view name) {
    return unread.contains(name);
  });
}

PartWatch::PartWatch(const std::vector<const Expr*>& parts, Process* proc,
                     SimContext& ctx)
    : parts_(&parts), proc_(proc), ctx_(&ctx), held_(Read()) {}

std::vector<Logic4Snapshot> PartWatch::Read() const {
  Process* running = ctx_->CurrentProcess();
  ctx_->SetCurrentProcess(proc_);
  ctx_->GetDiag().PushSuppress();
  std::vector<Logic4Snapshot> now(parts_->size());
  for (size_t i = 0; i < now.size(); ++i) {
    now[i].Capture(EvalExpr((*parts_)[i], *ctx_, ctx_->GetArena()));
  }
  ctx_->GetDiag().PopSuppress();
  ctx_->SetCurrentProcess(running);
  return now;
}

bool PartWatch::Moved() const {
  return !std::ranges::equal(
      Read(), held_, [](const Logic4Snapshot& a, const Logic4Snapshot& b) {
        return EventAwaiter::Logic4VecBitsEqual(a.Get(), b.Get());
      });
}

}  // namespace delta
