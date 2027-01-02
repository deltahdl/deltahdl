#include "elaborator/storage_shape.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>

#include "common/packed_range.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_process_validate.h"
#include "elaborator/expression_self_type.h"
#include "elaborator/rtlir.h"
#include "elaborator/type_eval.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_expr.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

uint64_t CountOf(const PackedRange& range) {
  return static_cast<uint64_t>(range.HighIndex() - range.LowIndex() + 1);
}

uint64_t WidthBehind(const StorageShape& shape, std::size_t dims) {
  uint64_t width = shape.element_width;
  for (const std::optional<PackedRange>& range :
       shape.dims | std::views::drop(dims))
    width *= CountOf(range.value_or(PackedRange{}));
  return width;
}

std::optional<PackedRange> AscendingRangeOf(const Expr* dim,
                                            const ScopeMap& constants) {
  if (dim == nullptr) return std::nullopt;
  const std::optional<FixedRange> kBounds = FixedBounds(dim, constants);
  if (!kBounds) return std::nullopt;
  return PackedRange{.left = kBounds->second, .right = kBounds->first};
}

DataType ElementBehindPackedDims(DataType held, const StorageMeasures& in,
                                 StorageShape& shape) {
  while (const DataType* array = PackedArrayType(held, in.tables.typedefs)) {
    const auto [kLeft, kRight] = PackedRangesOf(*array, in.constants).front();
    shape.dims.emplace_back(
        PackedRange{.left = kLeft.value_or(0), .right = kRight.value_or(0)});
    held = PackedElement(*array);
  }
  return held;
}

void AddMembers(const DataType& aggregate, const StorageMeasures& in,
                StorageShape& shape) {
  uint64_t low = 0;
  const auto kAdd = [&](const StructMember& member) {
    StorageShape held =
        StorageOf({MemberWrittenType(member), member.unpacked_dims}, in);
    const uint64_t kWidth = WidthBehind(held, 0);
    shape.members.push_back(
        {.name = member.name, .low = low, .shape = std::move(held)});
    if (aggregate.kind == DataTypeKind::kStruct) low += kWidth;
  };
  if (aggregate.is_packed) {
    std::ranges::for_each(aggregate.struct_members | std::views::reverse, kAdd);
  } else {
    std::ranges::for_each(aggregate.struct_members, kAdd);
  }
}

class StorageWalk {
 public:
  StorageWalk(const StorageShape& whole, bool by_bits) : shape_(&whole) {
    if (by_bits) {
      bits_ = OperandBits{.low = 0, .width = WidthBehind(whole, 0)};
    } else {
      Enter();
    }
  }

  bool Take(const StorageStep& step) {
    return step.member.empty() ? TakeSelect(step) : TakeMember(step.member);
  }

  [[nodiscard]] const std::optional<OperandBits>& Bits() const { return bits_; }

 private:
  void Enter() {
    if (!bits_ && shape_->shares_bits && dims_ == shape_->unpacked_dims)
      bits_ = OperandBits{.low = 0, .width = WidthBehind(*shape_, dims_)};
  }

  bool TakeSelect(const StorageStep& step) {
    const std::optional<PackedRange> kRange =
        dims_ < shape_->dims.size()
            ? shape_->dims[dims_]
            : PackedRange::Implicit(
                  static_cast<uint32_t>(shape_->element_width));
    ++dims_;
    if (!bits_) {
      Enter();
      return true;
    }
    if (!kRange) return false;
    const uint64_t kStride = bits_->width / CountOf(*kRange);
    const PartSelectBits kPart =
        PartSelectStorageBits(*kRange, step.lo, step.hi);
    bits_ = OperandBits{.low = bits_->low + kPart.lo * kStride,
                        .width = kPart.width * kStride};
    return true;
  }

  bool TakeMember(std::string_view name) {
    const auto kMember =
        std::ranges::find(shape_->members, name, &StorageMember::name);
    if (kMember == shape_->members.end()) return false;
    shape_ = &kMember->shape;
    dims_ = 0;
    if (bits_) {
      bits_ =
          OperandBits{.low = bits_->low + kMember->low,
                      .width = std::min(bits_->width, WidthBehind(*shape_, 0))};
    }
    Enter();
    return true;
  }

  const StorageShape* shape_;
  std::size_t dims_ = 0;
  std::optional<OperandBits> bits_;
};

std::size_t EndOfStep(std::string_view steps, std::size_t start) {
  return std::min(steps.find_first_of(".[", start + 1), steps.size());
}

StorageStep StepWritten(std::string_view steps, std::size_t start,
                        std::size_t end) {
  if (steps[start] == '.')
    return {.member = steps.substr(start + 1, end - start - 1)};
  const TrailingSelect kSelect = SelectEnding(steps.substr(0, end));
  return {.member = {}, .lo = kSelect.low, .hi = kSelect.high};
}

}  // namespace

StorageShape StorageOf(const UnpackedArrayType& value,
                       const StorageMeasures& in) {
  const UnpackedArrayType kWhole =
      WithTypedefDims(value.element, value.dims, in.tables);
  StorageShape shape;
  for (const Expr* dim : kWhole.dims)
    shape.dims.push_back(AscendingRangeOf(dim, in.constants));
  shape.unpacked_dims = shape.dims.size();
  const DataType kElement = ElementBehindPackedDims(kWhole.element, in, shape);
  shape.element_width =
      EvalTypeWidth(kElement, in.tables.typedefs, in.constants);
  const DataType* aggregate = ResolvedAggregateType(
      kElement, in.tables.typedefs, in.constants, in.arena);
  if (aggregate == nullptr) return shape;
  shape.shares_bits =
      aggregate->is_packed || aggregate->kind == DataTypeKind::kUnion;
  AddMembers(*aggregate, in, shape);
  return shape;
}

std::optional<OperandBits> BitsAt(const StoragePath& path,
                                  const StorageShape& whole) {
  StorageWalk walk(whole, true);
  for (const StorageStep& step : path) {
    if (!walk.Take(step)) return std::nullopt;
  }
  return walk.Bits().transform([](const OperandBits& bits) {
    return bits.width == 0 ? OperandBits{} : bits;
  });
}

StoragePath PathWritten(std::string_view steps) {
  StoragePath path;
  for (std::size_t start = 0; start < steps.size();) {
    const std::size_t kEnd = EndOfStep(steps, start);
    path.push_back(StepWritten(steps, start, kEnd));
    start = kEnd;
  }
  return path;
}

std::string PartByStorage(std::string_view steps, const StorageShape& whole) {
  StorageWalk walk(whole, false);
  std::size_t apart = 0;
  for (std::size_t start = 0; start < steps.size();) {
    const std::size_t kEnd = EndOfStep(steps, start);
    if (!walk.Bits()) apart = kEnd;
    if (!walk.Take(StepWritten(steps, start, kEnd))) return std::string(steps);
    start = kEnd;
  }
  const OperandBits kBits = walk.Bits().value_or(OperandBits{});
  if (apart == steps.size() || kBits.width == 0) return std::string(steps);
  return std::format("{}.#[{}:{}]", steps.substr(0, apart), kBits.low,
                     kBits.low + kBits.width - 1);
}

static const StorageShape* MeasuredStorageOf(const RtlirModule& mod,
                                             std::string_view name) {
  const auto kVariable =
      std::ranges::find(mod.variables, name, &RtlirVariable::name);
  if (kVariable != mod.variables.end()) return kVariable->storage;
  const auto kNet = std::ranges::find(mod.nets, name, &RtlirNet::name);
  if (kNet != mod.nets.end()) return kNet->storage;
  return std::ranges::find(mod.ports, name, &RtlirPort::name)->storage;
}

const StorageShape& StorageOfObject(const RtlirModule& mod,
                                    std::string_view name) {
  static const StorageShape kScalar;
  const StorageShape* measured = MeasuredStorageOf(mod, name);
  return measured == nullptr ? kScalar : *measured;
}

}  // namespace delta
