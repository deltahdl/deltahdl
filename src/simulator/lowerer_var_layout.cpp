#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/packed_range.h"
#include "common/types.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator_enum_constants.h"
#include "elaborator/queue_dim.h"
#include "elaborator/rtlir.h"
#include "elaborator/rtlir_enum_member.h"
#include "elaborator/type_eval.h"
#include "parser/ast_type.h"
#include "simulator/assoc_element.h"
#include "simulator/dyn_struct_member.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_register.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_types.h"
#include "simulator/staged_packed_dims.h"
#include "simulator/variable.h"

namespace delta {

static std::string_view NestedLayoutName(const StructMember& m, Arena& arena) {
  if (m.scope_name.empty()) return m.type_name;
  return *arena.Create<std::string>(std::string(m.scope_name) +
                                    "::" + std::string(m.type_name));
}

static std::string_view MemberTypeName(const StructMember& m, SimContext& ctx,
                                       Arena& arena) {
  const std::string_view kWritten = NestedLayoutName(m, arena);
  const std::string_view kObject = ObjectTypeNamed(kWritten, ctx);
  if (!kObject.empty()) return kObject;
  const bool kIsUnitClass = m.sized_as_handle && m.scope_name == "$unit";
  return kIsUnitClass ? m.type_name : kWritten;
}

static DataTypeKind FieldKind(const StructMember& m, std::string_view name,
                              const SimContext& ctx) {
  if (m.type_kind != DataTypeKind::kNamed || m.nested_type != nullptr)
    return m.type_kind;
  const DataTypeKind kNamedKind = ctx.FindTypeKind(name);
  const bool kKept = kNamedKind == DataTypeKind::kReal ||
                     kNamedKind == DataTypeKind::kShortreal ||
                     kNamedKind == DataTypeKind::kRealtime ||
                     HandleMemberWidth(kNamedKind) != 0;
  return kKept ? kNamedKind : m.type_kind;
}

static void RecordDeclRange(const StructMember& m, StructFieldInfo& fi) {
  if (!m.extra_packed_dims.empty() || m.packed_dim_left == nullptr) return;
  auto left = ConstEvalInt(m.packed_dim_left);
  auto right = ConstEvalInt(m.packed_dim_right);
  if (left && right) fi.decl_range = PackedRange{*left, *right};
}

static uint32_t ElementWidth(const StructMember& m, SimContext& ctx) {
  bool unresolved_name = m.nested_type == nullptr && m.resolved_width == 0 &&
                         m.type_kind == DataTypeKind::kNamed;
  return unresolved_name ? NamedMemberWidth(m, ctx) : EvalStructMemberWidth(m);
}

static uint32_t StorageWidth(const StructMember& m, SimContext& ctx) {
  if (HoldsAssocMember(m, ctx) || IsDynamicArrayMember(m))
    return kDynamicMemberHandleWidth;
  return ElementWidth(m, ctx) * UnpackedMemberCount(m);
}

static std::vector<std::pair<Expr*, Expr*>> WrittenPackedDims(
    const StructMember& m) {
  const DataType* nested = m.nested_type;
  const bool kOfItsType = nested != nullptr && WritesAStructure(*nested);
  Expr* left = kOfItsType ? nested->packed_dim_left : m.packed_dim_left;
  if (left == nullptr) return {};
  const auto& extra =
      kOfItsType ? nested->extra_packed_dims : m.extra_packed_dims;
  std::vector<std::pair<Expr*, Expr*>> written{
      {left, kOfItsType ? nested->packed_dim_right : m.packed_dim_right}};
  written.insert(written.end(), extra.begin(), extra.end());
  return written;
}

static void RecordOuterPackedDim(const StructMember& m, StructFieldInfo& fi,
                                 SimContext& ctx) {
  const std::vector<std::pair<Expr*, Expr*>> kWritten = WrittenPackedDims(m);
  const bool kHasElement = kWritten.size() > 1 ||
                           m.type_kind == DataTypeKind::kNamed ||
                           m.nested_type != nullptr;
  if (!kHasElement || kWritten.empty()) return;
  auto left = ConstEvalInt(kWritten.front().first);
  auto right = ConstEvalInt(kWritten.front().second);
  if (!left || !right) return;
  auto size = static_cast<uint32_t>(std::abs(*left - *right) + 1);
  uint32_t width = ElementWidth(m, ctx);
  if (size == 0 || width % size != 0) return;
  fi.packed_left = *left;
  fi.packed_right = *right;
  fi.packed_elem_width = width / size;
}

static bool OwnPackedDims(const StructMember& m,
                          std::vector<PackedRange>& dims) {
  for (const auto& [kLeft, kRight] : WrittenPackedDims(m)) {
    auto left = ConstEvalInt(kLeft);
    auto right = ConstEvalInt(kRight);
    if (!left || !right) return false;
    dims.push_back(PackedRange{.left = *left, .right = *right});
  }
  return true;
}

static std::optional<size_t> SignedPartOfMember(const StructMember& m,
                                                SimContext& ctx) {
  const auto& recorded = ctx.SignedMemberParts();
  if (auto it = recorded.find(&m); it != recorded.end()) return it->second;
  return SignedPartDepth(MemberWrittenType(m), {}, ctx);
}

static void RecordPackedDims(const StructMember& m, StructFieldInfo& fi,
                             SimContext& ctx, Arena& arena) {
  fi.signed_part = SignedPartOfMember(m, ctx);
  std::vector<PackedRange> dims;
  if (!OwnPackedDims(m, dims)) return;
  const uint64_t kWidth = ElementWidth(m, ctx);
  const uint64_t kElement = kWidth / PackedDimsSpan(dims);
  std::vector<PackedRange> element;
  if (m.type_kind == DataTypeKind::kNamed && m.nested_type == nullptr)
    element = NamedTypePackedDims(
        {.scope = m.scope_name, .name = m.type_name, .outer_scope = {}}, ctx,
        arena);
  if (kElement % PackedDimsSpan(element) != 0) element.clear();
  const uint64_t kPart = kElement / PackedDimsSpan(element);
  dims.insert(dims.end(), element.begin(), element.end());
  if (kPart != 1 && !dims.empty())
    dims.push_back(PackedRange::Implicit(static_cast<uint32_t>(kPart)));
  if (fi.packed_elem_width == 0 && dims.size() > 1) {
    fi.packed_left = dims.front().left;
    fi.packed_right = dims.front().right;
    fi.packed_elem_width =
        static_cast<uint32_t>(kWidth / PackedDimsSpan({dims.front()}));
  }
  fi.packed_dims = std::move(dims);
}

static void RecordElements(const StructMember& m, StructFieldInfo& fi) {
  if (!m.unpacked_dims.empty()) fi.unpacked_dims = &m.unpacked_dims;
  fi.elem_dims = UnpackedMemberDims(m);
  if (fi.elem_dims.empty()) return;
  const PackedRange& outer = fi.elem_dims.front();
  fi.elem_left = outer.left;
  fi.elem_right = outer.right;
  fi.elem_count =
      static_cast<uint32_t>(outer.HighIndex() - outer.LowIndex() + 1);
}

static void ShapeHeldElements(StructFieldInfo& fi, Arena& arena) {
  if (!fi.is_dynamic && !fi.is_assoc) return;
  auto* shape = arena.Create<Variable>();
  shape->value = MakeLogic4Vec(arena, fi.dyn_elem_width);
  shape->is_signed = fi.is_signed;
  if (fi.signed_part) shape->signed_elem_depth = *fi.signed_part - 1;
  if (!fi.packed_dims.empty()) {
    shape->packed_range = fi.packed_dims.front();
    shape->has_packed_range = true;
    shape->inner_packed_dims.assign(fi.packed_dims.begin() + 1,
                                    fi.packed_dims.end());
    const uint64_t kSpan = PackedDimsSpan(shape->inner_packed_dims);
    if (kSpan > 1) shape->packed_elem_width = static_cast<uint32_t>(kSpan);
  }
  fi.element_shape = shape;
}

static uint32_t MembersWidth(const DataType& dtype, SimContext& ctx) {
  return CombinedMemberWidth(
      dtype, [&ctx](const StructMember& m) { return StorageWidth(m, ctx); });
}

static uint32_t NestedElementWidth(const StructMember& m, SimContext& ctx) {
  return m.nested_type->packed_dim_left != nullptr
             ? MembersWidth(*m.nested_type, ctx)
             : EvalStructMemberWidth(m);
}

static void RecordHandleMember(const StructMember& m, StructFieldInfo& fi,
                               SimContext& ctx) {
  if (IsDynamicArrayMember(m)) {
    fi.is_dynamic = true;
    fi.dyn_elem_width = ElementWidth(m, ctx);
    fi.dyn_max_size = QueueDimMaxSize(m.unpacked_dims.front());
    fi.dynamic_levels = DynamicLevelsFrom(m.unpacked_dims, 0);
  } else if (HoldsAssocMember(m, ctx)) {
    fi.is_assoc = true;
    fi.dyn_elem_width = ElementWidth(m, ctx);
  }
  if (!m.scope_name.empty()) fi.class_member = &m;
  if (!m.type_params.empty() &&
      (m.specialized_scopes.empty() || m.param_assignment_written))
    fi.class_params = &m.type_params;
}

static TypeOrigin OriginSeenBy(const TypeOrigin& written,
                               std::string_view holder, Arena& arena) {
  const TypeOrigin kUnplaced = {
      .instance = {}, .block = {}, .specialization = written.specialization};
  if (written.instance.empty()) return kUnplaced;
  const std::string_view kTop =
      written.instance.substr(0, written.instance.find('.'));
  std::size_t end = 0;
  for (auto levels = std::ranges::count(written.instance, '.'); levels > 0;
       --levels) {
    end = holder.find('.', end);
    if (end == std::string_view::npos) return kUnplaced;
    ++end;
  }
  return {.instance = *arena.Create<std::string>(
              std::format("{}.{}", kTop, holder.substr(0, end))),
          .block = written.block,
          .specialization = written.specialization};
}

namespace {
struct LayoutNames {
  std::string_view type_name;
  std::string_view holder;
};
}  // namespace

static StructTypeInfo* BuildStructTypeInfo(const DataType* dtype,
                                           uint32_t total_width,
                                           const LayoutNames& names,
                                           SimContext& ctx, Arena& arena) {
  auto* info = arena.Create<StructTypeInfo>();
  info->type_name = names.type_name;
  if (!names.holder.empty())
    info->origin = OriginSeenBy(dtype->origin, names.holder, arena);
  info->is_packed = dtype->is_packed;
  info->is_union = (dtype->kind == DataTypeKind::kUnion);
  info->is_soft = dtype->is_soft;
  info->decl_loc = dtype->decl_loc;
  info->total_width = total_width;

  uint32_t offset = total_width;
  for (const auto& m : dtype->struct_members) {
    uint32_t fw = StorageWidth(m, ctx);
    uint32_t field_off = 0;
    if (!info->is_union) {
      offset -= fw;
      field_off = offset;
    }
    StructFieldInfo fi{m.name, field_off, fw, m.type_kind};
    fi.is_signed = m.is_signed;
    fi.is_rand = m.is_rand;
    fi.is_randc = m.is_randc;
    RecordHandleMember(m, fi, ctx);
    if (!m.type_name.empty()) fi.type_name = MemberTypeName(m, ctx, arena);
    fi.type_kind = FieldKind(m, fi.type_name, ctx);
    fi.is_4state_enum = m.nested_type != nullptr &&
                        m.nested_type->kind == DataTypeKind::kEnum &&
                        Is4stateType(*m.nested_type, TypedefMap{});
    RecordElements(m, fi);
    fi.default_expr = m.init_expr;
    RecordOuterPackedDim(m, fi, ctx);
    RecordPackedDims(m, fi, ctx, arena);
    ShapeHeldElements(fi, arena);
    RecordDeclRange(m, fi);
    if (m.nested_type && !m.nested_type->struct_members.empty()) {
      const StructTypeInfo*& held = m.nested_type->packed_dim_left != nullptr
                                        ? fi.packed_element
                                        : fi.nested;
      held = BuildStructTypeInfo(
          m.nested_type, NestedElementWidth(m, ctx),
          {.type_name = NestedLayoutName(m, arena), .holder = names.holder},
          ctx, arena);
    }
    info->fields.push_back(fi);
  }
  return info;
}

static uint32_t AggregateTypeWidth(const DataType* dtype, SimContext& ctx) {
  uint32_t total = 0;
  for (const auto& m : dtype->struct_members) {
    uint32_t w = StorageWidth(m, ctx);
    if (dtype->kind == DataTypeKind::kUnion) {
      total = std::max(total, w);
    } else {
      total += w;
    }
  }
  return total;
}

void RegisterTypeLayout(std::string_view name, const DataType* dtype,
                        SimContext& ctx, Arena& arena) {
  if (dtype == nullptr || dtype->struct_members.empty()) return;
  auto* info =
      BuildStructTypeInfo(dtype, AggregateTypeWidth(dtype, ctx),
                          {.type_name = name, .holder = {}}, ctx, arena);
  ctx.RegisterStructType(name, *info);
}

void RegisterDesignTypeLayouts(const RtlirDesign* design, SimContext& ctx,
                               Arena& arena) {
  for (const auto& [kName, kDtype] : design->type_layouts)
    RegisterTypeLayout(kName, kDtype, ctx, arena);
  RegisterPackageClassVariables(design, ctx, arena);
}

EnumMemberInfo EnumMemberInfoOf(const RtlirEnumMember& m, uint32_t width,
                                SimContext& ctx, Arena& arena) {
  EnumMemberInfo info{m.name, static_cast<uint64_t>(m.value)};
  if (m.xz_value == nullptr || width == 0) return info;
  Logic4Vec v = EvalExpr(m.xz_value, ctx, arena, width);
  if (v.fills_width) v = FillUnbasedUnsized(v, width, arena);
  if (v.nwords == 0) return info;
  uint64_t mask = width >= 64 ? ~uint64_t{0} : (uint64_t{1} << width) - 1;
  info.value = v.words[0].aval & mask;
  info.xz = v.words[0].bval & mask;
  return info;
}

void RegisterDesignEnumTypes(const RtlirDesign* design, SimContext& ctx,
                             Arena& arena) {
  for (const auto& [kName, kDtype] : design->type_enums) {
    if (kDtype == nullptr || kName.find("::") == std::string_view::npos ||
        ctx.FindEnumType(kName) != nullptr) {
      continue;
    }
    EnumTypeInfo info;
    info.type_name = kName;
    info.width = EvalTypeWidth(EnumArrayElement(*kDtype));
    info.is_4state = Is4stateType(*kDtype, TypedefMap{});
    info.is_signed = IsSignedType(*kDtype, TypedefMap{});
    info.is_reference = TakesATypeDeclaredElsewhere(*kDtype);
    for (const RtlirEnumMember& m :
         FoldEnumMembers(kDtype->enum_members, design->unit_constants, arena)) {
      info.members.push_back(EnumMemberInfoOf(m, info.width, ctx, arena));
    }
    ctx.RegisterEnumType(kName, info);
  }
}

static bool HoldsFourState(const StructFieldInfo& field) {
  const StructTypeInfo* held = HeldLayout(field);
  return held != nullptr
             ? HasFourStateMember(*held)
             : Is4stateType(field.type_kind) || field.is_4state_enum;
}

bool HasFourStateMember(const StructTypeInfo& info) {
  return std::ranges::any_of(info.fields, HoldsFourState);
}

static void SetFourStateMembersToX(Logic4Vec& value, const StructTypeInfo& info,
                                   uint32_t base, Arena& arena) {
  for (const auto& f : info.fields) {
    if (f.nested != nullptr && !IsPackedLayout(*f.nested)) {
      SetFourStateMembersToX(value, *f.nested, base + f.bit_offset, arena);
    } else if (HoldsFourState(f)) {
      DepositBitField(value, base + f.bit_offset, MakeAllX(arena, f.width),
                      f.width);
    }
  }
}

void MarkUnpackedStructStorage(std::string_view name, Variable* v,
                               bool fill_defaults, SimContext& ctx) {
  const StructTypeInfo* info = ctx.GetVariableStructType(name);
  if (info == nullptr || info->is_packed || !HasFourStateMember(*info)) return;
  v->is_4state = true;
  if (info->is_union) return;
  if (fill_defaults) SetFourStateMembersToX(v->value, *info, 0, ctx.GetArena());
}

void RegisterAggregateLayout(std::string_view name, const DataType* dtype,
                             uint32_t width, SimContext& ctx, Arena& arena) {
  if (!dtype || dtype->struct_members.empty()) return;
  if (dtype->packed_dim_left != nullptr) width = MembersWidth(*dtype, ctx);
  const std::string_view kHolder =
      name.starts_with('@') ? std::string_view{} : name;
  auto* info = BuildStructTypeInfo(
      dtype, width, {.type_name = name, .holder = kHolder}, ctx, arena);
  ctx.RegisterStructType(name, *info);
  ctx.SetVariableStructType(name, name);
}

const StructTypeInfo* InlineAggregateLayout(const DataType& written,
                                            uint32_t width, SimContext& ctx) {
  Arena& arena = ctx.GetArena();
  auto* key = arena.Create<std::string>(
      std::format("@{:x}", reinterpret_cast<uintptr_t>(&written)));
  RegisterAggregateLayout(*key, &written, width, ctx, arena);
  return ctx.FindStructType(*key);
}

const StructTypeInfo* InlineAggregateLayout(const DataType& written,
                                            SimContext& ctx) {
  return InlineAggregateLayout(written, MembersWidth(written, ctx), ctx);
}

}  // namespace delta
