#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <format>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_covergroup.h"
#include "parser/ast_expr.h"
#include "parser/ast_stmt.h"
#include "simulator/coverage.h"
#include "simulator/coverage_types.h"
#include "simulator/covergroup_instance.h"
#include "simulator/covergroup_instance_internal.h"
#include "simulator/evaluation.h"
#include "simulator/sim_context.h"

namespace delta {

namespace {

template <typename Options>
struct OptionFields {
  std::span<const std::pair<std::string_view, int32_t Options::*>> ints;
  std::span<const std::pair<std::string_view, bool Options::*>> bits;
  std::span<const std::pair<std::string_view, std::string Options::*>> strings;
  std::span<const std::pair<std::string_view, double Options::*>> reals;
};

template <typename Options, size_t N>
using IntFields =
    std::array<std::pair<std::string_view, int32_t Options::*>, N>;
template <typename Options, size_t N>
using BitFields = std::array<std::pair<std::string_view, bool Options::*>, N>;
template <typename Options, size_t N>
using StringFields =
    std::array<std::pair<std::string_view, std::string Options::*>, N>;
template <typename Options, size_t N>
using RealFields =
    std::array<std::pair<std::string_view, double Options::*>, N>;

constexpr IntFields<CoverOptions, 5> kGroupInts = {{
    {"weight", &CoverOptions::weight},
    {"goal", &CoverOptions::goal},
    {"at_least", &CoverOptions::at_least},
    {"auto_bin_max", &CoverOptions::auto_bin_max},
    {"cross_num_print_missing", &CoverOptions::cross_num_print_missing},
}};
constexpr BitFields<CoverOptions, 4> kGroupBits = {{
    {"cross_retain_auto_bins", &CoverOptions::cross_retain_auto_bins},
    {"detect_overlap", &CoverOptions::detect_overlap},
    {"per_instance", &CoverOptions::per_instance},
    {"get_inst_coverage", &CoverOptions::get_inst_coverage},
}};
constexpr StringFields<CoverOptions, 2> kGroupStrings = {{
    {"name", &CoverOptions::name},
    {"comment", &CoverOptions::comment},
}};

constexpr IntFields<CoverGroupTypeOption, 2> kGroupTypeInts = {{
    {"weight", &CoverGroupTypeOption::weight},
    {"goal", &CoverGroupTypeOption::goal},
}};
constexpr BitFields<CoverGroupTypeOption, 3> kGroupTypeBits = {{
    {"strobe", &CoverGroupTypeOption::strobe},
    {"merge_instances", &CoverGroupTypeOption::merge_instances},
    {"distribute_first", &CoverGroupTypeOption::distribute_first},
}};
constexpr StringFields<CoverGroupTypeOption, 1> kGroupTypeStrings = {{
    {"comment", &CoverGroupTypeOption::comment},
}};
constexpr RealFields<CoverGroupTypeOption, 1> kGroupTypeReals = {{
    {"real_interval", &CoverGroupTypeOption::real_interval},
}};

constexpr IntFields<CoverPointOption, 4> kPointInts = {{
    {"weight", &CoverPointOption::weight},
    {"goal", &CoverPointOption::goal},
    {"at_least", &CoverPointOption::at_least},
    {"auto_bin_max", &CoverPointOption::auto_bin_max},
}};
constexpr BitFields<CoverPointOption, 1> kPointBits = {{
    {"detect_overlap", &CoverPointOption::detect_overlap},
}};
constexpr StringFields<CoverPointOption, 1> kPointStrings = {{
    {"comment", &CoverPointOption::comment},
}};

constexpr IntFields<CoverPointTypeOption, 2> kPointTypeInts = {{
    {"weight", &CoverPointTypeOption::weight},
    {"goal", &CoverPointTypeOption::goal},
}};
constexpr StringFields<CoverPointTypeOption, 1> kPointTypeStrings = {{
    {"comment", &CoverPointTypeOption::comment},
}};
constexpr RealFields<CoverPointTypeOption, 1> kPointTypeReals = {{
    {"real_interval", &CoverPointTypeOption::real_interval},
}};

constexpr IntFields<CrossOption, 4> kCrossInts = {{
    {"weight", &CrossOption::weight},
    {"goal", &CrossOption::goal},
    {"at_least", &CrossOption::at_least},
    {"cross_num_print_missing", &CrossOption::cross_num_print_missing},
}};
constexpr BitFields<CrossOption, 1> kCrossBits = {{
    {"cross_retain_auto_bins", &CrossOption::cross_retain_auto_bins},
}};
constexpr StringFields<CrossOption, 1> kCrossStrings = {{
    {"comment", &CrossOption::comment},
}};

constexpr IntFields<CrossTypeOption, 2> kCrossTypeInts = {{
    {"weight", &CrossTypeOption::weight},
    {"goal", &CrossTypeOption::goal},
}};
constexpr StringFields<CrossTypeOption, 1> kCrossTypeStrings = {{
    {"comment", &CrossTypeOption::comment},
}};

constexpr OptionFields<CoverOptions> kGroupFields = {
    kGroupInts, kGroupBits, kGroupStrings, {}};
constexpr OptionFields<CoverGroupTypeOption> kGroupTypeFields = {
    kGroupTypeInts, kGroupTypeBits, kGroupTypeStrings, kGroupTypeReals};
constexpr OptionFields<CoverPointOption> kPointFields = {
    kPointInts, kPointBits, kPointStrings, {}};
constexpr OptionFields<CoverPointTypeOption> kPointTypeFields = {
    kPointTypeInts, {}, kPointTypeStrings, kPointTypeReals};
constexpr OptionFields<CrossOption> kCrossFields = {
    kCrossInts, kCrossBits, kCrossStrings, {}};
constexpr OptionFields<CrossTypeOption> kCrossTypeFields = {
    kCrossTypeInts, {}, kCrossTypeStrings, {}};

template <typename Options>
void SetOptionValue(Options& options, const OptionFields<Options>& fields,
                    std::string_view member, const Logic4Vec& value) {
  for (const auto& entry : fields.ints) {
    if (entry.first == member) {
      options.*entry.second = static_cast<int32_t>(CovergroupIntOf(value));
    }
  }
  for (const auto& entry : fields.bits) {
    if (entry.first == member)
      options.*entry.second = CovergroupIntOf(value) != 0;
  }
  for (const auto& entry : fields.strings) {
    if (entry.first == member) options.*entry.second = Logic4VecToString(value);
  }
  for (const auto& entry : fields.reals) {
    if (entry.first == member) options.*entry.second = CovergroupRealOf(value);
  }
}

template <typename Options>
void SetOption(Options& options, const OptionFields<Options>& fields,
               const CoverageOption& option, SimContext& ctx, Arena& arena) {
  Logic4Vec value = EvalExpr(option.value, ctx, arena);
  if (!OptionValueAccepted(option.member, value, option.value->range.start,
                           ctx)) {
    return;
  }
  SetOptionValue(options, fields, option.member, value);
}

constexpr std::array<std::string_view, 6> kProcedurallyAssignable = {
    "name", "weight", "goal", "comment", "at_least", "cross_num_print_missing"};

bool ProcedurallyAssignable(std::string_view member) {
  return std::ranges::find(kProcedurallyAssignable, member) !=
         kProcedurallyAssignable.end();
}

template <typename Options>
bool ReadOption(const Options& options, const OptionFields<Options>& fields,
                std::string_view member, Arena& arena, Logic4Vec& out) {
  for (const auto& entry : fields.ints) {
    if (entry.first == member) {
      out = MakeLogic4VecVal(arena, 32,
                             static_cast<uint32_t>(options.*entry.second));
      out.is_signed = true;
      return true;
    }
  }
  for (const auto& entry : fields.bits) {
    if (entry.first == member) {
      out = MakeLogic4VecVal(arena, 1, options.*entry.second ? 1 : 0);
      return true;
    }
  }
  for (const auto& entry : fields.strings) {
    if (entry.first == member) {
      out = StringToLogic4Vec(arena, options.*entry.second);
      return true;
    }
  }
  for (const auto& entry : fields.reals) {
    if (entry.first == member) {
      out = MakeRealVec(arena, options.*entry.second, 64);
      return true;
    }
  }
  return false;
}

void SetPointOptionValue(SampledCoverpoint& point, std::string_view member,
                         const Logic4Vec& value) {
  SetOptionValue(point.option, kPointFields, member, value);
  point.point->weight = point.option.weight;
  for (CoverBin& bin : point.point->bins) {
    bin.at_least = static_cast<uint32_t>(std::max(0, point.option.at_least));
  }
}

void SetCrossOptionValue(CrossCover& cross, std::string_view member,
                         const Logic4Vec& value) {
  SetOptionValue(cross.option, kCrossFields, member, value);
  for (CrossBin& bin : cross.bins) {
    bin.at_least = static_cast<uint32_t>(std::max(0, cross.option.at_least));
  }
}

bool SetsOwnOption(const std::vector<std::string_view>& own,
                   std::string_view member) {
  return std::ranges::find(own, member) != own.end();
}

bool ItemTypeOptions(const CoverageSpecOrOption& spec, size_t index,
                     std::string_view item,
                     std::vector<const CoverageOption*>& found) {
  if (spec.kind == CoverageSpecKind::kCoverPoint &&
      CoverpointName(*spec.cover_point, index) == item) {
    for (const BinsOrOptions& bins : spec.cover_point->bins) {
      if (bins.kind == BinsOrOptionsKind::kOption)
        found.push_back(&bins.option);
    }
    return true;
  }
  if (spec.kind == CoverageSpecKind::kCoverCross &&
      spec.cover_cross->label == item) {
    for (const CrossBodyItem& body : spec.cover_cross->body) {
      if (body.kind == CrossBodyItemKind::kOption)
        found.push_back(&body.option);
    }
    return true;
  }
  return false;
}

struct TypeOptionName {
  const CovergroupDecl* decl = nullptr;
  std::string_view item;
  std::string_view member;
};

struct DefinedTypeOptions {
  std::vector<const CoverageOption*> defined;
  std::vector<const TypeOptionWrite*> writes;
};

template <typename Options>
Options DefinedOptions(Options options, const OptionFields<Options>& fields,
                       const DefinedTypeOptions& set, SimContext& ctx,
                       Arena& arena) {
  for (const CoverageOption* option : set.defined) {
    if (option->is_type_option) SetOption(options, fields, *option, ctx, arena);
  }
  for (const TypeOptionWrite* write : set.writes) {
    SetOptionValue(options, fields, write->member, write->value);
  }
  return options;
}

bool ReadDefinedTypeOption(const TypeOptionName& name, SimContext& ctx,
                           Arena& arena, Logic4Vec& out) {
  DefinedTypeOptions set;
  for (const TypeOptionWrite& write : ctx.Covergroups().TypeOptionWrites()) {
    if (write.decl == name.decl && write.item == name.item) {
      set.writes.push_back(&write);
    }
  }
  const CovergroupDecl& decl = *name.decl;
  for (size_t i = 0; i < decl.items.size(); ++i) {
    const CoverageSpecOrOption& spec = decl.items[i];
    if (name.item.empty()) {
      if (spec.kind == CoverageSpecKind::kOption)
        set.defined.push_back(&spec.option);
      continue;
    }
    if (!ItemTypeOptions(spec, i, name.item, set.defined)) continue;
    if (spec.kind == CoverageSpecKind::kCoverCross) {
      return ReadOption(
          DefinedOptions(CrossTypeOption{}, kCrossTypeFields, set, ctx, arena),
          kCrossTypeFields, name.member, arena, out);
    }
    return ReadOption(DefinedOptions(CoverPointTypeOption{}, kPointTypeFields,
                                     set, ctx, arena),
                      kPointTypeFields, name.member, arena, out);
  }
  return name.item.empty() &&
         ReadOption(DefinedOptions(CoverGroupTypeOption{}, kGroupTypeFields,
                                   set, ctx, arena),
                    kGroupTypeFields, name.member, arena, out);
}

}  // namespace

bool OptionValueAccepted(std::string_view member, const Logic4Vec& value,
                         SourceLoc at, SimContext& ctx) {
  auto weight = static_cast<int32_t>(CovergroupIntOf(value));
  if (member != "weight" || CoverageDB::OptionWeightValid(weight)) return true;
  ctx.GetDiag().Error(at,
                      std::format("the weight {} is negative; a weight is a "
                                  "non-negative integral value",
                                  weight),
                      Subclause("19.7"));
  return false;
}

void ApplyGroupOption(CovergroupInstance& inst, const CoverageOption& option,
                      SimContext& ctx, Arena& arena) {
  if (option.is_type_option) {
    SetOption(inst.group->type_option, kGroupTypeFields, option, ctx, arena);
  } else {
    SetOption(inst.group->options, kGroupFields, option, ctx, arena);
  }
}

void ApplyPointOption(SampledCoverpoint& point, const CoverageOption& option,
                      SimContext& ctx, Arena& arena) {
  if (option.is_type_option) {
    SetOption(point.type_option, kPointTypeFields, option, ctx, arena);
    point.point->type_weight = point.type_option.weight;
  } else {
    SetOption(point.option, kPointFields, option, ctx, arena);
    point.own_options.push_back(option.member);
  }
}

void ApplyCrossOption(CrossCover& cross, const CoverageOption& option,
                      SimContext& ctx, Arena& arena) {
  if (option.is_type_option) {
    SetOption(cross.type_option, kCrossTypeFields, option, ctx, arena);
  } else {
    SetOption(cross.option, kCrossFields, option, ctx, arena);
  }
}

void WriteGroupOption(CovergroupInstance& inst, std::string_view member,
                      const Logic4Vec& value) {
  if (!ProcedurallyAssignable(member)) return;
  SetOptionValue(inst.group->options, kGroupFields, member, value);
  if (member != "at_least" && member != "cross_num_print_missing") return;
  for (SampledCoverpoint& point : inst.points) {
    if (!SetsOwnOption(point.own_options, member)) {
      SetPointOptionValue(point, member, value);
    }
  }
  for (SampledCross& cross : inst.crosses) {
    if (!SetsOwnOption(cross.own_options, member)) {
      SetCrossOptionValue(inst.group->crosses[cross.index], member, value);
    }
  }
}

void WritePointOption(SampledCoverpoint& point, std::string_view member,
                      const Logic4Vec& value) {
  if (!ProcedurallyAssignable(member)) return;
  point.own_options.push_back(member);
  SetPointOptionValue(point, member, value);
}

void WriteCrossOption(CovergroupInstance& inst, SampledCross& cross,
                      std::string_view member, const Logic4Vec& value) {
  if (!ProcedurallyAssignable(member)) return;
  cross.own_options.push_back(member);
  SetCrossOptionValue(inst.group->crosses[cross.index], member, value);
}

bool ReadGroupOption(const CoverGroup& group, bool type_option,
                     std::string_view member, Arena& arena, Logic4Vec& out) {
  return type_option
             ? ReadOption(group.type_option, kGroupTypeFields, member, arena,
                          out)
             : ReadOption(group.options, kGroupFields, member, arena, out);
}

bool ReadPointOption(const SampledCoverpoint& point, bool type_option,
                     std::string_view member, Arena& arena, Logic4Vec& out) {
  return type_option
             ? ReadOption(point.type_option, kPointTypeFields, member, arena,
                          out)
             : ReadOption(point.option, kPointFields, member, arena, out);
}

bool ReadCrossOption(const CrossCover& cross, bool type_option,
                     std::string_view member, Arena& arena, Logic4Vec& out) {
  return type_option
             ? ReadOption(cross.type_option, kCrossTypeFields, member, arena,
                          out)
             : ReadOption(cross.option, kCrossFields, member, arena, out);
}

void SetTypeOption(CovergroupInstance& inst, const TypeOptionWrite& write) {
  if (write.item.empty()) {
    SetOptionValue(inst.group->type_option, kGroupTypeFields, write.member,
                   write.value);
    return;
  }
  for (SampledCoverpoint& point : inst.points) {
    if (point.point->name != write.item) continue;
    SetOptionValue(point.type_option, kPointTypeFields, write.member,
                   write.value);
    point.point->type_weight = point.type_option.weight;
  }
  for (CrossCover& cross : inst.group->crosses) {
    if (cross.name != write.item) continue;
    SetOptionValue(cross.type_option, kCrossTypeFields, write.member,
                   write.value);
  }
}

bool ReadTypeOption(const CovergroupInstance& inst, std::string_view item,
                    std::string_view member, Arena& arena, Logic4Vec& out) {
  if (item.empty()) {
    return ReadGroupOption(*inst.group, true, member, arena, out);
  }
  for (const SampledCoverpoint& point : inst.points) {
    if (point.point->name == item) {
      return ReadPointOption(point, true, member, arena, out);
    }
  }
  for (const CrossCover& cross : inst.group->crosses) {
    if (cross.name == item) {
      return ReadCrossOption(cross, true, member, arena, out);
    }
  }
  return false;
}

void CovergroupTable::WriteTypeOption(TypeOptionWrite write) {
  for (auto& [kKey, inst] : instances_) {
    (void)kKey;
    if (inst.decl == write.decl) SetTypeOption(inst, write);
  }
  type_option_writes_.push_back(std::move(write));
}

void CovergroupTable::TakeTypeOptionWrites(CovergroupInstance& inst) const {
  for (const TypeOptionWrite& write : type_option_writes_) {
    if (write.decl == inst.decl) SetTypeOption(inst, write);
  }
}

const CovergroupInstance* CovergroupTable::AnyOf(
    const CovergroupDecl* decl) const {
  for (const auto& [kKey, kInst] : instances_) {
    (void)kKey;
    if (kInst.decl == decl) return &kInst;
  }
  return nullptr;
}

bool TryCovergroupTypeOptionAssign(const Stmt* stmt, SimContext& ctx,
                                   Arena& arena) {
  const Expr* lhs = stmt->lhs;
  if (lhs == nullptr || stmt->rhs == nullptr ||
      lhs->kind != ExprKind::kMemberAccess || lhs->rhs == nullptr ||
      lhs->lhs == nullptr || lhs->lhs->kind != ExprKind::kMemberAccess) {
    return false;
  }
  TypeOptionWrite write;
  write.decl = TypeOptionOwner(lhs->lhs, ctx, write.item);
  if (write.decl == nullptr) return false;
  write.member = std::string(lhs->rhs->text);
  if (write.member == "strobe" || write.member == "real_interval") return true;
  write.value = EvalExpr(stmt->rhs, ctx, arena);
  if (!OptionValueAccepted(write.member, write.value, stmt->rhs->range.start,
                           ctx)) {
    return true;
  }
  ctx.Covergroups().WriteTypeOption(std::move(write));
  return true;
}

bool TryEvalCovergroupTypeOptionRead(const Expr* expr, SimContext& ctx,
                                     Arena& arena, Logic4Vec& out) {
  std::string item;
  const CovergroupDecl* decl = TypeOptionOwner(expr->lhs, ctx, item);
  if (decl == nullptr) return false;
  const CovergroupInstance* inst = ctx.Covergroups().AnyOf(decl);
  if (inst == nullptr) {
    return ReadDefinedTypeOption({decl, item, expr->rhs->text}, ctx, arena,
                                 out);
  }
  return ReadTypeOption(*inst, item, expr->rhs->text, arena, out);
}

}  // namespace delta
