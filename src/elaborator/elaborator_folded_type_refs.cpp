#include <algorithm>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_type_facts.h"
#include "elaborator/rtlir.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

static bool IsFoldedVector(const DataType& type) {
  return (type.kind == DataTypeKind::kLogic ||
          type.kind == DataTypeKind::kBit) &&
         type.struct_members.empty() && type.enum_members.empty();
}

bool Elaborator::FoldMayDifferByPlace() const {
  return !active_loop_genvars_.empty() ||
         std::ranges::any_of(module_path_, [](const RtlirModule* outer) {
           return !outer->params.empty();
         });
}

const void* Elaborator::FoldedTypeRefOwner() const {
  if (!gen_body_owners_.empty()) return gen_body_owners_.back();
  return module_decl_path_.back();
}

void Elaborator::RecordFoldedTypeRef(std::string_view name,
                                     const DataType& type,
                                     const RtlirModule* mod) {
  typedefs_[name] = type;
  RecordTypeFacts(name, type, nullptr, InternedGenPrefix(), mod);
}

bool Elaborator::AdoptFoldedTypeRef(DataType& dt, const Expr* ref,
                                    const std::optional<DataType>& type,
                                    const RtlirModule* mod) {
  if (dt.type_ref_use == TypeRefUse::kArgument || !type ||
      !IsFoldedVector(*type) || !FoldMayDifferByPlace()) {
    return false;
  }
  auto [named, fresh] = folded_type_ref_names_.try_emplace(ref);
  if (fresh) {
    named->second = *arena_.Create<std::string>(
        std::format("type({})", folded_type_ref_names_.size()));
  }
  folded_type_refs_[named->second] = {ref, FoldedTypeRefOwner(), *type};
  RecordFoldedTypeRef(named->second, *type, mod);
  DataType place_type;
  place_type.kind = DataTypeKind::kNamed;
  place_type.type_name = named->second;
  AdoptReferencedType(dt, place_type);
  return true;
}

bool Elaborator::AdoptExpressionTypeRef(DataType& dt, const Expr* ref,
                                        const RtlirModule* mod) {
  if (!ref->scope_prefix.empty()) {
    if (std::optional<DataType> scoped = TypeRefExprType(ref, mod)) {
      AdoptExpressionType(dt, scoped, arena_);
      return true;
    }
  }
  if (ref->kind == ExprKind::kIdentifier) return false;
  std::optional<DataType> type = TypeRefExprType(ref, mod);
  if (!AdoptFoldedTypeRef(dt, ref, type, mod)) {
    AdoptExpressionType(dt, type, arena_);
  }
  return true;
}

void Elaborator::RefreshFoldedTypeRef(std::string_view name,
                                      const RtlirModule* mod) {
  auto found = folded_type_refs_.find(name);
  if (found == folded_type_refs_.end()) return;
  std::optional<DataType> type = TypeRefExprType(found->second.operand, mod);
  if (!type) return;
  found->second.folded = *type;
  RecordFoldedTypeRef(name, *type, mod);
}

void Elaborator::EnterFoldedTypeRefOwner(const void* owner) {
  for (const auto& [kName, kFolded] : folded_type_refs_) {
    if (kFolded.owner == owner) typedefs_[kName] = kFolded.folded;
  }
}

void Elaborator::LeaveFoldedTypeRefOwner(const void* owner,
                                         const RtlirModule* mod) {
  std::vector<std::string_view> owned;
  for (const auto& [kName, kFolded] : folded_type_refs_) {
    if (kFolded.owner == owner) owned.push_back(kName);
  }
  for (std::string_view name : owned) RefreshFoldedTypeRef(name, mod);
}

void Elaborator::LeaveGenerateBodyTypeRefs(
    const std::vector<ModuleItem*>& items, RtlirModule* mod) {
  if (gen_body_owners_.empty() || gen_body_owners_.back() != &items) return;
  LeaveFoldedTypeRefOwner(&items, mod);
  MovePlaceTypeFactsInto(mod);
}

void Elaborator::RecordTypeFacts(std::string_view name, const DataType& type,
                                 const ScopeMap* scope, std::string_view step,
                                 const RtlirModule* mod) {
  RtlirTypeParamFacts facts = ParamTypeFacts(
      name, type, {typedefs_, aggregate_typedef_names_, arena_}, scope);
  facts.gen_prefix = step;
  place_type_facts_[mod].push_back(facts);
}

std::string_view Elaborator::EnterTypeStep(std::string_view name) {
  const std::string kStep = std::format("{}:type:{}:", gen_prefix_, name);
  const std::string_view kInterned{
      arena_.AllocString(kStep.c_str(), kStep.size()), kStep.size()};
  gen_prefix_scopes_.insert(gen_prefix_scopes_.end() - 1, kInterned);
  return kInterned;
}

void Elaborator::RecordBlockTypeFacts(std::string_view name,
                                      const RtlirModule* mod) {
  if (gen_prefix_.empty()) return;
  const ScopeMap kScope = BuildParamScope(mod);
  auto own = typedefs_.extract(name);
  if (own.empty()) return;
  RecordTypeFacts(name, own.mapped(), &kScope, EnterTypeStep(name), mod);
  typedefs_.insert(std::move(own));
}

void Elaborator::MovePlaceTypeFactsInto(RtlirModule* mod) {
  auto placed = place_type_facts_.extract(mod);
  if (placed.empty()) return;
  mod->type_param_facts.insert(mod->type_param_facts.end(),
                               placed.mapped().begin(), placed.mapped().end());
}

}  // namespace delta
