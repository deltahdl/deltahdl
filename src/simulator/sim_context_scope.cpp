#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <iterator>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/arena.h"
#include "common/source_loc.h"
#include "common/types.h"
#include "parser/ast_stmt.h"
#include "simulator/process.h"
#include "simulator/scope.h"
#include "simulator/sim_context.h"
#include "simulator/sim_context_name_tables.h"
#include "simulator/sim_context_scope_stack.h"
#include "simulator/sim_context_type_ref_compares.h"
#include "simulator/variable.h"

namespace delta {

void ScopeStack::PushScope(std::string_view package) {
  scope_stack_.push_back(Scope{{}, {}, {}, {}, package, {}, false, {}, {}, 0});
}

void ScopeStack::EnterSubroutineScope(std::string_view package,
                                      size_t named_scope_base,
                                      const ModuleItem* subroutine) {
  if (scope_stack_.empty()) return;
  Scope& frame = scope_stack_.back();
  frame.is_subroutine = true;
  frame.named_scope_base = named_scope_base;
  frame.subroutine = subroutine;
  if (!package.empty()) frame.package = package;
}

void ScopeStack::EnterDeclarationScope(std::string_view package) {
  EnterSubroutineScope(package);
  scope_stack_.back().outside_generate_blocks = true;
}

const ModuleItem* SimContext::EnterSubroutinePackage(const ModuleItem* func) {
  if (func != nullptr) {
    size_t inherited = current_process_ != nullptr
                           ? current_process_->spawned_in_named_scopes.size()
                           : 0;
    EnterSubroutineScope(SubroutinePackage(func),
                         inherited + active_scope_stack_.size(), func);
  }
  return func;
}

void ScopeStack::BindLocalVariable(std::string_view name, Variable* var) {
  if (!scope_stack_.empty()) scope_stack_.back().vars[name] = var;
}

void ScopeStack::BindScopeTypeActual(std::string_view name,
                                     const DataType* actual) {
  if (!scope_stack_.empty()) scope_stack_.back().type_actuals[name] = actual;
}

const DataType* ScopeStack::FindScopeTypeActual(std::string_view name) const {
  for (auto it = scope_stack_.crbegin(); it != VisibleFramesEnd(); ++it) {
    auto found = it->type_actuals.find(name);
    if (found != it->type_actuals.end()) return found->second;
  }
  return nullptr;
}

static bool HoldsArrayNamed(const Scope& frame, std::string_view name) {
  return frame.arrays.contains(name) || frame.queues.contains(name) ||
         frame.assoc_arrays.contains(name);
}

Scope* ScopeStack::FrameToRecordIn(std::string_view name) {
  for (auto it = scope_stack_.rbegin(); it != scope_stack_.rend(); ++it) {
    if (it->vars.contains(name) || HoldsArrayNamed(*it, name)) return &*it;
    if (it->is_subroutine) break;
  }
  return nullptr;
}

bool ScopeStack::RecordLocalClassType(std::string_view name,
                                      std::string_view type) {
  Scope* frame = FrameToRecordIn(name);
  if (frame != nullptr) frame->class_types[name] = type;
  return frame != nullptr;
}

bool ScopeStack::RecordLocalClassActuals(std::string_view name,
                                         const std::vector<DataType>* actuals) {
  Scope* frame = FrameToRecordIn(name);
  if (frame != nullptr) frame->class_actuals[name] = actuals;
  return frame != nullptr;
}

const Scope* ScopeStack::FrameDeclaring(std::string_view name) const {
  for (auto it = scope_stack_.crbegin(); it != VisibleFramesEnd(); ++it) {
    if (it->vars.contains(name) || HoldsArrayNamed(*it, name)) return &*it;
  }
  return nullptr;
}

const std::string_view* ScopeStack::FindLocalClassType(
    std::string_view name) const {
  const Scope* frame = FrameDeclaring(name);
  if (frame == nullptr) return nullptr;
  auto found = frame->class_types.find(name);
  return found != frame->class_types.end() ? &found->second : nullptr;
}

bool ScopeStack::RecordLocalLayout(std::string_view name,
                                   const StructTypeInfo* layout) {
  for (auto it = scope_stack_.rbegin(); it != scope_stack_.rend(); ++it) {
    auto var = it->vars.find(name);
    if (var != it->vars.end()) {
      var->second->local_layout = layout;
      return true;
    }
    if (HoldsArrayNamed(*it, name)) {
      it->layouts[name] = layout;
      return true;
    }
    if (it->is_subroutine) break;
  }
  return false;
}

const StructTypeInfo* ScopeStack::FindLocalLayout(std::string_view name) const {
  for (auto it = scope_stack_.crbegin(); it != VisibleFramesEnd(); ++it) {
    auto var = it->vars.find(name);
    if (var != it->vars.end() && var->second->local_layout != nullptr)
      return var->second->local_layout;
    auto array = it->layouts.find(name);
    if (array != it->layouts.end()) return array->second;
  }
  return nullptr;
}

const Scope* ScopeStack::PackageFrame() const {
  for (auto it = scope_stack_.rbegin(); it != scope_stack_.rend(); ++it) {
    if (!it->package.empty()) return &*it;
    if (it->is_subroutine) return nullptr;
  }
  return nullptr;
}

const Scope* ScopeStack::NamingSubroutineFrame() const {
  for (auto it = scope_stack_.rbegin(); it != scope_stack_.rend(); ++it) {
    if (it->is_subroutine) return &*it;
  }
  return nullptr;
}

bool ScopeStack::OutsideGenerateBlocks() const {
  const Scope* frame = NamingSubroutineFrame();
  return frame != nullptr && frame->outside_generate_blocks;
}

size_t ScopeStack::SubroutineNamedScopeBase() const {
  const Scope* frame = NamingSubroutineFrame();
  return frame != nullptr ? frame->named_scope_base : 0;
}

void ScopeStack::PopScope() {
  if (!scope_stack_.empty()) scope_stack_.pop_back();
}

Scope ScopeStack::DetachScope() {
  Scope frame = std::move(scope_stack_.back());
  scope_stack_.pop_back();
  return frame;
}

void ScopeStack::RestoreScope(Scope&& frame) {
  scope_stack_.push_back(std::move(frame));
}

std::vector<Scope> ScopeStack::SwapScopeStack(std::vector<Scope> new_stack) {
  auto old = std::move(scope_stack_);
  scope_stack_ = std::move(new_stack);
  return old;
}

std::vector<Scope> ScopeStack::TakeFramesInsideThatOf(const ModuleItem* let) {
  const auto kInside = std::find_if(scope_stack_.rbegin(), scope_stack_.rend(),
                                    [let](const Scope& frame) {
                                      return std::ranges::any_of(
                                          frame.lets, [let](const auto& held) {
                                            return held.second == let;
                                          });
                                    })
                           .base();
  std::vector<Scope> frames(std::make_move_iterator(kInside),
                            std::make_move_iterator(scope_stack_.end()));
  scope_stack_.erase(kInside, scope_stack_.end());
  return frames;
}

void ScopeStack::PutFramesBack(std::vector<Scope> frames) {
  std::ranges::move(frames, std::back_inserter(scope_stack_));
}

std::string_view SimContext::StaticFrameKey(std::string_view name) {
  const std::vector<FrameOwnerEntry>& owners =
      current_process_ != nullptr ? current_process_->frame_owners
                                  : processless_frame_owners_;
  if (!owners.empty() && !owners.back().owner.empty()) {
    return *arena_.Create<std::string>(std::string(owners.back().owner) +
                                       "::" + std::string(name));
  }
  std::string key(ActiveGenBlockPrefix());
  if (current_process_ != nullptr) key.insert(0, current_process_->inst_prefix);
  if (key.empty()) return name;
  return *arena_.Create<std::string>(key + std::string(name));
}

std::string_view SimContext::ActiveGenBlockPrefix() const {
  if (current_process_ == nullptr) return {};
  return GenBlockPrefixOf(*current_process_);
}

void TypeRefCompares::SetLoweringGenBlockPrefix(std::string_view prefix) {
  lowering_gen_prefix_ = std::string(prefix);
}

void TypeRefCompares::RecordTypeRefCompare(std::string scope, const Expr* expr,
                                           bool holds) {
  type_ref_compares_[expr][std::move(scope)] = holds;
}

void TypeRefCompares::RecordUnitTypeRefCompare(const Expr* expr, bool holds) {
  unit_type_ref_compares_[expr] = holds;
}

std::optional<bool> TypeRefCompares::TypeRefCompareIn(
    const Expr* expr, const std::string& scope) const {
  auto unit = unit_type_ref_compares_.find(expr);
  if (unit != unit_type_ref_compares_.end()) return unit->second;
  auto by_scope = type_ref_compares_.find(expr);
  if (by_scope == type_ref_compares_.end()) return std::nullopt;
  auto found = by_scope->second.find(scope);
  if (found == by_scope->second.end()) return std::nullopt;
  return found->second;
}

std::string SimContext::PlacePrefixHere() const {
  std::string scope = ActiveInstancePrefix();
  if (current_process_ != nullptr) {
    scope += ActiveGenBlockPrefix();
  } else {
    scope += LoweringGenBlockPrefix();
  }
  return scope;
}

std::optional<bool> SimContext::TypeRefCompareHere(const Expr* expr) const {
  return TypeRefCompareIn(expr, PlacePrefixHere());
}

std::vector<std::string> SimContext::PlacePrefixesHere() const {
  const std::string kInstance = ActiveInstancePrefix();
  std::vector<std::string> blocks;
  if (!OutsideGenerateBlocks()) blocks = ActiveGenBlocks();
  if (current_process_ != nullptr)
    blocks.resize(std::min(blocks.size(), GenBlockDepthOf(*current_process_)));
  std::vector<std::string> prefixes = GenerateBlockKeys(kInstance, blocks, {});
  prefixes.push_back(kInstance);
  return prefixes;
}

size_t SimContext::GenBlockDepthOf(const Process& proc) {
  const std::vector<FrameOwnerEntry>& owners = proc.frame_owners;
  const size_t kBlocks = proc.gen_prefixes.size();
  return owners.empty() ? kBlocks : std::min(owners.back().gen_depth, kBlocks);
}

std::string_view SimContext::GenBlockPrefixOf(const Process& proc) {
  const size_t kDepth = GenBlockDepthOf(proc);
  if (kDepth == 0) return {};
  return proc.gen_prefixes[kDepth - 1];
}

void SimContext::PushStaticScope(std::string_view func_name) {
  scope_stack_.push_back(Scope{static_frames_[StaticFrameKey(func_name)],
                               {},
                               {},
                               {},
                               {},
                               {},
                               false,
                               {},
                               {},
                               0});
}

void SimContext::PopStaticScope(std::string_view func_name) {
  if (!scope_stack_.empty()) {
    static_frames_[StaticFrameKey(func_name)] = scope_stack_.back().vars;
    scope_stack_.pop_back();
  }
}

std::vector<Scope>::const_reverse_iterator ScopeStack::VisibleFramesEnd()
    const {
  for (auto it = scope_stack_.crbegin(); it != scope_stack_.crend(); ++it) {
    if (it->is_subroutine) return std::next(it);
  }
  return scope_stack_.crend();
}

Variable* ScopeStack::FindLocalVariable(std::string_view name) {
  for (auto it = scope_stack_.crbegin(); it != VisibleFramesEnd(); ++it) {
    auto found = it->vars.find(name);
    if (found != it->vars.end()) return found->second;
  }
  return nullptr;
}

bool ScopeStack::NearestLocalIsNoArray(std::string_view name) const {
  for (auto it = scope_stack_.crbegin(); it != VisibleFramesEnd(); ++it) {
    if (it->queues.contains(name) || it->arrays.contains(name) ||
        it->assoc_arrays.contains(name))
      return false;
    if (it->vars.contains(name)) return true;
  }
  return false;
}

void ScopeStack::DeclareLocalLet(std::string_view name, ModuleItem* let) {
  scope_stack_.back().lets[name] = let;
}

ModuleItem* ScopeStack::FindLocalLet(std::string_view name) const {
  for (auto it = scope_stack_.crbegin(); it != VisibleFramesEnd(); ++it) {
    auto found = it->lets.find(name);
    if (found != it->lets.end()) return found->second;
  }
  return nullptr;
}

bool ScopeStack::InnermostScopeDeclares(std::string_view name) const {
  return !scope_stack_.empty() && scope_stack_.back().vars.contains(name);
}

void SimContext::PushActiveNamedScope(std::string_view name) {
  active_scope_stack_.push_back(name);
}

const std::vector<std::string_view>& SimContext::ActiveNamedScopes() const {
  return active_scope_stack_;
}

std::vector<std::string_view> SimContext::NamedScopePath() const {
  std::vector<std::string_view> path;
  if (current_process_ != nullptr) {
    path = current_process_->spawned_in_named_scopes;
  }
  path.insert(path.end(), active_scope_stack_.begin(),
              active_scope_stack_.end());
  size_t base = std::min(SubroutineNamedScopeBase(), path.size());
  path.erase(path.begin(), path.begin() + static_cast<std::ptrdiff_t>(base));
  return path;
}

Variable* SimContext::CreateLocalVariable(std::string_view name, uint32_t width,
                                          bool is_signed) {
  auto* var = arena_.Create<Variable>();
  var->value = MakeLogic4VecVal(arena_, width, 0);
  var->is_signed = is_signed;
  var->value.is_signed = is_signed;
  if (!scope_stack_.empty()) {
    scope_stack_.back().vars[name] = var;
  }
  return var;
}

Variable* SimContext::FindStaticFuncVar(std::string_view func_name,
                                        std::string_view var_name) {
  auto it = static_frames_.find(StaticFrameKey(func_name));
  if (it == static_frames_.end()) return nullptr;
  auto vit = it->second.find(var_name);
  if (vit == it->second.end()) return nullptr;
  return vit->second;
}

void SimContext::SaveStaticFuncVar(std::string_view func_name,
                                   std::string_view var_name, Variable* var) {
  static_frames_[StaticFrameKey(func_name)][var_name] = var;
}

static void CopyElements(
    std::string_view array,
    const std::unordered_map<std::string_view, Variable*>& from,
    std::unordered_map<std::string_view, Variable*>& to) {
  const std::string kElements = std::string(array) + "[";
  for (const auto& [kName, kVar] : from) {
    if (kName.starts_with(kElements)) to[kName] = kVar;
  }
}

void SimContext::SaveStaticElements(std::string_view frame,
                                    std::string_view array) {
  CopyElements(array, scope_stack_.back().vars,
               static_frames_[StaticFrameKey(frame)]);
}

void SimContext::AliasStaticElements(std::string_view frame,
                                     std::string_view array) {
  CopyElements(array, static_frames_[StaticFrameKey(frame)],
               scope_stack_.back().vars);
}

void ScopeStack::AliasLocalVariable(std::string_view name, Variable* var) {
  if (!scope_stack_.empty()) {
    scope_stack_.back().vars[name] = var;
  }
}

bool ScopeStack::RebindLocalVariable(std::string_view name, Variable* var) {
  Scope* frame = FrameToRecordIn(name);
  if (frame != nullptr) frame->vars[name] = var;
  return frame != nullptr;
}

void ScopeStack::BindGivenEvent(std::string_view formal, Variable* event) {
  Scope& callee = scope_stack_.back();
  callee.vars[formal] = event;
  callee.given_events[formal] = event;
}

const Variable* ScopeStack::EventGivenTo(std::string_view formal) const {
  const Scope* frame = FrameDeclaring(formal);
  if (frame == nullptr) return nullptr;
  const auto kGiven = frame->given_events.find(formal);
  return kGiven == frame->given_events.end() ? nullptr : kGiven->second;
}

void ScopeStack::NoteAutomaticLocal(std::string_view name) {
  const std::string kElements = std::string(name) + "[";
  for (auto& [kLocal, var] : scope_stack_.back().vars) {
    if (kLocal == name || kLocal.starts_with(kElements))
      var->is_automatic = true;
  }
}

void ScopeStack::PushFuncName(std::string_view name) {
  func_name_stack_.push_back(name);
}

void ScopeStack::PopFuncName() {
  if (!func_name_stack_.empty()) func_name_stack_.pop_back();
}

std::string_view ScopeStack::CurrentFuncName() const {
  return func_name_stack_.empty() ? std::string_view{}
                                  : func_name_stack_.back();
}

std::string_view ScopeStack::StmtFrameName(const Stmt* stmt) {
  auto [it, inserted] = stmt_frames_.try_emplace(stmt);
  if (inserted) {
    const SourceLoc& at = stmt->range.start;
    std::string_view label = stmt->label.empty() ? "block" : stmt->label;
    it->second =
        std::format("{}@{}:{}:{}", label, at.file_id, at.line, at.column);
  }
  return it->second;
}

}  // namespace delta
