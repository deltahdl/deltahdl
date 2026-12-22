#include "simulator/dpi_runtime.h"

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"

namespace delta {

namespace {
thread_local bool g_disabled_state = false;
thread_local bool g_disable_acked = false;
}  // namespace

bool DpiCurrentDisabledState() { return g_disabled_state; }

void DpiSetCurrentDisabledState(bool disabled) {
  g_disabled_state = disabled;
  if (!disabled) g_disable_acked = false;
}

void DpiAckCurrentDisable() { g_disable_acked = true; }

bool DpiCurrentDisableAcknowledged() { return g_disable_acked; }

DpiPackedArgPassing DpiPassingSemanticsOfSpecString(
    std::string_view dpi_spec_string) {
  return dpi_spec_string == "DPI" ? DpiPackedArgPassing::kSv31aReference
                                  : DpiPackedArgPassing::kCanonical;
}

namespace {

int64_t NumericToInt(const DpiArgValue& v) {
  switch (v.type) {
    case DataTypeKind::kReal:
    case DataTypeKind::kShortreal:
    case DataTypeKind::kRealtime:
      return static_cast<int64_t>(std::llround(v.AsReal()));
    case DataTypeKind::kLongint:
    case DataTypeKind::kTime:
      return v.AsLongint();
    case DataTypeKind::kBit:
      return v.AsBit();
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
      return v.AsLogic();
    case DataTypeKind::kInteger:
      return static_cast<int32_t>(v.AsLogicVec().aval);
    default:
      return v.AsInt();
  }
}

double NumericToReal(const DpiArgValue& v) {
  switch (v.type) {
    case DataTypeKind::kReal:
    case DataTypeKind::kShortreal:
    case DataTypeKind::kRealtime:
      return v.AsReal();
    case DataTypeKind::kLongint:
    case DataTypeKind::kTime:
      return static_cast<double>(v.AsLongint());
    case DataTypeKind::kBit:
      return static_cast<double>(v.AsBit());
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
      return static_cast<double>(v.AsLogic());
    case DataTypeKind::kInteger:
      return static_cast<double>(static_cast<int32_t>(v.AsLogicVec().aval));
    default:
      return static_cast<double>(v.AsInt());
  }
}

bool SameArgValue(const DpiArgValue& a, const DpiArgValue& b) {
  if (a.type != b.type) return false;
  if (a.IsArray() || b.IsArray()) {
    return std::equal(a.elements.begin(), a.elements.end(), b.elements.begin(),
                      b.elements.end(), SameArgValue);
  }
  if (a.IsWideVec() || b.IsWideVec()) {
    return a.VecWidth() == b.VecWidth() &&
           std::equal(a.AsLogicVecWords().begin(), a.AsLogicVecWords().end(),
                      b.AsLogicVecWords().begin(), b.AsLogicVecWords().end(),
                      [](SvLogicVecVal x, SvLogicVecVal y) {
                        return x.aval == y.aval && x.bval == y.bval;
                      });
  }
  switch (a.type) {
    case DataTypeKind::kInteger:
      return a.AsLogicVec().aval == b.AsLogicVec().aval &&
             a.AsLogicVec().bval == b.AsLogicVec().bval;
    case DataTypeKind::kReal:
    case DataTypeKind::kShortreal:
    case DataTypeKind::kRealtime:
      return a.AsReal() == b.AsReal();
    case DataTypeKind::kLongint:
    case DataTypeKind::kTime:
      return a.AsLongint() == b.AsLongint();
    case DataTypeKind::kString:
      return a.AsString() == b.AsString();
    case DataTypeKind::kChandle:
      return a.AsChandle() == b.AsChandle();
    case DataTypeKind::kBit:
      return a.AsBit() == b.AsBit();
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
      return a.AsLogic() == b.AsLogic();
    default:
      return a.AsInt() == b.AsInt();
  }
}

}  // namespace

DpiArgValue CoerceArgValue(const DpiArgValue& v, DataTypeKind target) {
  if (v.IsWideVec()) return v;
  if (v.type == target) return v;
  switch (target) {
    case DataTypeKind::kReal:
    case DataTypeKind::kShortreal:
    case DataTypeKind::kRealtime: {
      DpiArgValue r = DpiArgValue::FromReal(NumericToReal(v));
      r.type = target;
      return r;
    }
    case DataTypeKind::kLongint:
    case DataTypeKind::kTime: {
      DpiArgValue r = DpiArgValue::FromLongint(NumericToInt(v));
      r.type = target;
      return r;
    }
    case DataTypeKind::kBit:
      return DpiArgValue::FromBit(
          static_cast<SvBit>(static_cast<uint64_t>(NumericToInt(v)) & 1U));
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg: {
      DpiArgValue r = DpiArgValue::FromLogic(
          static_cast<SvLogic>(static_cast<uint64_t>(NumericToInt(v)) & 1U));
      r.type = target;
      return r;
    }
    case DataTypeKind::kInteger:
      return DpiArgValue::FromLogicVec(
          SvLogicVecVal{static_cast<uint32_t>(NumericToInt(v)), 0});
    case DataTypeKind::kByte: {
      DpiArgValue r =
          DpiArgValue::FromInt(static_cast<int8_t>(NumericToInt(v)));
      r.type = target;
      return r;
    }
    case DataTypeKind::kShortint: {
      DpiArgValue r =
          DpiArgValue::FromInt(static_cast<int16_t>(NumericToInt(v)));
      r.type = target;
      return r;
    }
    case DataTypeKind::kString:
      return v.type == DataTypeKind::kString ? v : DpiArgValue::FromString("");
    case DataTypeKind::kChandle:
      return v.type == DataTypeKind::kChandle
                 ? v
                 : DpiArgValue::FromChandle(nullptr);
    default: {
      DpiArgValue r =
          DpiArgValue::FromInt(static_cast<int32_t>(NumericToInt(v)));
      r.type = target;
      return r;
    }
  }
}

void DpiRuntime::RegisterImport(DpiRtFunction func) {
  if (func.key.empty()) func.key = func.sv_name;
  import_index_[func.key] = imports_.size();
  if (func.decl != nullptr) declared_imports_[func.decl] = imports_.size();
  imports_.push_back(std::move(func));
}

const DpiRtFunction* DpiRuntime::FindImport(std::string_view key) const {
  auto it = import_index_.find(key);
  if (it == import_index_.end()) return nullptr;
  return &imports_[it->second];
}

const DpiRtFunction* DpiRuntime::FindImportOf(const ModuleItem* decl) const {
  auto it = declared_imports_.find(decl);
  if (it == declared_imports_.end()) return nullptr;
  return &imports_[it->second];
}

namespace {
std::string ExportInstanceKey(std::string_view sv_name,
                              std::string_view scope_name) {
  std::string key(scope_name);
  key += '\0';
  key += sv_name;
  return key;
}
}  // namespace

void DpiRuntime::RegisterExport(DpiRtExport exp) {
  exp.is_context = true;
  if (!exp.scope_name.empty()) {
    export_scope_index_[ExportInstanceKey(exp.sv_name, exp.scope_name)] =
        exports_.size();
  }
  export_index_[exp.sv_name] = exports_.size();
  exports_.push_back(std::move(exp));
}

const DpiRtExport* DpiRuntime::FindExport(std::string_view sv_name) const {
  auto it = export_index_.find(sv_name);
  if (it == export_index_.end()) return nullptr;
  return &exports_[it->second];
}

const DpiRtExport* DpiRuntime::FindExportInScope(
    std::string_view sv_name, std::string_view scope_name) const {
  auto it = export_scope_index_.find(ExportInstanceKey(sv_name, scope_name));
  if (it == export_scope_index_.end()) return nullptr;
  return &exports_[it->second];
}

DpiArgValue DpiRuntime::CallImport(std::string_view key,
                                   const std::vector<DpiArgValue>& args) const {
  const auto* func = FindImport(key);
  if (!func || !func->impl) return DpiArgValue::FromInt(0);
  return func->impl(args);
}

namespace {

void AppendTextKey(std::string& key, std::string_view text) {
  key += std::to_string(text.size());
  key += '"';
  key += text;
}

void AppendArgKey(std::string& key, const DpiArgValue& arg) {
  key += std::to_string(static_cast<int>(arg.type));
  key += ':';
  if (arg.IsArray()) {
    key += '[';
    for (const DpiArgValue& element : arg.elements) {
      AppendArgKey(key, element);
      key += ',';
    }
    key += ']';
    for (const DpiArrayRange& range : arg.ranges) {
      key += std::to_string(range.left) + ':' + std::to_string(range.right);
      key += ',';
    }
    return;
  }
  if (arg.IsWideVec()) {
    for (const SvLogicVecVal& word : arg.AsLogicVecWords()) {
      key += std::to_string(word.aval) + '/' + std::to_string(word.bval) + ',';
    }
    return;
  }
  switch (arg.type) {
    case DataTypeKind::kString:
      AppendTextKey(key, arg.AsString());
      break;
    case DataTypeKind::kReal:
    case DataTypeKind::kShortreal:
    case DataTypeKind::kRealtime:
      key += std::to_string(std::bit_cast<uint64_t>(arg.AsReal()));
      break;
    case DataTypeKind::kChandle:
      key += std::to_string(reinterpret_cast<uintptr_t>(arg.AsChandle()));
      break;
    case DataTypeKind::kBit:
      key += std::to_string(static_cast<int>(arg.AsBit()));
      break;
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
      key += std::to_string(static_cast<int>(arg.AsLogic()));
      break;
    case DataTypeKind::kInteger:
      key += std::to_string(arg.AsLogicVec().aval);
      key += '/';
      key += std::to_string(arg.AsLogicVec().bval);
      break;
    case DataTypeKind::kLongint:
    case DataTypeKind::kTime:
      key += std::to_string(arg.AsLongint());
      break;
    default:
      key += std::to_string(arg.AsInt());
      break;
  }
}

std::string PureCallArgKey(std::string_view import_key,
                           const std::vector<DpiArgValue>& args) {
  std::string key;
  AppendTextKey(key, import_key);
  for (const auto& arg : args) {
    key += '|';
    AppendArgKey(key, arg);
  }
  return key;
}

}  // namespace

DpiArgValue DpiRuntime::CallImportReusingPureResult(
    const DpiRtFunction& import, const std::vector<DpiArgValue>& args) {
  if (!import.is_pure) return CallImport(import.key, args);

  std::string call = PureCallArgKey(import.key, args);
  auto it = pure_results_.find(call);
  if (it != pure_results_.end()) return it->second;

  DpiArgValue result = CallImport(import.key, args);
  pure_results_.emplace(std::move(call), result);
  return result;
}

DpiArgValue DpiRuntime::UndeterminedOutputValue(DataTypeKind type,
                                                uint32_t width) {
  if (width > DpiInlineValueBits(type)) {
    return DpiArgValue::FromLogicVecWords(
        std::vector<SvLogicVecVal>(DpiCanonicalWordCount(width),
                                   SvLogicVecVal{0, 0}),
        width, type);
  }
  switch (type) {
    case DataTypeKind::kLongint:
    case DataTypeKind::kTime:
      return DpiArgValue::FromLongint(0);
    case DataTypeKind::kReal:
    case DataTypeKind::kShortreal:
    case DataTypeKind::kRealtime:
      return DpiArgValue::FromReal(0.0);
    case DataTypeKind::kString:
      return DpiArgValue::FromString("");
    case DataTypeKind::kChandle:
      return DpiArgValue::FromChandle(nullptr);
    case DataTypeKind::kBit:
      return DpiArgValue::FromBit(0);
    case DataTypeKind::kLogic:
    case DataTypeKind::kReg:
      return DpiArgValue::FromLogic(0);
    case DataTypeKind::kInteger:
      return DpiArgValue::FromLogicVec(SvLogicVecVal{});
    default:
      return DpiArgValue::FromInt(0);
  }
}

DpiArgValue DpiRuntime::CallImportWithArgs(
    std::string_view key, std::vector<DpiArgValue>& actuals) const {
  const auto* func = FindImport(key);
  if (!func) return DpiArgValue::FromInt(0);

  std::vector<DpiArgValue> callee = actuals;
  for (size_t i = 0; i < func->args.size() && i < callee.size(); ++i) {
    if (func->args[i].direction == Direction::kOutput) {
      DpiArgValue seeded =
          UndeterminedOutputValue(func->args[i].type, func->args[i].width);
      seeded.ranges = callee[i].ranges;
      callee[i] = std::move(seeded);
    } else {
      callee[i] = CoerceArgValue(callee[i], func->args[i].type);
    }
  }

  DpiArgValue result = DpiArgValue::FromInt(0);
  if (func->arg_impl) {
    result = func->arg_impl(callee);
  } else if (func->impl) {
    result = func->impl(callee);
  }

  if (DpiCurrentDisabledState()) {
    return UndeterminedOutputValue(func->return_type);
  }

  for (size_t i = 0; i < func->args.size() && i < actuals.size(); ++i) {
    Direction dir = func->args[i].direction;
    if (dir == Direction::kOutput || dir == Direction::kInout) {
      actuals[i] = CoerceArgValue(callee[i], actuals[i].type);
    }
  }
  return result;
}

DpiArgValue DpiRuntime::CallImportDetectingChanges(
    std::string_view key, std::vector<DpiArgValue>& actuals,
    std::vector<DpiArgValueChange>& changes) const {
  const auto* func = FindImport(key);
  if (!func) return DpiArgValue::FromInt(0);

  std::vector<DpiArgValue> before = actuals;

  DpiArgValue result = CallImportWithArgs(key, actuals);

  for (size_t i = 0; i < func->args.size() && i < actuals.size(); ++i) {
    Direction dir = func->args[i].direction;
    if (dir != Direction::kOutput && dir != Direction::kInout) continue;
    if (SameArgValue(before[i], actuals[i])) continue;
    changes.push_back(DpiArgValueChange{i});
  }
  return result;
}

void DpiRuntime::EnterContextImportCall(std::string_view sv_name,
                                        DpiScope decl_scope, bool is_task) {
  if (call_chain_.empty()) DpiSetCurrentDisabledState(false);
  PushScope(std::move(decl_scope));
  call_chain_.push_back({sv_name, true, is_task});
}

void DpiRuntime::EnterNoncontextImportCall(std::string_view sv_name,
                                           bool is_task) {
  if (call_chain_.empty()) DpiSetCurrentDisabledState(false);
  bool from_stack =
      !scope_stack_.empty() && current_scope_ == scope_stack_.back();
  call_chain_.push_back({sv_name, false, is_task, current_scope_, from_stack});
}

void DpiRuntime::EnterDeclaredImportCall(std::string_view key,
                                         DpiScope decl_scope) {
  const auto* func = FindImport(key);
  const std::string_view kName = func != nullptr ? func->sv_name : key;
  const bool kIsTask = func != nullptr && func->is_task;
  if (func == nullptr || func->is_pure || !func->is_context) {
    EnterNoncontextImportCall(kName, kIsTask);
    return;
  }
  EnterContextImportCall(kName, std::move(decl_scope), kIsTask);
}

void DpiRuntime::LeaveImportCall() {
  if (call_chain_.empty()) return;
  if (!call_chain_.back().is_task) {
    VerifyImportFunctionReturnUnderDisable(call_chain_.back().sv_name);
  }
  bool had_context = call_chain_.back().is_context;
  const DpiScope* entry_scope = call_chain_.back().entry_scope;
  bool entry_scope_from_stack = call_chain_.back().entry_scope_from_stack;
  call_chain_.pop_back();
  if (call_chain_.empty()) DpiSetCurrentDisabledState(false);
  if (had_context) {
    PopScope();
    return;
  }
  if (entry_scope_from_stack) {
    current_scope_ = scope_stack_.empty() ? nullptr : scope_stack_.back();
    return;
  }
  current_scope_ = entry_scope;
}

bool DpiRuntime::CheckImportedSubroutineDisableReturn(
    bool is_task, int task_return_value) const {
  if (!DpiCurrentDisabledState()) return true;
  if (is_task) {
    return task_return_value == 1;
  }
  return DpiCurrentDisableAcknowledged();
}

void DpiRuntime::VerifyImportFunctionReturnUnderDisable(
    std::string_view sv_name) {
  if (CheckImportedSubroutineDisableReturn(false, 0)) return;
  IssueDisableProtocolFatalError(
      "35.9 item c): imported function '" + std::string(sv_name) +
      "' returned while a disable was in effect without having called "
      "svAckDisabledState()");
}

void DpiRuntime::IssueDisableProtocolFatalError(const std::string& message) {
  if (disable_protocol_fatal_) return;
  disable_protocol_fatal_ = true;
  std::cerr << "FATAL: " << message << "\n";
}

}  // namespace delta
