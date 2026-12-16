#pragma once

#include <cstddef>
#include <cstdint>
#include <deque>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"

namespace delta {

class SimContext;
struct ModuleItem;

inline constexpr int32_t kDpiNoTimescale = INT32_MIN;

struct DpiScope {
  std::string name;
  std::string_view module_name;
  int32_t time_unit = kDpiNoTimescale;
  int32_t time_precision = kDpiNoTimescale;
};

enum class DpiPackedArgPassing : uint8_t {
  kCanonical,
  kSv31aReference,
};

DpiPackedArgPassing DpiPassingSemanticsOfSpecString(
    std::string_view dpi_spec_string);

struct DpiRtFunction {
  std::string_view c_name;
  std::string_view sv_name;
  std::string_view key = {};
  const ModuleItem* decl = nullptr;
  DataTypeKind return_type = DataTypeKind::kVoid;
  bool return_is_unsigned = false;
  std::vector<DpiArg> args;
  DpiRtCallback impl;
  DpiRtArgCallback arg_impl;
  bool is_pure = false;
  bool is_context = false;
  bool is_task = false;
  DpiPackedArgPassing packed_arg_passing = DpiPackedArgPassing::kCanonical;
  std::string unbound_reason;
};

struct DpiRtExport {
  std::string_view c_name;
  std::string_view sv_name;
  std::string scope_name;
  DpiRtCallback impl;
  DpiRtArgCallback arg_impl;
  bool is_context = true;
  bool is_task = false;
  DataTypeKind return_type = DataTypeKind::kVoid;
  std::vector<DpiArg> args;
};

std::string_view DpiGlobalName(const DpiRtFunction& func);
std::string_view DpiGlobalName(const DpiRtExport& exp);

enum class DpiExportCallStatus : uint8_t {
  kOk,
  kNoncontextChain,
  kScopeMismatch,
  kFunctionCallsTask,
  kDisabledStateExportCall,
};

bool DpiCurrentDisabledState();
void DpiSetCurrentDisabledState(bool disabled);
void DpiAckCurrentDisable();
bool DpiCurrentDisableAcknowledged();

const DpiScope* DpiRegisterScope(std::string_view name);
const DpiScope* DpiScopeFromName(std::string_view name);
const char* DpiNameFromScope(const DpiScope* scope);
bool DpiScopeIsValid(const DpiScope* scope);

void DpiSetScopeTimescale(const DpiScope* scope, int32_t time_unit,
                          int32_t time_precision);
bool DpiScopeTimescale(const DpiScope* scope, int32_t* time_unit,
                       int32_t* time_precision);

class DpiRuntime {
 public:
  void SetRun(const SimContext* run) { run_ = run; }
  const SimContext* Run() const { return run_; }

  void RegisterImport(DpiRtFunction func);
  std::vector<DpiRtFunction>& Imports() { return imports_; }
  std::vector<DpiRtExport>& Exports() { return exports_; }
  const DpiRtFunction* FindImport(std::string_view key) const;
  const DpiRtFunction* FindImportOf(const ModuleItem* decl) const;

  void RegisterExport(DpiRtExport exp);
  const DpiRtExport* FindExport(std::string_view sv_name) const;

  const DpiRtExport* FindExportInScope(std::string_view sv_name,
                                       std::string_view scope_name) const;

  DpiArgValue CallImport(std::string_view key,
                         const std::vector<DpiArgValue>& args) const;

  static DpiArgValue UndeterminedOutputValue(DataTypeKind type,
                                             uint32_t width = 0);

  DpiArgValue CallImportWithArgs(std::string_view key,
                                 std::vector<DpiArgValue>& actuals) const;

  DpiArgValue CallImportDetectingChanges(
      std::string_view key, std::vector<DpiArgValue>& actuals,
      std::vector<DpiArgValueChange>& changes) const;

  DpiArgValue CallImportReusingPureResult(const DpiRtFunction& import,
                                          const std::vector<DpiArgValue>& args);

  void PushScope(DpiScope scope);
  void PopScope();
  const DpiScope* CurrentScope() const;
  void SetScope(const DpiScope* scope);
  bool HoldsScope(const DpiScope* scope) const;

  void EnterContextImportCall(std::string_view sv_name, DpiScope decl_scope,
                              bool is_task = false);
  void EnterNoncontextImportCall(std::string_view sv_name,
                                 bool is_task = false);

  void EnterDeclaredImportCall(std::string_view key, DpiScope decl_scope);

  void LeaveImportCall();

  DpiExportCallStatus CallExportFromImport(
      std::string_view sv_name, const std::vector<DpiArgValue>& args,
      DpiArgValue* out_result, std::vector<DpiArgValue>* written = nullptr);

  std::string_view CurrentImportName() const {
    return call_chain_.empty() ? std::string_view()
                               : call_chain_.back().sv_name;
  }

  bool CheckImportedSubroutineDisableReturn(bool is_task,
                                            int task_return_value) const;

 private:
  void VerifyImportFunctionReturnUnderDisable(std::string_view sv_name);

  void IssueDisableProtocolFatalError(const std::string& message);

  DpiExportCallStatus CheckExportCallPermitted(const DpiRtExport* exp,
                                               std::string_view sv_name);

  struct ImportFrame {
    std::string_view sv_name;
    bool is_context = false;
    bool is_task = false;
    const DpiScope* entry_scope = nullptr;
    bool entry_scope_from_stack = false;
  };

  const SimContext* run_ = nullptr;
  std::vector<DpiRtFunction> imports_;
  std::unordered_map<std::string_view, size_t> import_index_;
  std::unordered_map<const ModuleItem*, size_t> declared_imports_;
  std::vector<DpiRtExport> exports_;
  std::unordered_map<std::string_view, size_t> export_index_;
  std::unordered_map<std::string, size_t> export_scope_index_;
  std::unordered_map<std::string, DpiArgValue> pure_results_;
  std::vector<const DpiScope*> scope_stack_;
  std::deque<DpiScope> unnamed_scopes_;
  const DpiScope* current_scope_ = nullptr;
  std::vector<ImportFrame> call_chain_;
  bool disable_protocol_fatal_ = false;
};

void DpiSetForeignRuntime(DpiRuntime* runtime);
DpiRuntime* DpiForeignRuntime();

}  // namespace delta
