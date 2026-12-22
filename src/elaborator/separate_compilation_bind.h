#pragma once

#include <filesystem>
#include <istream>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "preprocessor/protect_license.h"

namespace delta {

class Arena;
class DiagEngine;
class SourceManager;
struct RtlirDesign;

class SeparateCompilationBinder {
 public:
  SeparateCompilationBinder(SourceManager& mgr, Arena& arena, DiagEngine& diag);

  bool LoadLibrary(const std::filesystem::path& path);

  bool LoadLibrary(std::istream& is, const std::filesystem::path& path);

  const std::vector<ProtectRuntimeLicense>& RuntimeLicenses() const {
    return runtime_licenses_;
  }

  RtlirDesign* Bind(const std::vector<std::string_view>& top_names);

  void SetLibrarySearchOrder(std::vector<std::string> order) {
    library_order_ = std::move(order);
  }

  RtlirDesign* BindConfig(std::string_view config_name);

 private:
  struct MissingCell {
    std::string name;
    SourceLoc loc;
  };

  struct Descent {
    std::unordered_set<std::string_view> reached;
    std::vector<ModuleDecl*> pending;
  };

  bool RunDescent(Descent& descent);

  bool AllCellsPrecompiled(const std::vector<std::string_view>& top_names);

  bool DesignCellsPrecompiled(const ConfigDecl* cfg);

  void ReachSubinstances(const ModuleDecl* decl, Descent& descent);

  SourceManager& mgr_;
  Arena& arena_;
  DiagEngine& diag_;
  CompilationUnit unit_;
  std::vector<MissingCell> not_precompiled_;
  std::vector<std::string> library_order_;
  std::vector<ProtectRuntimeLicense> runtime_licenses_;
};

}  // namespace delta
