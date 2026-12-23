#pragma once

#include <filesystem>
#include <initializer_list>
#include <string_view>
#include <vector>

#include "common/arena.h"
#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "common/source_mgr.h"
#include "driver/cli_options.h"
#include "driver/protect_license_libraries.h"
#include "driver/source_units.h"
#include "fixture_diagnosed.h"
#include "helpers_diagnostic_view.h"
#include "parser/ast_design.h"
#include "parser/ast_module.h"
#include "parser/ast_specify.h"
#include "parser/library_map.h"

using namespace delta;

struct LibraryCommandLine {
  SourceManager mgr;
  Arena arena;
  GuardedDiagEngine diag{mgr};
  LibraryMap libs;
  CompilationUnit* unit = nullptr;

  bool LoadMap(const std::filesystem::path& map_file) {
    libs.ResolvePositionsAgainst(mgr);
    return libs.LoadMapFile(map_file);
  }

  bool Compile(const std::vector<std::filesystem::path>& files) {
    CliOptions opts;
    for (const auto& file : files) opts.source_files.push_back(file.string());
    ProtectLicenseLibraries licenses;
    PreprocResult pp = PreprocessSources({opts, licenses}, mgr, diag);
    if (pp.unreadable || diag.Engine().HasErrors()) return false;
    unit = ParseSource(pp, mgr, diag, arena);
    if (unit == nullptr || diag.Engine().HasErrors()) return false;
    ApplyPreprocMetadata(unit, pp);
    auto file_holding = [&pp](SourceLoc loc) {
      return SourceFileHoldingLine(pp, loc.line);
    };
    if (!libs.TagCompilationUnit(*unit, file_holding, CanonicalSourcePath,
                                 diag)) {
      return false;
    }
    for (auto* cfg : libs.DeclaredConfigs()) unit->configs.push_back(cfg);
    return true;
  }

  bool CompileUnderMap(const std::filesystem::path& map_file,
                       const std::vector<std::filesystem::path>& files) {
    return LoadMap(map_file) && Compile(files);
  }

  std::vector<std::string_view> LibrariesOf(std::string_view name) const {
    std::vector<std::string_view> libraries;
    if (unit == nullptr) return libraries;
    auto add = [&](std::string_view element, std::string_view library) {
      if (element == name) libraries.push_back(library);
    };
    for (const auto* list : {&unit->modules, &unit->interfaces, &unit->programs,
                             &unit->checkers}) {
      for (const ModuleDecl* decl : *list) add(decl->name, decl->library);
    }
    for (const UdpDecl* udp : unit->udps) add(udp->name, udp->library);
    for (const PackageDecl* pkg : unit->packages) add(pkg->name, pkg->library);
    for (const ConfigDecl* cfg : unit->configs) add(cfg->name, cfg->library);
    return libraries;
  }

  DiagnosticView Reports() const {
    located_ = diag.Engine().Diagnostics();
    for (auto& report : located_) {
      report.loc = mgr.ResolveToOrigin(report.loc);
    }
    return diag.ViewOf(located_);
  }

 private:
  mutable std::vector<Diagnostic> located_;
};
