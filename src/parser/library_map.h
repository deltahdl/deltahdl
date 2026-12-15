#pragma once

#include <filesystem>
#include <functional>
#include <memory>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

#include "common/source_loc.h"

namespace delta {

class Arena;
struct CompilationUnit;
struct ConfigDecl;
struct LibraryDecl;
class DiagEngine;
class SourceManager;

class LibraryMap {
 public:
  void AddDeclaration(const LibraryDecl& decl, std::string_view base_dir);

  std::string_view LibraryForFile(std::string_view path) const;

  std::vector<std::string_view> LibrariesForFile(std::string_view path) const;

  SourceLoc FirstDeclarationClaiming(std::string_view path) const;

  static bool PathMatches(std::string_view spec, std::string_view base_dir,
                          std::string_view path);

  static std::string ResolveSpec(std::string_view raw_spec,
                                 std::string_view base_dir);

  void ResolvePositionsAgainst(SourceManager& mgr);

  bool LoadMapFile(const std::filesystem::path& map_file,
                   std::vector<std::string>* errors = nullptr);

  bool TagCompilationUnit(
      CompilationUnit& cu,
      const std::function<std::string_view(SourceLoc)>& file_holding,
      const std::function<std::string(std::string_view, std::error_code&)>&
          canonical,
      DiagEngine& diag) const;

  std::vector<std::string_view> LibraryDeclarationOrder() const;

  std::vector<ConfigDecl*> DeclaredConfigs() const;

  static bool IsLibraryName(std::string_view name);

  std::vector<std::string> ResolveSearchOrder(
      const std::vector<std::string>& cli_override,
      std::vector<std::string>* errors = nullptr) const;

 private:
  struct Entry {
    std::string library;
    std::string base_dir;
    std::string spec;
    SourceLoc loc;
  };
  std::vector<Entry> entries_;
  SourceManager* mgr_ = nullptr;
  std::shared_ptr<SourceManager> own_mgr_;
  std::vector<std::shared_ptr<Arena>> arenas_;
  std::vector<std::pair<ConfigDecl*, std::string>> map_configs_;

  std::vector<const Entry*> EntriesClaiming(std::string_view path) const;

  bool LoadMapFileImpl(const std::filesystem::path& map_file,
                       std::vector<std::filesystem::path>& stack,
                       std::vector<std::string>* errors);

  bool LoadDescriptionsInOrder(const CompilationUnit& cu,
                               const std::filesystem::path& canon,
                               std::vector<std::filesystem::path>& stack,
                               std::vector<std::string>* errors);
};

std::string CanonicalSourcePath(std::string_view file, std::error_code& ec);

}  // namespace delta
