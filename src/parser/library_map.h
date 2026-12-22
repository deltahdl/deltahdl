#pragma once

#include <cstddef>
#include <filesystem>
#include <functional>
#include <memory>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

#include "common/source_loc.h"
#include "common/whole_file.h"

namespace delta {

class Arena;
struct CompilationUnit;
struct ConfigDecl;
struct IncludeStmt;
struct LibraryDecl;
class DiagEngine;
class SourceManager;

struct LibraryDescription {
  SourceLoc loc;
  const LibraryDecl* library = nullptr;
  const IncludeStmt* include = nullptr;
};

std::vector<LibraryDescription> LibraryDescriptionsInOrder(
    const CompilationUnit& cu);

std::filesystem::path ResolvedLibraryMapPath(const std::filesystem::path& path,
                                             std::error_code& ec);

WholeFile ReadLibraryMapFile(const std::filesystem::path& path);

struct LibraryMapFiles {
  std::function<std::filesystem::path(const std::filesystem::path& path,
                                      std::error_code& ec)>
      resolve = ResolvedLibraryMapPath;
  std::function<WholeFile(const std::filesystem::path& path)> read =
      ReadLibraryMapFile;
};

class LibraryMap {
 public:
  bool AddDeclaration(const LibraryDecl& decl, std::string_view base_dir,
                      const std::filesystem::path& map_file = {},
                      std::vector<std::string>* errors = nullptr,
                      const LibraryMapFiles& files = {});

  std::string_view LibraryForFile(std::string_view path) const;

  std::vector<std::string_view> LibrariesForFile(std::string_view path) const;

  SourceLoc FirstDeclarationClaiming(std::string_view path) const;

  static bool PathMatches(std::string_view pattern, std::string_view path);

  static std::size_t FixedDirectories(std::string_view pattern);

  static std::string ResolveSpec(std::string_view raw_spec,
                                 std::string_view base_dir);

  void ResolvePositionsAgainst(SourceManager& mgr);

  bool LoadMapFile(const std::filesystem::path& map_file,
                   std::vector<std::string>* errors = nullptr,
                   const LibraryMapFiles& files = {});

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
    std::string pattern;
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
                       std::vector<std::string>* errors,
                       const LibraryMapFiles& files);
};

std::string CanonicalSourcePath(std::string_view file, std::error_code& ec);

}  // namespace delta
