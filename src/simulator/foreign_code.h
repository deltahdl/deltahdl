#ifndef DELTA_SIMULATOR_FOREIGN_CODE_H_
#define DELTA_SIMULATOR_FOREIGN_CODE_H_

#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "common/diagnostic.h"

namespace delta {

std::string_view ForeignCodeRootSwitch();

class ForeignCodeLocator {
 public:
  void SetRoot(std::string_view directory);
  bool HasRoot() const;
  std::string Root() const;
  std::string Resolve(std::string_view path) const;

 private:
  std::string root_;
};

std::string_view ForeignCodeBootstrapHeader();

struct ForeignCodeBootstrap {
  std::vector<std::string> libraries;
  std::string error;
  bool Ok() const { return error.empty(); }
};

ForeignCodeBootstrap ParseForeignCodeBootstrap(std::string_view text);

enum class ForeignCodeSpecificationMethod : uint8_t {
  kBootstrapFileEntry,
  kLibSwitch,
};

std::string_view ForeignCodeLibListSwitch();
std::string_view ForeignCodeLibSwitch();

std::string_view ForeignCodeSharedLibraryExtension();
std::string ForeignCodeSharedLibraryFileName(
    std::string_view pathname_without_extension);

struct ForeignCodeLibrary {
  std::string path;
  ForeignCodeSpecificationMethod method =
      ForeignCodeSpecificationMethod::kBootstrapFileEntry;
};

bool ForeignCodeIsSameFile(std::string_view a, std::string_view b);

std::vector<ForeignCodeLibrary> ForeignCodeLoadOrder(
    const std::vector<std::string>& bootstrap_entries,
    const std::vector<std::string>& lib_switch_values);

struct ForeignCodeLibList {
  std::string path;
  std::string root;
};

std::vector<std::string> ForeignCodeResolveBootstrapEntries(
    const ForeignCodeBootstrap& file, std::string_view root);

using ForeignCodeFileLoader =
    std::function<std::optional<std::string>(const std::string& file)>;

std::optional<std::string> LoadForeignCodeFile(const std::string& file);

bool ForeignCodeLoadLibraries(
    const std::vector<std::string>& bootstrap_entries,
    const std::vector<std::string>& lib_switch_values, DiagEngine& diag,
    const ForeignCodeFileLoader& load = LoadForeignCodeFile);

}  // namespace delta

#endif
