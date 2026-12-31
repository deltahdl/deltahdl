#include "simulator/foreign_code.h"

#include <cstddef>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

#include "common/diagnostic.h"
#include "common/source_loc.h"
#include "simulator/shared_library.h"
#include "simulator/vpi_globals.h"

namespace delta {

std::string_view ForeignCodeBootstrapHeader() { return "#!SV_LIBRARIES"; }

namespace {

bool IsBlank(char c) { return c == ' ' || c == '\t' || c == '\r'; }

std::string ParseBootstrapEntry(std::string_view line, std::size_t line_no,
                                std::string* error) {
  if (line.empty() || !IsBlank(line.front())) {
    *error = "line " + std::to_string(line_no) +
             ": a library entry has to be indented by one or more blanks";
    return "";
  }
  std::size_t begin = 0;
  while (begin < line.size() && IsBlank(line[begin])) ++begin;
  if (begin == line.size()) {
    *error = "line " + std::to_string(line_no) +
             ": a line holds one library entry or a comment, and this holds "
             "neither";
    return "";
  }
  std::size_t end = begin;
  while (end < line.size() && !IsBlank(line[end])) ++end;
  std::size_t rest = end;
  while (rest < line.size() && IsBlank(line[rest])) ++rest;
  if (rest != line.size()) {
    *error = "line " + std::to_string(line_no) +
             ": a line holds exactly one library entry, and this holds more";
    return "";
  }
  return std::string(line.substr(begin, end - begin));
}

std::string_view NextLine(std::string_view text, std::size_t* pos) {
  const std::size_t kNewline = text.find('\n', *pos);
  const std::size_t kEnd =
      kNewline == std::string_view::npos ? text.size() : kNewline;
  std::string_view line = text.substr(*pos, kEnd - *pos);
  *pos = kNewline == std::string_view::npos ? text.size() : kNewline + 1;
  return line;
}

bool IsCommentLine(std::string_view line) {
  std::size_t first = 0;
  while (first < line.size() && IsBlank(line[first])) ++first;
  return first < line.size() && line[first] == '#';
}

std::string MissingHeaderError() {
  return "line 1: the first line of a bootstrap file contains " +
         std::string(ForeignCodeBootstrapHeader());
}

}  // namespace

ForeignCodeBootstrap ParseForeignCodeBootstrap(std::string_view text) {
  ForeignCodeBootstrap file;
  std::size_t line_no = 0;
  std::size_t pos = 0;
  while (pos < text.size()) {
    const std::string_view kLine = NextLine(text, &pos);
    ++line_no;
    if (line_no == 1) {
      if (kLine.find(ForeignCodeBootstrapHeader()) == std::string_view::npos) {
        file.error = MissingHeaderError();
        return file;
      }
      continue;
    }
    if (IsCommentLine(kLine)) continue;
    std::string entry = ParseBootstrapEntry(kLine, line_no, &file.error);
    if (!file.Ok()) return file;
    file.libraries.push_back(entry);
  }
  if (line_no == 0) file.error = MissingHeaderError();
  return file;
}

std::string_view ForeignCodeRootSwitch() { return "-sv_root"; }

void ForeignCodeLocator::SetRoot(std::string_view directory) {
  root_ = std::string(directory);
}

bool ForeignCodeLocator::HasRoot() const { return !root_.empty(); }

std::string ForeignCodeLocator::Root() const {
  return HasRoot() ? root_ : std::filesystem::current_path().string();
}

std::string ForeignCodeLocator::Resolve(std::string_view path) const {
  const std::filesystem::path kPath(path);
  if (kPath.is_absolute()) return kPath.string();
  return (std::filesystem::path(Root()) / kPath).string();
}

std::string_view ForeignCodeLibListSwitch() { return "-sv_liblist"; }

std::string_view ForeignCodeLibSwitch() { return "-sv_lib"; }

std::string_view ForeignCodeSharedLibraryExtension() {
#if defined(_WIN32)
  return ".dll";
#elif defined(__APPLE__)
  return ".dylib";
#else
  return ".so";
#endif
}

std::string ForeignCodeSharedLibraryFileName(
    std::string_view pathname_without_extension) {
  return std::string(pathname_without_extension) +
         std::string(ForeignCodeSharedLibraryExtension());
}

bool ForeignCodeIsSameFile(std::string_view a, std::string_view b) {
  const std::filesystem::path kA(a);
  const std::filesystem::path kB(b);
  if (kA.lexically_normal() == kB.lexically_normal()) return true;
  std::error_code ec;
  const bool kSame =
      std::filesystem::equivalent(ForeignCodeSharedLibraryFileName(a),
                                  ForeignCodeSharedLibraryFileName(b), ec);
  return !ec && kSame;
}

namespace {

void LoadOnce(std::string_view path, ForeignCodeSpecificationMethod method,
              std::vector<ForeignCodeLibrary>* order) {
  for (const ForeignCodeLibrary& loaded : *order) {
    if (ForeignCodeIsSameFile(loaded.path, path)) return;
  }
  order->push_back({std::string(path), method});
}

}  // namespace

std::vector<ForeignCodeLibrary> ForeignCodeLoadOrder(
    const std::vector<std::string>& bootstrap_entries,
    const std::vector<std::string>& lib_switch_values) {
  std::vector<ForeignCodeLibrary> order;
  for (const std::string& entry : bootstrap_entries) {
    LoadOnce(entry, ForeignCodeSpecificationMethod::kBootstrapFileEntry,
             &order);
  }
  for (const std::string& value : lib_switch_values) {
    LoadOnce(value, ForeignCodeSpecificationMethod::kLibSwitch, &order);
  }
  return order;
}

std::vector<std::string> ForeignCodeResolveBootstrapEntries(
    const ForeignCodeBootstrap& file, std::string_view root) {
  ForeignCodeLocator locator;
  locator.SetRoot(root);
  std::vector<std::string> resolved;
  resolved.reserve(file.libraries.size());
  for (const std::string& entry : file.libraries) {
    resolved.push_back(locator.Resolve(entry));
  }
  return resolved;
}

std::optional<std::string> LoadForeignCodeFile(const std::string& file) {
  if (!std::filesystem::exists(file)) {
    return "is not there with the platform's shared library extension appended";
  }
  SharedLibraryLoad load = LoadSharedLibrary(file);
  if (load.handle == nullptr) return "could not be loaded: " + load.error;
  auto* routines = static_cast<VlogStartupRoutine*>(
      SharedLibrarySymbol(load.handle, "vlog_startup_routines"));
  if (routines != nullptr) InvokeVlogStartupRoutines(routines);
  return std::nullopt;
}

namespace {

std::string_view NamedBy(ForeignCodeSpecificationMethod method) {
  return method == ForeignCodeSpecificationMethod::kBootstrapFileEntry
             ? "a bootstrap entry"
             : "-sv_lib";
}

bool LoadForeignLibrary(const ForeignCodeLibrary& library,
                        const ForeignCodeFileLoader& load, DiagEngine& diag) {
  const std::optional<std::string> kFailure =
      load(ForeignCodeSharedLibraryFileName(library.path));
  if (!kFailure) return true;
  diag.Error(SourceLoc::None(),
             "object code file '" + library.path + "', named by " +
                 std::string(NamedBy(library.method)) + ", " + *kFailure,
             Subclause("J.4"));
  return false;
}

}  // namespace

bool ForeignCodeLoadLibraries(const std::vector<std::string>& bootstrap_entries,
                              const std::vector<std::string>& lib_switch_values,
                              DiagEngine& diag,
                              const ForeignCodeFileLoader& load) {
  bool ok = true;
  for (const ForeignCodeLibrary& library :
       ForeignCodeLoadOrder(bootstrap_entries, lib_switch_values)) {
    if (!LoadForeignLibrary(library, load, diag)) ok = false;
  }
  return ok;
}

}  // namespace delta
