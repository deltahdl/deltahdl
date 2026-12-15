#include "simulator/shared_library.h"

#include <dlfcn.h>
#include <fcntl.h>
#include <spawn.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cerrno>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

#include "common/whole_file.h"
#include "simulator/foreign_code.h"

#if defined(__APPLE__)
#include <crt_externs.h>
#endif

namespace delta {

namespace {

char** ProcessEnvironment() {
#if defined(__APPLE__)
  return *_NSGetEnviron();
#else
  return environ;
#endif
}

std::string FailureToRun(const std::vector<std::string>& argv,
                         const std::string& log) {
  std::vector<char*> args;
  args.reserve(argv.size() + 1);
  for (const std::string& arg : argv)
    args.push_back(const_cast<char*>(arg.c_str()));
  args.push_back(nullptr);
  posix_spawn_file_actions_t actions{};
  pid_t pid = 0;
  int status = 0;
  std::vector<int> errors = {
      posix_spawn_file_actions_init(&actions),
      posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, log.c_str(),
                                       O_WRONLY | O_CREAT | O_TRUNC, 0644),
      posix_spawn_file_actions_adddup2(&actions, STDOUT_FILENO, STDERR_FILENO),
      posix_spawnp(&pid, args[0], &actions, nullptr, args.data(),
                   ProcessEnvironment())};
  if (errors.back() == 0 && waitpid(pid, &status, 0) != pid) {
    errors.push_back(errno);
  }
  errors.push_back(posix_spawn_file_actions_destroy(&actions));
  for (int error : errors) {
    if (error != 0) {
      return "it could not be run: " + std::generic_category().message(error);
    }
  }
  if (status == 0) return "";
  const WholeFile kPrinted = ReadWholeFile(std::fopen(log.c_str(), "rb"));
  return "it ended with wait status " + std::to_string(status) + ": " +
         (kPrinted.Read() ? kPrinted.text
                          : kPrinted.Failure("what it printed"));
}

}  // namespace

SharedLibraryLoad LoadSharedLibrary(const std::string& file) {
  SharedLibraryLoad load;
  load.handle = dlopen(file.c_str(), RTLD_LAZY | RTLD_GLOBAL);
  if (load.handle == nullptr) load.error = dlerror();
  return load;
}

void* SharedLibrarySymbol(void* handle, const std::string& name) {
  return dlsym(handle, name.c_str());
}

void* GlobalSymbol(const std::string& name) {
  return dlsym(RTLD_DEFAULT, name.c_str());
}

std::string BuildCSharedLibrary(std::string_view c_source,
                                const std::string& path_without_extension,
                                const std::string& compiler) {
  const std::string kSource = path_without_extension + ".c";
  const std::string kLog = path_without_extension + ".log";
  errno = 0;
  std::ofstream source(kSource);
  source << c_source;
  source.close();
  if (source.fail()) {
    return "cannot write " + kSource + ": " +
           std::generic_category().message(errno);
  }
  const std::string kFailure = FailureToRun(
      {compiler, "-shared", "-fPIC", "-o",
       ForeignCodeSharedLibraryFileName(path_without_extension), kSource},
      kLog);
  if (kFailure.empty()) return "";
  return "'" + compiler + "' did not build a shared library: " + kFailure;
}

SharedLibraryLoad BuildAndLoadCSharedLibrary(
    std::string_view c_source, const std::filesystem::path& work_dir,
    const std::string& compiler, const std::vector<std::string>& names) {
  std::error_code ec;
  SharedLibraryLoad load;
  std::filesystem::create_directories(work_dir, ec);
  if (ec) {
    load.error =
        "cannot make folder " + work_dir.string() + ": " + ec.message();
    return load;
  }
  const std::string kPath = (work_dir / "generated").string();
  load.error = BuildCSharedLibrary(c_source, kPath, compiler);
  if (load.error.empty())
    load = LoadSharedLibrary(ForeignCodeSharedLibraryFileName(kPath));
  for (const std::string& name : names) {
    if (!load.error.empty()) break;
    load.symbols.push_back(SharedLibrarySymbol(load.handle, name));
    if (load.symbols.back() == nullptr) {
      load.handle = nullptr;
      load.error = "the library built defines no " + name;
    }
  }
  std::filesystem::remove_all(work_dir, ec);
  if (ec) {
    load.handle = nullptr;
    if (!load.error.empty()) load.error += "; ";
    load.error +=
        "cannot remove folder " + work_dir.string() + ": " + ec.message();
  }
  return load;
}

}  // namespace delta
