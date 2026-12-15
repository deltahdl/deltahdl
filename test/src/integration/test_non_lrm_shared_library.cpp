#include <gtest/gtest.h>
#include <signal.h>

#include <csignal>
#include <filesystem>
#include <string>

#include "fixture_scratch_dir.h"
#include "helpers_compiler_script.h"
#include "helpers_temp_file.h"
#include "simulator/shared_library.h"

using namespace delta;

namespace {

std::filesystem::path WorkDir(const std::string& name) {
  return std::filesystem::path(::testing::TempDir()) / name;
}

TEST(SharedLibraryBuild, BuiltSourceIsOpenedWithItsSymbolsMadeGlobal) {
  const std::filesystem::path kDir = WorkDir("shared_library_built");
  SharedLibraryLoad load = BuildAndLoadCSharedLibrary(
      "int deltahdl_shared_library_answer(void) { return 42; }\n", kDir, "cc");
  ASSERT_NE(load.handle, nullptr) << load.error;
  void* own =
      SharedLibrarySymbol(load.handle, "deltahdl_shared_library_answer");
  ASSERT_NE(own, nullptr);
  EXPECT_EQ(GlobalSymbol("deltahdl_shared_library_answer"), own);
  auto* answer = reinterpret_cast<int (*)()>(own);
  EXPECT_EQ(answer(), 42);
  EXPECT_FALSE(std::filesystem::exists(kDir));
}

TEST(SharedLibraryBuild, SourceTheCompilerRejectsReportsWhatItPrinted) {
  SharedLibraryLoad load = BuildAndLoadCSharedLibrary(
      "int deltahdl_shared_library_broken(void) { return }\n",
      WorkDir("shared_library_rejected"), "cc");
  EXPECT_EQ(load.handle, nullptr);
  EXPECT_NE(load.error.find("'cc' did not build a shared library: "),
            std::string::npos);
  EXPECT_NE(load.error.find("generated.c"), std::string::npos) << load.error;
}

TEST(SharedLibraryBuild, NamesAreLookedUpInTheOrderGiven) {
  const SharedLibraryLoad kLoad = BuildAndLoadCSharedLibrary(
      "int deltahdl_first(void) { return 1; }\n"
      "int deltahdl_second(void) { return 2; }\n",
      WorkDir("shared_library_names"), "cc",
      {"deltahdl_second", "deltahdl_first"});
  EXPECT_EQ(kLoad.error, "");
  ASSERT_EQ(kLoad.symbols.size(), 2U);
  EXPECT_EQ(reinterpret_cast<int (*)()>(kLoad.symbols[0])(), 2);
  EXPECT_EQ(reinterpret_cast<int (*)()>(kLoad.symbols[1])(), 1);
}

TEST(SharedLibraryBuild, TheFirstNameTheLibraryLacksIsReported) {
  const SharedLibraryLoad kLoad = BuildAndLoadCSharedLibrary(
      "int deltahdl_held(void) { return 1; }\n",
      WorkDir("shared_library_missing_name"), "cc",
      {"deltahdl_held", "deltahdl_lacked", "deltahdl_lacked_too"});
  EXPECT_EQ(kLoad.handle, nullptr);
  EXPECT_EQ(kLoad.error, "the library built defines no deltahdl_lacked");
}

TEST(SharedLibraryBuild, CompilerThatCannotBeRunIsReported) {
  SharedLibraryLoad load = BuildAndLoadCSharedLibrary(
      "int deltahdl_shared_library_unbuilt(void) { return 1; }\n",
      WorkDir("shared_library_no_compiler"), "deltahdl-no-such-compiler");
  EXPECT_EQ(load.handle, nullptr);
  EXPECT_EQ(load.error,
            "'deltahdl-no-such-compiler' did not build a shared library: it "
            "could not be run: No such file or directory");
}

constexpr const char* kUnbuilt =
    "int deltahdl_shared_library_unbuilt(void) { return 1; }\n";

TEST(SharedLibraryBuild, CompilerThatPrintsNothingStillGivesItsStatus) {
  ScratchDir tmp;
  const SharedLibraryLoad kLoad = BuildAndLoadCSharedLibrary(
      kUnbuilt, tmp.dir / "work", CompilerScript(tmp, "kill -9 $$\n"));
  EXPECT_EQ(kLoad.handle, nullptr);
  EXPECT_EQ(kLoad.error, "'" + (tmp.dir / "compiler.sh").string() +
                             "' did not build a shared library: it ended with "
                             "wait status 9: ");
}

TEST(SharedLibraryBuild, PrintedTextThatIsGoneIsReported) {
  ScratchDir tmp;
  const SharedLibraryLoad kLoad = BuildAndLoadCSharedLibrary(
      kUnbuilt, tmp.dir / "work",
      CompilerScript(tmp, "rm \"${5%.c}.log\"\nexit 1\n"));
  EXPECT_EQ(kLoad.handle, nullptr);
  EXPECT_EQ(kLoad.error,
            "'" + (tmp.dir / "compiler.sh").string() +
                "' did not build a shared library: it ended with wait status "
                "256: cannot open what it printed: No such file or directory");
}

TEST(SharedLibraryBuild, CompilerWhoseEndIsNotSeenIsReported) {
  ScratchDir tmp;
  const std::string kCompiler = CompilerScript(tmp, "exit 0\n");
  void (*handler)(int) = std::signal(SIGCHLD, SIG_IGN);
  const SharedLibraryLoad kLoad =
      BuildAndLoadCSharedLibrary(kUnbuilt, tmp.dir / "work", kCompiler);
  std::signal(SIGCHLD, handler);
  EXPECT_EQ(kLoad.handle, nullptr);
  EXPECT_EQ(kLoad.error, "'" + kCompiler +
                             "' did not build a shared library: it could not "
                             "be run: No child processes");
}

TEST(SharedLibraryBuild, SourceThatCannotBeWrittenIsReported) {
  const ScratchDir kTmp;
  const std::string kPath = (kTmp.dir / "absent/generated").string();
  EXPECT_EQ(BuildCSharedLibrary(kUnbuilt, kPath, "cc"),
            "cannot write " + kPath + ".c: No such file or directory");
}

TEST(SharedLibraryBuild, FolderThatCannotBeMadeIsReported) {
  ScratchDir tmp;
  const std::filesystem::path kDir = tmp.Write("file", "") / "work";
  const SharedLibraryLoad kLoad =
      BuildAndLoadCSharedLibrary(kUnbuilt, kDir, "cc");
  EXPECT_EQ(kLoad.handle, nullptr);
  EXPECT_EQ(kLoad.error,
            "cannot make folder " + kDir.string() + ": Not a directory");
}

TEST(SharedLibraryBuild, FolderThatCannotBeRemovedIsReported) {
  const ScratchDir kTmp;
  const std::filesystem::path kDir = kTmp.dir / "work" / ".";
  const std::string kLeft =
      "cannot remove folder " + kDir.string() + ": Invalid argument";
  const SharedLibraryLoad kBuilt =
      BuildAndLoadCSharedLibrary(kUnbuilt, kDir, "cc");
  EXPECT_EQ(kBuilt.handle, nullptr);
  EXPECT_EQ(kBuilt.error, kLeft);
  const SharedLibraryLoad kFailed =
      BuildAndLoadCSharedLibrary(kUnbuilt, kDir, "deltahdl-no-such-compiler");
  EXPECT_EQ(kFailed.handle, nullptr);
  EXPECT_EQ(kFailed.error,
            "'deltahdl-no-such-compiler' did not build a shared library: it "
            "could not be run: No such file or directory; " +
                kLeft);
}

TEST(SharedLibraryLoading, FileThatIsNoSharedLibraryCarriesTheLoadersAccount) {
  const std::filesystem::path kFile = WorkDir("shared_library_not_one.so");
  SeedFile(kFile.string(), "not object code\n");
  SharedLibraryLoad load = LoadSharedLibrary(kFile.string());
  EXPECT_EQ(load.handle, nullptr);
  EXPECT_NE(load.error.find("shared_library_not_one.so"), std::string::npos)
      << load.error;
}

TEST(SharedLibraryLoading, SymbolNoLibraryDefinesIsNotFound) {
  SharedLibraryLoad load = BuildAndLoadCSharedLibrary(
      "int deltahdl_shared_library_present(void) { return 3; }\n",
      WorkDir("shared_library_lookup"), "cc");
  ASSERT_NE(load.handle, nullptr) << load.error;
  EXPECT_EQ(SharedLibrarySymbol(load.handle, "deltahdl_shared_library_absent"),
            nullptr);
  EXPECT_EQ(GlobalSymbol("deltahdl_shared_library_absent"), nullptr);
}

}  // namespace
