#include <dlfcn.h>
#include <gtest/gtest.h>
#include <spawn.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdio>

namespace {

TEST(OutsideUseProof, OpensAFileStartsAProgramLoadsALibraryAndOpensASocket) {
  std::FILE* file = std::fopen("outside_use_proof.txt", "w");
  ASSERT_NE(file, nullptr);
  EXPECT_GE(std::fputs("proof\n", file), 0);
  EXPECT_EQ(std::fclose(file), 0);
  EXPECT_EQ(std::remove("outside_use_proof.txt"), 0);

  pid_t child = 0;
  char program[] = "/bin/true";
  char* argv[] = {program, nullptr};
  char* envp[] = {nullptr};
  ASSERT_EQ(posix_spawn(&child, program, nullptr, nullptr, argv, envp), 0);
  int status = 0;
  ASSERT_EQ(waitpid(child, &status, 0), child);
  EXPECT_EQ(status, 0);

  void* library = dlopen(DELTAHDL_OUTSIDE_USE_PROOF_LIBRARY, RTLD_NOW);
  ASSERT_NE(library, nullptr);
  using Answer = int (*)();
  auto answer =
      reinterpret_cast<Answer>(dlsym(library, "OutsideUseProofLibraryAnswer"));
  ASSERT_NE(answer, nullptr);
  EXPECT_EQ(answer(), 42);
  EXPECT_EQ(dlclose(library), 0);

  const int kSocket = socket(AF_UNIX, SOCK_STREAM, 0);
  ASSERT_GE(kSocket, 0);
  EXPECT_EQ(close(kSocket), 0);
}

}  // namespace
