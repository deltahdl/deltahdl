#include <gtest/gtest.h>

#include <format>
#include <string>

#include "common/arena.h"
#include "common/source_mgr.h"
#include "fixture_diagnosed.h"
#include "fixture_scratch_dir.h"
#include "helpers_temp_file.h"
#include "simulator/scheduler.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiVlogInfoSim : public ::testing::Test {
 protected:
  SourceManager mgr_;
  Arena arena_;
  Scheduler scheduler_{arena_};
  GuardedDiagEngine diag_{mgr_};
  SimContext sim_ctx_{scheduler_, arena_, diag_};
  VpiContext vpi_ctx_;
  VpiContextInstallation installed_{vpi_ctx_};
};

TEST_F(VpiVlogInfoSim, AnOptionsFileIsReportedAsAnArrayOfItsParsedContents) {
  std::string options = "/tmp/deltahdl_3817_options.f";
  SeedFile(options, "--top dut  # the rest of this line is a comment\n-Wall\n");

  vpi_ctx_.SetInvocationArguments("deltahdl", {"-f", options, "-o", "a"});

  s_vpi_vlog_info info = {};
  ASSERT_EQ(vpi_get_vlog_info(&info), 1);

  ASSERT_EQ(info.argc, 5);
  EXPECT_STREQ(info.argv[0], "deltahdl");
  EXPECT_STREQ(info.argv[1], "-f");
  EXPECT_STREQ(info.argv[3], "-o");
  EXPECT_STREQ(info.argv[4], "a");

  const char* const* file = reinterpret_cast<const char* const*>(info.argv[2]);
  ASSERT_NE(file, nullptr);
  EXPECT_STREQ(file[0], options.c_str());
  EXPECT_STREQ(file[1], "--top");
  EXPECT_STREQ(file[2], "dut");
  EXPECT_STREQ(file[3], "-Wall");
  EXPECT_EQ(file[4], nullptr);
}

TEST_F(VpiVlogInfoSim, AnOptionsFileThatNamesAnotherNestsTheSameWay) {
  std::string inner = "/tmp/deltahdl_3817_inner.f";
  std::string outer = "/tmp/deltahdl_3817_outer.f";
  SeedFile(inner, "-Werror\n");
  SeedFile(outer, "-f " + inner + "\n");

  vpi_ctx_.SetInvocationArguments("deltahdl", {"-f", outer});

  s_vpi_vlog_info info = {};
  ASSERT_EQ(vpi_get_vlog_info(&info), 1);
  ASSERT_EQ(info.argc, 3);

  const char* const* outer_argv =
      reinterpret_cast<const char* const*>(info.argv[2]);
  ASSERT_NE(outer_argv, nullptr);
  EXPECT_STREQ(outer_argv[0], outer.c_str());
  EXPECT_STREQ(outer_argv[1], "-f");

  const char* const* inner_argv =
      reinterpret_cast<const char* const*>(outer_argv[2]);
  ASSERT_NE(inner_argv, nullptr);
  EXPECT_STREQ(inner_argv[0], inner.c_str());
  EXPECT_STREQ(inner_argv[1], "-Werror");
  EXPECT_EQ(inner_argv[2], nullptr);
  EXPECT_EQ(outer_argv[3], nullptr);
}

TEST_F(VpiVlogInfoSim, AnOptionsFileThatDoesNotOpenIsAFailure) {
  const ScratchDir kTmp;
  vpi_ctx_.SetInvocationArguments("deltahdl",
                                  {"-f", (kTmp.dir / "absent.f").string()});

  s_vpi_vlog_info info = {};
  EXPECT_EQ(vpi_get_vlog_info(&info), 0);
  EXPECT_EQ(info.argv, nullptr);
}

TEST_F(VpiVlogInfoSim, AnOptionsFileThatCannotBeReadIsAFailure) {
  const ScratchDir kTmp;
  vpi_ctx_.SetInvocationArguments("deltahdl", {"-f", kTmp.dir.string()});

  s_vpi_vlog_info info = {};
  EXPECT_EQ(vpi_get_vlog_info(&info), 0);
}

TEST_F(VpiVlogInfoSim, ANestedOptionsFileThatDoesNotOpenIsAFailure) {
  ScratchDir tmp;
  const std::string kOuter =
      tmp.Write("outer.f", "-f " + (tmp.dir / "absent.f").string() + "\n")
          .string();
  vpi_ctx_.SetInvocationArguments("deltahdl", {"-f", kOuter});

  s_vpi_vlog_info info = {};
  EXPECT_EQ(vpi_get_vlog_info(&info), 0);
}

std::string FirstOfNestedOptionsFiles(ScratchDir& tmp, int files) {
  std::string named = tmp.Write("last.f", "-Wall\n").string();
  for (int i = 1; i < files; ++i) {
    named =
        tmp.Write(std::format("outer_{}.f", i), std::format("-f {}\n", named))
            .string();
  }
  return named;
}

TEST_F(VpiVlogInfoSim, SixteenNestedOptionsFilesAreEachAnArray) {
  ScratchDir tmp;
  vpi_ctx_.SetInvocationArguments("deltahdl",
                                  {"-f", FirstOfNestedOptionsFiles(tmp, 16)});

  s_vpi_vlog_info info = {};
  ASSERT_EQ(vpi_get_vlog_info(&info), 1);
  const char* const* file = reinterpret_cast<const char* const*>(info.argv[2]);
  for (int i = 1; i < 16; ++i) {
    ASSERT_STREQ(file[1], "-f");
    file = reinterpret_cast<const char* const*>(file[2]);
  }
  EXPECT_STREQ(file[0], (tmp.dir / "last.f").c_str());
  EXPECT_STREQ(file[1], "-Wall");
  EXPECT_EQ(file[2], nullptr);
}

TEST_F(VpiVlogInfoSim, AnOptionsFileThatNamesItselfIsAFailure) {
  ScratchDir tmp;
  const std::string kLoop = (tmp.dir / "loop.f").string();
  tmp.Write("loop.f", "-f " + kLoop + "\n");
  vpi_ctx_.SetInvocationArguments("deltahdl", {"-f", kLoop});

  s_vpi_vlog_info info = {};
  EXPECT_EQ(vpi_get_vlog_info(&info), 0);
  EXPECT_EQ(info.argc, 0);
  EXPECT_EQ(info.argv, nullptr);
}

TEST_F(VpiVlogInfoSim, AnOptionsFileFlagWrittenLastInAFileIsAPlainOption) {
  ScratchDir tmp;
  const std::string kOptions = tmp.Write("last.f", "-Wall\n-f\n").string();
  vpi_ctx_.SetInvocationArguments("deltahdl", {"-f", kOptions, "-f"});

  s_vpi_vlog_info info = {};
  ASSERT_EQ(vpi_get_vlog_info(&info), 1);
  ASSERT_EQ(info.argc, 4);
  EXPECT_STREQ(info.argv[1], "-f");
  EXPECT_STREQ(info.argv[3], "-f");

  const char* const* file = reinterpret_cast<const char* const*>(info.argv[2]);
  ASSERT_NE(file, nullptr);
  EXPECT_STREQ(file[0], kOptions.c_str());
  EXPECT_STREQ(file[1], "-Wall");
  EXPECT_STREQ(file[2], "-f");
  EXPECT_EQ(file[3], nullptr);
}

}  // namespace
}  // namespace delta
