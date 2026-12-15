#pragma once

#include <stdlib.h>
#include <unistd.h>

#include <cerrno>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <memory>
#include <ostream>
#include <string>

#include "common/arena.h"
#include "fixture_scratch_dir.h"
#include "gtest/gtest.h"
#include "helpers_temp_file.h"

using namespace delta;

class VcdTestBase : public ::testing::Test {
 protected:
  void SetUp() override {
    char tmpl[] = "/tmp/test_vcd_XXXXXX";
    int fd = mkstemp(tmpl);
    ASSERT_NE(fd, -1) << "cannot make a VCD file: " << std::strerror(errno);
    close(fd);
    tmp_path_ = tmpl;
  }

  void TearDown() override { std::remove(tmp_path_.c_str()); }

  std::unique_ptr<std::ostream> OpenVcd() const {
    return std::make_unique<std::ofstream>(tmp_path_);
  }

  std::string ReadVcd() { return SlurpFile(tmp_path_); }

  ScratchWorkingDir working_dir_;
  std::string tmp_path_;
  Arena arena_;
};
