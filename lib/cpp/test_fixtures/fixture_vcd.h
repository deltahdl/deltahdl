#pragma once

#include <stdlib.h>
#include <unistd.h>

#include <cstdio>
#include <fstream>
#include <memory>
#include <ostream>
#include <sstream>
#include <string>

#include "common/arena.h"
#include "fixture_scratch_dir.h"
#include "gtest/gtest.h"

using namespace delta;

class VcdTestBase : public ::testing::Test {
 protected:
  void SetUp() override {
    char tmpl[] = "/tmp/test_vcd_XXXXXX";
    int fd = mkstemp(tmpl);
    close(fd);
    tmp_path_ = tmpl;
  }

  void TearDown() override { std::remove(tmp_path_.c_str()); }

  std::unique_ptr<std::ostream> OpenVcd() const {
    return std::make_unique<std::ofstream>(tmp_path_);
  }

  std::string ReadVcd() {
    std::ifstream ifs(tmp_path_);
    std::ostringstream ss;
    ss << ifs.rdbuf();
    return ss.str();
  }

  ScratchWorkingDir working_dir_;
  std::string tmp_path_;
  Arena arena_;
};
