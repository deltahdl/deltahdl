#pragma once

#include <gtest/gtest.h>

#include <cerrno>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <ios>
#include <string>

#include "common/whole_file.h"

inline void SeedFile(const std::string& path, const std::string& content) {
  std::ofstream ofs(path, std::ios::binary);
  EXPECT_TRUE(ofs.is_open())
      << "cannot open " << path << " to write: " << std::strerror(errno);
  if (!ofs.is_open()) return;
  ofs << content;
  ofs.close();
  EXPECT_TRUE(ofs.good()) << "cannot write " << path << ": "
                          << std::strerror(errno);
}

inline std::string SlurpFile(const std::string& path) {
  delta::WholeFile file = delta::ReadWholeFile(std::fopen(path.c_str(), "rb"));
  EXPECT_TRUE(file.Read()) << file.Failure(path);
  return file.text;
}
