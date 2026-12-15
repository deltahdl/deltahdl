#include <gtest/gtest.h>

#include <ios>
#include <iostream>

#include "simulator/output_log.h"

using namespace delta;

namespace {

TEST(OutputLogStream, StaysGoodWhileStandardOutputIsWritten) {
  OutputLog log;
  testing::internal::CaptureStdout();
  log.Out() << "text" << 'c';
  log.Out().put('d');
  EXPECT_EQ(testing::internal::GetCapturedStdout(), "textcd");
  EXPECT_TRUE(log.Out().good());
}

TEST(OutputLogStream, FailsWithStandardOutput) {
  OutputLog text;
  OutputLog character;
  std::cout.setstate(std::ios::badbit);
  text.Out() << "text";
  character.Out().put('c');
  std::cout.clear();
  EXPECT_TRUE(text.Out().bad());
  EXPECT_TRUE(character.Out().bad());
}

}  // namespace
