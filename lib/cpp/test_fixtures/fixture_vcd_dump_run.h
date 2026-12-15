#pragma once

#include <gtest/gtest.h>

#include <filesystem>
#include <iostream>
#include <sstream>
#include <streambuf>
#include <string>
#include <string_view>

#include "fixture_diagnosed.h"
#include "fixture_simulator.h"
#include "fixture_vcd.h"
#include "helpers_temp_file.h"
#include "helpers_vcd_mid_run_reader.h"
#include "simulator/sim_context.h"
#include "simulator/vcd_dump_state.h"
#include "simulator/vcd_writer.h"

using namespace delta;

struct VcdDumpRunOptions {
  std::string_view file = "dump.vcd";
  bool close_file = true;
  std::string* captured_stdout = nullptr;
};

class VcdDumpRunTestBase : public VcdTestBase {
 protected:
  bool RunDesign(SimFixture& f, const std::string& src,
                 const VcdDumpRunOptions& opts = {}) {
    if (opts.captured_stdout != nullptr) opts.captured_stdout->clear();
    auto* design = ElaborateSrc(src, f);
    EXPECT_NE(design, nullptr) << NoDesignReport(f.diag, src);
    if (design == nullptr) return false;
    std::ostringstream captured;
    std::streambuf* old_buf = nullptr;
    if (opts.captured_stdout != nullptr) {
      old_buf = std::cout.rdbuf(captured.rdbuf());
    }
    LowerAndRun(design, f);
    if (old_buf != nullptr) std::cout.rdbuf(old_buf);
    if (opts.close_file) {
      f.ctx.CloseVcdDump();
    } else {
      FlushDumps(f);
    }
    if (opts.captured_stdout != nullptr) *opts.captured_stdout = captured.str();
    return true;
  }

  std::string RunVcdDump(SimFixture& f, const std::string& src,
                         const VcdDumpRunOptions& opts = {}) {
    return RunDesign(f, src, opts) ? DumpFile(opts.file) : "";
  }

  std::string RunVcdDump(const std::string& src,
                         const VcdDumpRunOptions& opts = {}) {
    SimFixture f;
    return RunVcdDump(f, src, opts);
  }

  static std::string DumpFile(std::string_view name) {
    std::string path(name);
    if (!std::filesystem::exists(path)) return "<no-such-file>";
    return SlurpFile(path);
  }

 private:
  static void FlushDumps(SimFixture& f) {
    if (VcdWriter* vcd = f.ctx.Vcd().GetVcdWriter()) vcd->Flush();
    if (VcdWriter* ports = f.ctx.Vcd().GetDumpportsWriter()) ports->Flush();
  }
};

class VcdMidRunReaderTestBase : public VcdDumpRunTestBase {
 protected:
  static std::string ReaderSnippet(const std::string& tag,
                                   const std::string& file = "dump.vcd") {
    return VcdFileReaderSnippet(tag, file);
  }

  std::string MidDump(const std::string& tag) const {
    return VcdMidRunSnapshot(run_output_, tag);
  }

  std::string run_output_;
};
