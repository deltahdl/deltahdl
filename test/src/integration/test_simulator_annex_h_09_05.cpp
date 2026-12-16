#include <gtest/gtest.h>

#include <cstdarg>
#include <string>
#include <vector>

#include "fixture_vpi_run.h"
#include "helpers_captured_output.h"
#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_scope_names.h"
#include "simulator/sim_context.h"
#include "simulator/vpi_user.h"

using namespace delta;

namespace {

class VpiFromADesignsImport : public VpiDesignRun {
 protected:
  void RunImport(const std::string& qualifier, int (*body)()) {
    std::string src = "module t;\n  import \"DPI-C\" ";
    src += qualifier;
    src += " function int from_c();\n  int r;\n  initial r = from_c();\n";
    src += "endmodule\n";
    RunDesignWithC(src, f_, {{"from_c", CAddress(body)}}, "annex_h_09_05");
  }
};

int CountTopModules() {
  int tops = 0;
  vpiHandle it = vpi_iterate(vpiModule, nullptr);
  while (it != nullptr && vpi_scan(it) != nullptr) ++tops;
  return tops;
}

int AskForTheCallSite() {
  vpiHandle call_site = vpi_handle(vpiSysTfCall, nullptr);
  s_vpi_error_info info = {};
  const PLI_INT32 kLevel = vpi_chk_error(&info);
  SeeInC({call_site == nullptr, kLevel != 0});
  return 0;
}

PLI_INT32 AskForTheCallSiteInACalltf(PLI_BYTE8*) {
  vpiHandle call_site = vpi_handle(vpiSysTfCall, nullptr);
  const PLI_INT32 kLevel = vpi_chk_error(nullptr);
  SeeInC({call_site == nullptr, kLevel != 0});
  return 0;
}

PLI_BYTE8* LateTaskName() {
  static PLI_BYTE8 name[] = "$late_task";
  return name;
}

int RegisterASystemTask() {
  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = LateTaskName();
  data.calltf = &AskForTheCallSiteInACalltf;
  vpiHandle registered = vpi_register_systf(&data);
  const PLI_INT32 kLevel = vpi_chk_error(nullptr);
  SeeInC({registered == nullptr, kLevel != 0});
  return 0;
}

PLI_INT32 NoteTheDelay(p_cb_data) {
  SeeInC({7});
  return 0;
}

int RegisterADelayCallback() {
  static s_vpi_time after;
  after.type = vpiSimTime;
  after.low = 1;
  s_cb_data data = {};
  data.reason = cbAfterDelay;
  data.cb_rtn = &NoteTheDelay;
  data.time = &after;
  SeeInC({vpi_register_cb(&data) != nullptr});
  return 0;
}

TEST_F(VpiFromADesignsImport, AContextImportIteratesTheTopModules) {
  RunImport("context", &CountTopModules);
  EXPECT_EQ(DesignValue(f_, "r"), 1u);
}

TEST_F(VpiFromADesignsImport, DISABLED_AskingForTheCallSiteIsAnError) {
  RunImport("context", &AskForTheCallSite);
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1, 1}));
}

TEST_F(VpiFromADesignsImport, ASystemTaskIsNotRegisteredFromAnImport) {
  RunImport("context", &RegisterASystemTask);
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1, 1}));
}

TEST_F(VpiFromADesignsImport, ADelayCallbackIsRegisteredFromAContextImport) {
  RunImport("context", &RegisterADelayCallback);
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1, 7}));
}

int AddTwoToTheVariable() {
  std::string path = "t.v";
  vpiHandle variable = vpi_handle_by_name(path.data(), nullptr);
  s_vpi_value value = {};
  value.format = vpiIntVal;
  vpi_get_value(variable, &value);
  const int kRead = value.value.integer;
  value.value.integer = kRead + 2;
  vpi_put_value(variable, &value, nullptr, vpiNoDelay);
  return kRead;
}

TEST_F(VpiFromADesignsImport, AContextImportReadsAndWritesAVariable) {
  RunDesignWithC(
      "module t;\n"
      "  import \"DPI-C\" context function int from_c();\n"
      "  int v, r;\n"
      "  initial begin\n"
      "    v = 40;\n"
      "    r = from_c();\n"
      "  end\n"
      "endmodule\n",
      f_, {{"from_c", CAddress(&AddTwoToTheVariable)}}, "annex_h_09_05_values");
  EXPECT_EQ(DesignValue(f_, "r"), 40u);
  EXPECT_EQ(DesignValue(f_, "v"), 42u);
}

int PrintThroughV(const char* format, ...) {
  va_list args = {};
  va_start(args, format);
  std::string text = format;
  const int kWritten = vpi_vprintf(text.data(), args);
  va_end(args);
  return kWritten;
}

int PrintToChannelThroughV(PLI_UINT32 channel, const char* format, ...) {
  va_list args = {};
  va_start(args, format);
  std::string text = format;
  const int kWritten = vpi_mcd_vprintf(channel, text.data(), args);
  va_end(args);
  return kWritten;
}

int PrintAndFlush() {
  std::string format = "a%d";
  const int kPrinted = vpi_printf(format.data(), 5);
  const int kListed = PrintThroughV("b%d;", 12);
  SeeInC({kPrinted, kListed, vpi_flush()});
  return 0;
}

int UseAChannel() {
  std::string path = ::testing::TempDir();
  path += "annex_h_09_05_channel.txt";
  const PLI_UINT32 kChannel = vpi_mcd_open(path.data());
  const char* name = vpi_mcd_name(kChannel);
  std::string format = "c%d";
  SeeInC({kChannel != 0, name != nullptr && path == name,
          vpi_mcd_printf(kChannel, format.data(), 34),
          PrintToChannelThroughV(kChannel, "d%d", 567), vpi_mcd_flush(kChannel),
          vpi_mcd_close(kChannel)});
  return 0;
}

int ReadTheVlogInfo() {
  s_vpi_vlog_info info = {};
  SeeInC({vpi_get_vlog_info(&info), info.product != nullptr,
          info.version != nullptr});
  return 0;
}

TEST_F(VpiFromADesignsImport, ANoncontextImportPrintsAndFlushes) {
  vpi_.ConnectOutputChannel(&f_.ctx.Log().Out());
  CaptureStdout();
  RunImport("", &PrintAndFlush);
  vpi_.ConnectOutputChannel(nullptr);
  const std::string kOut = GetCapturedStdout();
  EXPECT_EQ(SeenInC(), (std::vector<long long>{2, 4, 0}));
  EXPECT_NE(kOut.find("a5b12;"), std::string::npos);
}

TEST_F(VpiFromADesignsImport, ANoncontextImportUsesAChannel) {
  RunImport("", &UseAChannel);
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1, 1, 3, 4, 0, 0}));
}

TEST_F(VpiFromADesignsImport, ANoncontextImportReadsTheToolInformation) {
  RunImport("", &ReadTheVlogInfo);
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1, 1, 1}));
}

}  // namespace
