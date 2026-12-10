#include <gtest/gtest.h>

#include <string>

#include "helpers_run_files.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

std::string fd_name;
std::string mcd_name;
bool unopened_named = true;

class NameOfAFopenedFile : public RunFilesRun {
 protected:
  static std::string NameOf(PLI_UINT32 cd) {
    const char* name = vpi_mcd_name(cd);
    return name == nullptr ? "" : name;
  }
  static PLI_INT32 NameBoth(PLI_BYTE8*) {
    fd_name = NameOf(DescriptorIn("top.fd"));
    mcd_name = NameOf(DescriptorIn("top.mcd"));
    return 0;
  }
  static PLI_INT32 NameUnopened(PLI_BYTE8*) {
    unopened_named = vpi_mcd_name(PLI_UINT32{1} << 20U) != nullptr;
    return 0;
  }
};

TEST_F(NameOfAFopenedFile, BothFormsAreNamed) {
  RegisterTask("$name_both", &NameBoth);
  Run("module top; integer fd, mcd;\n"
      "  initial begin\n"
      "    fd = $fopen(\"named_fd.txt\", \"w\");\n"
      "    mcd = $fopen(\"named_mcd.txt\");\n"
      "    $name_both;\n"
      "  end\n"
      "endmodule\n");
  EXPECT_EQ(fd_name, "named_fd.txt");
  EXPECT_EQ(mcd_name, "named_mcd.txt");
}

TEST_F(NameOfAFopenedFile, AChannelWithNoFileIsNamedNothing) {
  RegisterTask("$name_unopened", &NameUnopened);
  Run("module top; initial $name_unopened; endmodule\n");
  EXPECT_FALSE(unopened_named);
}

}  // namespace
}  // namespace delta
