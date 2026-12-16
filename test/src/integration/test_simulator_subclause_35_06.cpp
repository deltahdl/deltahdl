#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "helpers_dpi_c_binding.h"

using namespace delta;

namespace {

int Combine(int a, int b) { return a * 1000 + b; }

int32_t CombineResult(const char* decl_tail, const char* body) {
  return IntVariableAfterRun(
      std::string("module top;\n"
                  "  import \"DPI-C\" function int c_combine("
                  "input int a, input int b") +
          decl_tail +
          ");\n"
          "  int v = 3;\n"
          "  int r;\n" +
          body + "endmodule\n",
      {{"c_combine", reinterpret_cast<void*>(&Combine)}},
      "subclause_35_06_calls", "r");
}

TEST(DpiImportCallInADesign, AnOmittedDefaultedArgumentReachesTheImport) {
  EXPECT_EQ(CombineResult(" = 99", "  initial r = c_combine(4);\n"), 4099);
}

TEST(DpiImportCallInADesign, NamedArgumentsBindOutOfOrder) {
  EXPECT_EQ(CombineResult("", "  initial r = c_combine(.b(2), .a(7));\n"),
            7002);
}

TEST(DpiImportCallInADesign, ANamedCallMayOmitADefaultedArgument) {
  EXPECT_EQ(CombineResult(" = 99", "  initial r = c_combine(.a(5));\n"), 5099);
}

TEST(DpiImportCallInADesign, AnImportServesInAContinuousAssignment) {
  EXPECT_EQ(CombineResult("",
                          "  wire integer w;\n"
                          "  assign w = c_combine(v, 1);\n"
                          "  initial #1 r = w;\n"),
            3001);
}

TEST(DpiImportCallInADesign, TwoCallsServeAsOperandsOfOneExpression) {
  EXPECT_EQ(
      CombineResult("", "  initial r = c_combine(1, 2) + c_combine(v, 4);\n"),
      4006);
}

int32_t CombineThroughAnInstance(const std::string& keyword) {
  return IntVariableAfterRun(
      keyword +
          " holder;\n"
          "  import \"DPI-C\" function int c_combine(input int a, "
          "input int b);\n"
          "end" +
          keyword +
          "\n"
          "module top;\n"
          "  holder u();\n"
          "  int r;\n"
          "  initial r = u.c_combine(6, 7);\n"
          "endmodule\n",
      {{"c_combine", reinterpret_cast<void*>(&Combine)}},
      "subclause_35_06_hierarchical_" + keyword, "r");
}

TEST(DpiImportCallInADesign, AnInterfaceInstancesImportIsCalledThroughItsName) {
  EXPECT_EQ(CombineThroughAnInstance("interface"), 6007);
}

TEST(DpiImportCallInADesign, AModuleInstancesImportIsCalledThroughItsName) {
  EXPECT_EQ(CombineThroughAnInstance("module"), 6007);
}

int GiveSum(int a, int b, int* sum) {
  *sum = a + b;
  return 0;
}

void ExpectTaskEnabledThroughAnInstance(const std::string& keyword) {
  EXPECT_EQ(IntVariableAfterRun(
                keyword +
                    " holder;\n"
                    "  import \"DPI-C\" task c_sum(input int a, input int b, "
                    "output int sum);\n"
                    "end" +
                    keyword +
                    "\n"
                    "module top;\n"
                    "  holder u();\n"
                    "  int r;\n"
                    "  initial u.c_sum(6, 7, r);\n"
                    "endmodule\n",
                {{"c_sum", reinterpret_cast<void*>(&GiveSum)}},
                "subclause_35_06_enabled_" + keyword, "r"),
            13);
}

TEST(DpiImportCallInADesign, AnInterfaceInstancesTaskIsEnabledThroughItsName) {
  ExpectTaskEnabledThroughAnInstance("interface");
}

TEST(DpiImportCallInADesign, AModuleInstancesTaskIsEnabledThroughItsName) {
  ExpectTaskEnabledThroughAnInstance("module");
}

}  // namespace
