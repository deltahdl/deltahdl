#include <gtest/gtest.h>

#include <map>
#include <string>
#include <vector>

#include "helpers_dpi_c_binding.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

char ReturnByte() { return -100; }
short ReturnShortint() { return -30000; }
int ReturnInt() { return 70000; }
long long ReturnLongint() { return 5000000000LL; }
double ReturnReal() { return 2.5; }
float ReturnShortreal() { return 0.75F; }
int result_cell = 0;
void* ReturnChandle() { return &result_cell; }
unsigned char ReturnBit() { return 1; }
unsigned char ReturnLogic() { return 3; }
int void_calls = 0;
void ReturnNothing() { ++void_calls; }
int ReturnFromTask() {
  ++void_calls;
  return 0;
}

TEST(DpiCFunctionResult, EachResultComesBackAsItsDeclaredType) {
  const std::map<std::string, DataTypeKind> kResults = {
      {"return_byte", DataTypeKind::kByte},
      {"return_shortint", DataTypeKind::kShortint},
      {"return_int", DataTypeKind::kInt},
      {"return_longint", DataTypeKind::kLongint},
      {"return_real", DataTypeKind::kReal},
      {"return_shortreal", DataTypeKind::kShortreal},
      {"return_chandle", DataTypeKind::kChandle},
      {"return_bit", DataTypeKind::kBit},
      {"return_logic", DataTypeKind::kLogic},
      {"return_nothing", DataTypeKind::kVoid}};
  DpiCBinding b;
  for (const auto& [kName, kResult] : kResults) {
    b.dpi.RegisterImport(CImport(kName, kResult, {}));
  }
  DpiRtFunction task = CImport("return_from_task", DataTypeKind::kVoid, {});
  task.is_task = true;
  b.dpi.RegisterImport(task);
  b.Bind({{"return_byte", reinterpret_cast<void*>(&ReturnByte)},
          {"return_shortint", reinterpret_cast<void*>(&ReturnShortint)},
          {"return_int", reinterpret_cast<void*>(&ReturnInt)},
          {"return_longint", reinterpret_cast<void*>(&ReturnLongint)},
          {"return_real", reinterpret_cast<void*>(&ReturnReal)},
          {"return_shortreal", reinterpret_cast<void*>(&ReturnShortreal)},
          {"return_chandle", reinterpret_cast<void*>(&ReturnChandle)},
          {"return_bit", reinterpret_cast<void*>(&ReturnBit)},
          {"return_logic", reinterpret_cast<void*>(&ReturnLogic)},
          {"return_nothing", reinterpret_cast<void*>(&ReturnNothing)},
          {"return_from_task", reinterpret_cast<void*>(&ReturnFromTask)}},
         "annex_h_08_09_results");
  ASSERT_TRUE(b.diag.Diagnostics().empty());
  std::vector<DpiArgValue> none;
  const DpiArgValue kByte = b.Call("return_byte", none);
  EXPECT_EQ(kByte.type, DataTypeKind::kByte);
  EXPECT_EQ(kByte.AsInt(), -100);
  EXPECT_EQ(b.Call("return_shortint", none).AsInt(), -30000);
  EXPECT_EQ(b.Call("return_int", none).AsInt(), 70000);
  EXPECT_EQ(b.Call("return_longint", none).AsLongint(), 5000000000LL);
  EXPECT_DOUBLE_EQ(b.Call("return_real", none).AsReal(), 2.5);
  const DpiArgValue kShortreal = b.Call("return_shortreal", none);
  EXPECT_EQ(kShortreal.type, DataTypeKind::kShortreal);
  EXPECT_DOUBLE_EQ(kShortreal.AsReal(), 0.75);
  EXPECT_EQ(b.Call("return_chandle", none).AsChandle(), &result_cell);
  EXPECT_EQ(b.Call("return_bit", none).AsBit(), 1);
  EXPECT_EQ(b.Call("return_logic", none).AsLogic(), 3);
  b.Call("return_nothing", none);
  b.Call("return_from_task", none);
  EXPECT_EQ(void_calls, 2);
}

}  // namespace
