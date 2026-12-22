#include <gtest/gtest.h>

#include <cstdint>
#include <cstring>
#include <string>
#include <vector>

#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_c_object.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_type.h"
#include "simulator/dpi_runtime.h"

using namespace delta;

namespace {

TEST(DpiStringArguments, ImportInputStringDeliveredAsNullTerminatedCString) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_inspect";
  func.sv_name = "sv_inspect";
  func.return_type = DataTypeKind::kInt;
  func.args = {DpiArg{"s", DataTypeKind::kString, Direction::kInput}};
  func.arg_impl = [](std::vector<DpiArgValue>& args) -> DpiArgValue {
    const std::string& sv = args[0].AsString();
    const char* c = sv.c_str();
    EXPECT_EQ(std::strlen(c), sv.size());
    EXPECT_EQ(c[sv.size()], '\0');
    EXPECT_EQ(std::memcmp(c, "world", 5), 0);
    return DpiArgValue::FromInt(static_cast<int32_t>(std::strlen(c)));
  };
  rt.RegisterImport(func);

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromString("world")};
  auto result = rt.CallImportWithArgs("sv_inspect", actuals);
  EXPECT_EQ(result.AsInt(), 5);
}

TEST(DpiStringArguments, ImportEmptyStringDeliveredAsNullTerminatedCString) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_empty";
  func.sv_name = "sv_empty";
  func.return_type = DataTypeKind::kInt;
  func.args = {DpiArg{"s", DataTypeKind::kString, Direction::kInput}};
  func.arg_impl = [](std::vector<DpiArgValue>& args) -> DpiArgValue {
    const char* c = args[0].AsString().c_str();
    EXPECT_EQ(c[0], '\0');
    EXPECT_EQ(std::strlen(c), 0u);
    return DpiArgValue::FromInt(static_cast<int32_t>(std::strlen(c)));
  };
  rt.RegisterImport(func);

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromString("")};
  auto result = rt.CallImportWithArgs("sv_empty", actuals);
  EXPECT_EQ(result.AsInt(), 0);
}

TEST(DpiStringArguments, ImportInputStringPointerWriteNotPropagated) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_clobber";
  func.sv_name = "sv_clobber";
  func.return_type = DataTypeKind::kVoid;
  func.args = {DpiArg{"s", DataTypeKind::kString, Direction::kInput}};
  func.arg_impl = [](std::vector<DpiArgValue>& args) -> DpiArgValue {
    args[0] = DpiArgValue::FromString("rewritten");
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(func);

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromString("original")};
  rt.CallImportWithArgs("sv_clobber", actuals);
  EXPECT_EQ(actuals[0].AsString(), "original");
}

TEST(DpiStringArguments, ImportOutputStringWrittenBackToActual) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_produce";
  func.sv_name = "sv_produce";
  func.return_type = DataTypeKind::kVoid;
  func.args = {DpiArg{"s", DataTypeKind::kString, Direction::kOutput}};
  func.arg_impl = [](std::vector<DpiArgValue>& args) -> DpiArgValue {
    EXPECT_TRUE(args[0].AsString().empty());
    args[0] = DpiArgValue::FromString("produced");
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(func);

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromString("seed-ignored")};
  rt.CallImportWithArgs("sv_produce", actuals);
  EXPECT_EQ(actuals[0].AsString(), "produced");
}

TEST(DpiStringArguments, ImportInoutStringContentsCopiedBack) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_revise";
  func.sv_name = "sv_revise";
  func.return_type = DataTypeKind::kVoid;
  func.args = {DpiArg{"s", DataTypeKind::kString, Direction::kInout}};
  func.arg_impl = [](std::vector<DpiArgValue>& args) -> DpiArgValue {
    EXPECT_EQ(args[0].AsString(), "before");
    args[0] = DpiArgValue::FromString("after");
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(func);

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromString("before")};
  rt.CallImportWithArgs("sv_revise", actuals);
  EXPECT_EQ(actuals[0].AsString(), "after");
}

TEST(DpiStringArguments,
     ImportInoutStringRoundTripsUnchangedWhenForeignLeavesItAlone) {
  DpiRuntime rt;
  DpiRtFunction func;
  func.c_name = "c_peek_inout";
  func.sv_name = "sv_peek_inout";
  func.return_type = DataTypeKind::kVoid;
  func.args = {DpiArg{"s", DataTypeKind::kString, Direction::kInout}};
  func.arg_impl = [](std::vector<DpiArgValue>& args) -> DpiArgValue {
    const std::string& sv = args[0].AsString();
    const char* c = sv.c_str();
    EXPECT_EQ(std::strlen(c), sv.size());
    EXPECT_EQ(c[sv.size()], '\0');
    EXPECT_EQ(std::memcmp(c, "keep-me", 7), 0);
    return DpiArgValue::FromInt(0);
  };
  rt.RegisterImport(func);

  std::vector<DpiArgValue> actuals = {DpiArgValue::FromString("keep-me")};
  rt.CallImportWithArgs("sv_peek_inout", actuals);
  EXPECT_EQ(actuals[0].AsString(), "keep-me");
}

DpiArg StringFormal(Direction direction) {
  DpiArg formal;
  formal.name = "s";
  formal.type = DataTypeKind::kString;
  formal.direction = direction;
  return formal;
}

TEST(DpiStringArgumentRules, TheDirectionAppliesToThePointer) {
  EXPECT_EQ(DpiCTypeOfFormal(StringFormal(Direction::kInput), false),
            "const char*");
  EXPECT_EQ(DpiCTypeOfFormal(StringFormal(Direction::kOutput), false),
            "const char**");
  EXPECT_EQ(DpiCTypeOfFormal(StringFormal(Direction::kInout), false),
            "const char**");
}

TEST(DpiStringArguments, AnInoutStringIsReadFromTheAddressCLeaves) {
  std::vector<DpiArgValue> args = {DpiArgValue::FromString("before"),
                                   DpiArgValue::FromString("kept")};
  CallInC({CFormal("s", DataTypeKind::kString, Direction::kInout),
           CFormal("k", DataTypeKind::kString, Direction::kInout)},
          args, [](void (*)(), void** objects, void*) {
            auto* text = static_cast<const char**>(objects[0]);
            EXPECT_STREQ(*text, "before");
            *text = "after";
            EXPECT_STREQ(*static_cast<const char**>(objects[1]), "kept");
          });
  EXPECT_EQ(args[0].AsString(), "after");
  EXPECT_EQ(args[1].AsString(), "kept");
}

TEST(DpiStringArguments, AnInputStringsNewAddressDoesNotReachTheActual) {
  std::vector<DpiArgValue> args = {DpiArgValue::FromString("original")};
  CallInC({CFormal("s", DataTypeKind::kString, Direction::kInput)}, args,
          [](void (*)(), void** objects, void*) {
            auto* text = static_cast<const char**>(objects[0]);
            EXPECT_STREQ(*text, "original");
            *text = "rewritten";
          });
  EXPECT_EQ(args[0].AsString(), "original");
}

TEST(DpiStringArguments, AnOutputStringIsReadFromTheAddressCWrites) {
  std::vector<DpiArgValue> args = {DpiArgValue::FromString("")};
  CallInC({CFormal("s", DataTypeKind::kString, Direction::kOutput)}, args,
          [](void (*)(), void** objects, void*) {
            *static_cast<const char**>(objects[0]) = "written";
          });
  EXPECT_EQ(args[0].AsString(), "written");
}

}  // namespace
