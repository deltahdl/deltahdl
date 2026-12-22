#include <gtest/gtest.h>

#include <vector>

#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_c_object.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_call.h"

using namespace delta;

namespace {

struct Named {
  int number;
  const char* name;
};

DpiArg NamedFormal() {
  return StructFormal(
      "named", {CFormal("number", DataTypeKind::kInt, Direction::kInout),
                CFormal("name", DataTypeKind::kString, Direction::kInout)});
}

DpiArg NamesFormal() {
  return SizedFormal(CFormal("names", DataTypeKind::kString, Direction::kInout),
                     {{0, 1}});
}

DpiArgValue NamedValue(int number, const char* name) {
  return WholeValue(DataTypeKind::kStruct, {DpiArgValue::FromInt(number),
                                            DpiArgValue::FromString(name)});
}

DpiArgValue NamesValue(const char* first, const char* second) {
  return WholeValue(DataTypeKind::kString, {DpiArgValue::FromString(first),
                                            DpiArgValue::FromString(second)});
}

TEST(DpiStringMembers, AnImportSeesAndSetsTheAddressOfEachString) {
  std::vector<DpiArgValue> args = {NamedValue(3, "member"),
                                   NamesValue("zero", "one")};
  CallInC({NamedFormal(), NamesFormal()}, args,
          [](void (*)(), void** objects, void*) {
            auto* named = static_cast<Named*>(objects[0]);
            EXPECT_EQ(named->number, 3);
            EXPECT_STREQ(named->name, "member");
            named->name = "new member";
            auto* names = static_cast<const char**>(objects[1]);
            EXPECT_STREQ(names[0], "zero");
            EXPECT_STREQ(names[1], "one");
            names[1] = "new one";
          });
  ASSERT_EQ(args[0].elements.size(), 2U);
  EXPECT_EQ(args[0].elements[1].AsString(), "new member");
  ASSERT_EQ(args[1].elements.size(), 2U);
  EXPECT_EQ(args[1].elements[0].AsString(), "zero");
  EXPECT_EQ(args[1].elements[1].AsString(), "new one");
}

TEST(DpiStringMembers, AnExportReadsEachStringFromTheAddressCGives) {
  const Named kNamed = {4, "lent"};
  const DpiArgValue kStruct = DpiValueOfCObject(NamedFormal(), &kNamed);
  ASSERT_EQ(kStruct.elements.size(), 2U);
  EXPECT_EQ(kStruct.elements[1].AsString(), "lent");
  const char* const kNames[2] = {"left", "right"};
  const DpiArgValue kArray = DpiValueOfCObject(NamesFormal(), &kNames);
  ASSERT_EQ(kArray.elements.size(), 2U);
  EXPECT_EQ(kArray.elements[0].AsString(), "left");
  EXPECT_EQ(kArray.elements[1].AsString(), "right");
}

TEST(DpiStringMembers, AnExportLeavesCAValidAddressForEachString) {
  Named named = {0, nullptr};
  DpiStoreInCObject(NamedFormal(), NamedValue(5, "given"), &named);
  const char* names[2] = {nullptr, nullptr};
  DpiStoreInCObject(NamesFormal(), NamesValue("first", "second"), &names);
  EXPECT_EQ(named.number, 5);
  EXPECT_STREQ(named.name, "given");
  EXPECT_STREQ(names[0], "first");
  EXPECT_STREQ(names[1], "second");
}

}  // namespace
