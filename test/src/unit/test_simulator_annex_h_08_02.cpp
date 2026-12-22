#include <gtest/gtest.h>

#include <string_view>
#include <utility>
#include <vector>

#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_c_object.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_c_call.h"
#include "simulator/dpi_runtime.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

template <typename CType>
DpiArgValue ReadFromC(DataTypeKind type, CType object) {
  return DpiValueOfCObject(CFormal("a", type, Direction::kInput),
                           static_cast<const void*>(&object));
}

template <typename CType>
CType WrittenForC(DataTypeKind type, const DpiArgValue& value) {
  CType object{};
  DpiStoreInCObject(CFormal("a", type, Direction::kOutput), value,
                    static_cast<void*>(&object));
  return object;
}

DpiRtExport CExport(std::string_view name, DataTypeKind result,
                    std::vector<DpiArg> formals) {
  DpiRtExport exported;
  exported.sv_name = name;
  exported.c_name = name;
  exported.return_type = result;
  exported.args = std::move(formals);
  return exported;
}

TEST(DpiCallsFromC, EachSmallFormalIsReadFromCsObject) {
  int place = 0;
  EXPECT_EQ(ReadFromC<char>(DataTypeKind::kByte, 'B').AsInt(), 66);
  EXPECT_EQ(ReadFromC<short>(DataTypeKind::kShortint, -1200).AsInt(), -1200);
  EXPECT_EQ(ReadFromC<int>(DataTypeKind::kInt, 70000).AsInt(), 70000);
  EXPECT_EQ(ReadFromC<long long>(DataTypeKind::kLongint, -0x100'0000'0000LL)
                .AsLongint(),
            -0x100'0000'0000LL);
  EXPECT_EQ(ReadFromC<float>(DataTypeKind::kShortreal, 0.25F).AsReal(), 0.25);
  EXPECT_EQ(ReadFromC<double>(DataTypeKind::kReal, -0.1).AsReal(), -0.1);
  EXPECT_EQ(ReadFromC<void*>(DataTypeKind::kChandle, &place).AsChandle(),
            &place);
  EXPECT_EQ(ReadFromC<const char*>(DataTypeKind::kString, "from C").AsString(),
            "from C");
  EXPECT_EQ(ReadFromC<svBit>(DataTypeKind::kBit, sv_1).AsBit(), sv_1);
  EXPECT_EQ(ReadFromC<svLogic>(DataTypeKind::kLogic, sv_z).AsLogic(), sv_z);
}

TEST(DpiCallsFromC, EachSmallOutputIsWrittenToCsObject) {
  int place = 0;
  EXPECT_EQ(WrittenForC<char>(DataTypeKind::kByte, DpiArgValue::FromInt(67)),
            'C');
  EXPECT_EQ(
      WrittenForC<short>(DataTypeKind::kShortint, DpiArgValue::FromInt(-1300)),
      -1300);
  EXPECT_EQ(WrittenForC<int>(DataTypeKind::kInt, DpiArgValue::FromInt(80000)),
            80000);
  EXPECT_EQ(WrittenForC<long long>(DataTypeKind::kLongint,
                                   DpiArgValue::FromLongint(0x200'0000'0000LL)),
            0x200'0000'0000LL);
  EXPECT_EQ(
      WrittenForC<float>(DataTypeKind::kShortreal, DpiArgValue::FromReal(0.1)),
      0.1F);
  EXPECT_EQ(
      WrittenForC<double>(DataTypeKind::kReal, DpiArgValue::FromReal(0.1)),
      0.1);
  EXPECT_EQ(WrittenForC<void*>(DataTypeKind::kChandle,
                               DpiArgValue::FromChandle(&place)),
            &place);
  EXPECT_STREQ(WrittenForC<const char*>(DataTypeKind::kString,
                                        DpiArgValue::FromString("to C")),
               "to C");
  EXPECT_EQ(WrittenForC<svBit>(DataTypeKind::kBit, DpiArgValue::FromBit(sv_1)),
            sv_1);
  EXPECT_EQ(
      WrittenForC<svLogic>(DataTypeKind::kLogic, DpiArgValue::FromLogic(sv_x)),
      sv_x);
}

TEST(DpiCallsFromC, PackedFormalsCrossInCanonicalForm) {
  const svBitVecVal kByte = 0xFFFFFF9CU;
  ExpectCanonicalWords(
      DpiValueOfCObject(PackedFormal(DataTypeKind::kBit, 8), &kByte),
      {{0x9CU, 0}});
  const svBitVecVal kBits[2] = {0x01234567U, 0x89U};
  ExpectCanonicalWords(
      DpiValueOfCObject(PackedFormal(DataTypeKind::kBit, 40), &kBits),
      {{0x01234567U, 0}, {0x89U, 0}});
  const svLogicVecVal kLogic[2] = {{0x1U, 0x2U}, {0x3U, 0x4U}};
  ExpectCanonicalWords(
      DpiValueOfCObject(PackedFormal(DataTypeKind::kLogic, 40), &kLogic),
      {{0x1U, 0x2U}, {0x3U, 0x4U}});
  const svLogicVecVal kInteger = {0x70U, 0x7U};
  const DpiArgValue kRead = DpiValueOfCObject(
      CFormal("i", DataTypeKind::kInteger, Direction::kInput), &kInteger);
  EXPECT_EQ(kRead.AsLogicVec().aval, 0x70U);
  EXPECT_EQ(kRead.AsLogicVec().bval, 0x7U);

  svBitVecVal bits[2] = {0, 0};
  DpiStoreInCObject(PackedFormal(DataTypeKind::kBit, 40),
                    DpiArgValue::FromLogicVecWords(
                        {{0xFEDCBA98U, 0}, {0x76U, 0}}, 40, DataTypeKind::kBit),
                    &bits);
  EXPECT_EQ(bits[0], 0xFEDCBA98U);
  EXPECT_EQ(bits[1], 0x76U);
  svLogicVecVal logic[2] = {{0, 0}, {0, 0}};
  DpiStoreInCObject(PackedFormal(DataTypeKind::kLogic, 40),
                    DpiArgValue::FromLogicVecWords({{0x5U, 0x6U}, {0x7U, 0x8U}},
                                                   40, DataTypeKind::kLogic),
                    &logic);
  EXPECT_EQ(logic[0].aval, 0x5U);
  EXPECT_EQ(logic[0].bval, 0x6U);
  EXPECT_EQ(logic[1].aval, 0x7U);
  EXPECT_EQ(logic[1].bval, 0x8U);
}

TEST(DpiCallsFromC, UnpackedAggregatesCrossInTheCLayout) {
  struct Sample {
    short id;
    double level;
  };
  const DpiArg kArray = SizedFormal(
      CFormal("o", DataTypeKind::kInt, Direction::kInout), {{0, 2}});
  const DpiArg kStruct = StructFormal(
      "s", {CFormal("id", DataTypeKind::kShortint, Direction::kInout),
            CFormal("level", DataTypeKind::kReal, Direction::kInout)});

  const int kInts[3] = {5, -6, 7};
  const DpiArgValue kReadArray = DpiValueOfCObject(kArray, &kInts);
  ASSERT_EQ(kReadArray.elements.size(), 3U);
  EXPECT_EQ(kReadArray.elements[1].AsInt(), -6);
  EXPECT_EQ(kReadArray.elements[2].AsInt(), 7);
  const Sample kSample = {-8, 9.9};
  const DpiArgValue kReadStruct = DpiValueOfCObject(kStruct, &kSample);
  ASSERT_EQ(kReadStruct.elements.size(), 2U);
  EXPECT_EQ(kReadStruct.elements[0].AsInt(), -8);
  EXPECT_EQ(kReadStruct.elements[1].AsReal(), 9.9);

  int ints[3] = {0, 0, 0};
  DpiStoreInCObject(kArray,
                    WholeValue(DataTypeKind::kInt, {DpiArgValue::FromInt(1),
                                                    DpiArgValue::FromInt(-2),
                                                    DpiArgValue::FromInt(3)}),
                    &ints);
  EXPECT_EQ(ints[0], 1);
  EXPECT_EQ(ints[1], -2);
  EXPECT_EQ(ints[2], 3);
  Sample sample = {0, 0.0};
  DpiStoreInCObject(
      kStruct,
      WholeValue(DataTypeKind::kStruct,
                 {DpiArgValue::FromInt(-4), DpiArgValue::FromReal(5.5)}),
      &sample);
  EXPECT_EQ(sample.id, -4);
  EXPECT_EQ(sample.level, 5.5);
}

TEST(DpiCallsFromC, AnExportHasTheHeaderAnImportWouldHave) {
  const DpiRtExport kSum =
      CExport("sum", DataTypeKind::kInt,
              {CFormal("a", DataTypeKind::kInt, Direction::kInput),
               CFormal("o", DataTypeKind::kLogic, Direction::kOutput, 40),
               CFormal("b", DataTypeKind::kBit, Direction::kInput, 8)});
  const DpiRtExport kPing = CExport("ping", DataTypeKind::kVoid, {});
  DpiRtExport wait_for = CExport("wait_for", DataTypeKind::kVoid, {});
  wait_for.is_task = true;
  EXPECT_EQ(
      DpiCForwarderSource({&kSum, &kPing, &wait_for}),
      "static void (*deltahdl_dpi_export_entry)(int, void**, void*);\n"
      "void deltahdl_dpi_set_export_entry(void (*entry)(int, void**, void*)) "
      "{\n"
      "  deltahdl_dpi_export_entry = entry;\n}\n"
      "int sum(const int a0, void* a1, const void* a2) {\n"
      "  void* args[] = {(void*)&a0, (void*)a1, (void*)a2};\n"
      "  int result = 0;\n"
      "  deltahdl_dpi_export_entry(0, args, &result);\n"
      "  return result;\n}\n"
      "void ping(void) {\n"
      "  void* args[] = {0};\n"
      "  deltahdl_dpi_export_entry(1, args, 0);\n}\n"
      "int wait_for(void) {\n"
      "  void* args[] = {0};\n"
      "  int result = 0;\n"
      "  deltahdl_dpi_export_entry(2, args, &result);\n"
      "  return result;\n}\n");
  EXPECT_EQ(DpiCForwarderSource({}), "");
}

TEST(DpiCallsFromC, AnExportCMayNotCallIsNamedWithItsReason) {
  const DpiArg kInt = CFormal("n", DataTypeKind::kInt, Direction::kInput);
  EXPECT_EQ(DpiExportNotCallableFromC(CExport("f", DataTypeKind::kInt, {kInt})),
            "");
  EXPECT_EQ(DpiExportNotCallableFromC(
                CExport("g", DataTypeKind::kVoid, {kInt, OpenFormal(kInt)})),
            "deltahdl does not yet pass to an exported subroutine the type of "
            "its formal 'n'");
  DpiArg unsized = CFormal("d", DataTypeKind::kInt, Direction::kInput);
  unsized.has_unpacked_dimensions = true;
  EXPECT_EQ(
      DpiExportNotCallableFromC(CExport("h", DataTypeKind::kVoid, {unsized})),
      "deltahdl does not yet pass to an exported subroutine the type of "
      "its formal 'd'");
  DpiRtExport structure = CExport("k", DataTypeKind::kStruct, {});
  EXPECT_EQ(DpiExportNotCallableFromC(structure),
            "its result type is not one §H.8.9 lets a C function return");
  structure.return_type = DataTypeKind::kVoid;
  structure.is_task = true;
  EXPECT_EQ(DpiExportNotCallableFromC(structure), "");
}

}  // namespace
