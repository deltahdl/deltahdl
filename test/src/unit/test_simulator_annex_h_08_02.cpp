#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "helpers_captured_output.h"
#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_c_object.h"
#include "helpers_reported_error.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"
#include "simulator/dpi_binding.h"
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

DpiScope InstanceScope(std::string_view name) {
  DpiScope scope;
  scope.name = name;
  return scope;
}

DpiCExportEntry EntryForC(DpiCBinding& design) {
  return BindDpiExports(design.dpi, CallableDpiExports(design.dpi),
                        design.diag);
}

TEST(DpiCallsFromC, AnExportedFunctionTakesAndGivesEachArgument) {
  DpiCBinding design;
  DpiRtExport mix =
      CExport("mix", DataTypeKind::kInt,
              {CFormal("a", DataTypeKind::kInt, Direction::kInput),
               CFormal("o", DataTypeKind::kInt, Direction::kOutput),
               CFormal("b", DataTypeKind::kInt, Direction::kInout)});
  mix.scope_name = "t";
  std::vector<int> taken;
  mix.arg_impl = [&taken](std::vector<DpiArgValue>& args) {
    taken = {args[0].AsInt(), args[2].AsInt()};
    args[0] = DpiArgValue::FromInt(-1);
    args[1] = DpiArgValue::FromInt(taken[0] + taken[1]);
    args[2] = DpiArgValue::FromInt(taken[0] - taken[1]);
    return DpiArgValue::FromInt(99);
  };
  design.dpi.RegisterExport(std::move(mix));
  const DpiCExportEntry kEntry = EntryForC(design);

  int a = 40;
  int o = 0;
  int b = 7;
  int result = 0;
  void* args[] = {&a, &o, &b};
  design.dpi.EnterContextImportCall("c_fn", InstanceScope("t"));
  kEntry(0, args, &result);
  design.dpi.LeaveImportCall();

  EXPECT_EQ(taken, (std::vector<int>{40, 7}));
  EXPECT_EQ(a, 40);
  EXPECT_EQ(o, 47);
  EXPECT_EQ(b, 33);
  EXPECT_EQ(result, 99);
}

struct ExportWithoutArguments {
  DpiCBinding design;
  int runs = 0;

  explicit ExportWithoutArguments(bool is_task) {
    DpiRtExport exported =
        CExport("x", is_task ? DataTypeKind::kVoid : DataTypeKind::kInt, {});
    exported.is_task = is_task;
    exported.scope_name = "t";
    exported.arg_impl = [this](std::vector<DpiArgValue>&) {
      ++runs;
      return DpiArgValue::FromInt(5);
    };
    design.dpi.RegisterExport(std::move(exported));
  }

  int ResultInC() {
    int result = 3;
    EntryForC(design)(0, nullptr, &result);
    design.dpi.LeaveImportCall();
    return result;
  }
};

TEST(DpiCallsFromC, AnExportedTaskNotDisabledReturnsZero) {
  ExportWithoutArguments task(true);
  task.design.dpi.EnterContextImportCall("c_fn", InstanceScope("t"), true);
  EXPECT_EQ(task.ResultInC(), 0);
  EXPECT_EQ(task.runs, 1);
}

TEST(DpiCallsFromC, AnImportedFunctionMayCallAFunctionButNotEnableATask) {
  ExportWithoutArguments function(false);
  function.design.dpi.EnterContextImportCall("c_fn", InstanceScope("t"));
  EXPECT_EQ(function.ResultInC(), 5);
  EXPECT_EQ(function.runs, 1);

  ExportWithoutArguments task(true);
  task.design.dpi.EnterContextImportCall("c_fn", InstanceScope("t"));
  EXPECT_EQ(task.ResultInC(), 0);
  EXPECT_EQ(task.runs, 0);
  EXPECT_TRUE(ReportedError(
      task.design.diag.Diagnostics(),
      "exported task 'x' enabled from imported function 'c_fn'", 0, "35.8"));
}

TEST(DpiCallsFromC, AnImportNotDeclaredContextMayCallNoExport) {
  ExportWithoutArguments function(false);
  function.design.dpi.EnterNoncontextImportCall("c_fn");
  function.ResultInC();
  EXPECT_EQ(function.runs, 0);
  EXPECT_TRUE(ReportedError(function.design.diag.Diagnostics(),
                            "exported subroutine 'x' called from imported "
                            "subroutine 'c_fn', which is not declared context",
                            0, "35.5.3"));
}

TEST(DpiCallsFromC, AnExportOfAnotherScopeIsNotCalled) {
  ExportWithoutArguments function(false);
  function.design.dpi.EnterContextImportCall("c_fn", InstanceScope("u"));
  function.ResultInC();
  EXPECT_EQ(function.runs, 0);
  EXPECT_TRUE(ReportedError(
      function.design.diag.Diagnostics(),
      "exported subroutine 'x' called in a scope that declares no export of it",
      0, "35.5.3"));
}

TEST(DpiCallsFromC, ADisabledImportMayCallNoExport) {
  ExportWithoutArguments function(false);
  function.design.dpi.EnterContextImportCall("c_fn", InstanceScope("t"), true);
  DpiSetCurrentDisabledState(true);
  CaptureStderr();
  function.ResultInC();
  const std::string kErr = GetCapturedStderr();
  EXPECT_NE(kErr.find("FATAL: 35.9 item d)"), std::string::npos) << kErr;
  EXPECT_EQ(function.runs, 0);
}

TEST(DpiCallsFromC, OneSymbolReachesTheExportOfTheCallersInstance) {
  DpiCBinding design;
  std::string ran;
  for (const char* instance : {"t.a", "t.b"}) {
    DpiRtExport exported = CExport("f", DataTypeKind::kVoid, {});
    exported.c_name = "c_f";
    exported.scope_name = instance;
    exported.arg_impl = [&ran, instance](std::vector<DpiArgValue>&) {
      ran = instance;
      return DpiArgValue{};
    };
    design.dpi.RegisterExport(std::move(exported));
  }
  design.dpi.RegisterExport(CExport(
      "open", DataTypeKind::kVoid,
      {OpenFormal(CFormal("n", DataTypeKind::kInt, Direction::kInput))}));
  design.dpi.RegisterExport(CExport("g", DataTypeKind::kVoid, {}));

  const std::vector<const DpiRtExport*> kCallable =
      CallableDpiExports(design.dpi);
  ASSERT_EQ(kCallable.size(), 2U);
  EXPECT_EQ(kCallable[0]->c_name, "c_f");
  EXPECT_EQ(kCallable[1]->c_name, "g");

  const DpiCExportEntry kEntry = EntryForC(design);
  for (const char* instance : {"t.b", "t.a"}) {
    design.dpi.EnterContextImportCall("c_fn", InstanceScope(instance));
    kEntry(0, nullptr, nullptr);
    design.dpi.LeaveImportCall();
    EXPECT_EQ(ran, instance);
  }
}

TEST(DpiCallsFromC, ADesignThatExportsNothingRunsNothing) {
  DpiCBinding design;
  int result = 3;
  BindDpiExports(design.dpi, {}, design.diag)(0, nullptr, &result);
  EXPECT_EQ(result, 3);
}

}  // namespace
