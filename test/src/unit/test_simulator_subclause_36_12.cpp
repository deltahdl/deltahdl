#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "fixture_vpi_run.h"
#include "simulator/sv_vpi_user.h"
#include "simulator/vpi_compatibility_routines.h"
#include "simulator/vpi_context.h"
#include "simulator/vpi_globals.h"
#include "simulator/vpi_internal.h"
#include "simulator/vpi_object.h"
#include "simulator/vpi_user.h"

namespace delta {
namespace {

class VpiCompatibility : public ::testing::Test {
 protected:
  std::vector<vpiHandle> ScanAll(vpiHandle it) {
    std::vector<vpiHandle> seen;
    if (it == nullptr) return seen;
    while (vpiHandle h = vpi_scan(it)) seen.push_back(h);
    return seen;
  }

  VpiContext ctx_;
  VpiContextInstallation installed_{ctx_};
};

TEST_F(VpiCompatibility, ARegIterationOnAnArrayRetrievesElementsOfEveryKind) {
  VpiObject reg_word;
  reg_word.type = vpiReg;
  VpiObject integer_word;
  integer_word.type = vpiIntegerVar;
  VpiObject time_word;
  time_word.type = vpiTimeVar;

  VpiObject array;
  array.type = vpiRegArray;
  array.children = {&reg_word, &integer_word, &time_word};

  std::vector<vpiHandle> seen =
      ScanAll(vpi_iterate(vpiReg, VpiHandleOf(&array)));
  ASSERT_EQ(seen.size(), 3u);
  EXPECT_EQ(VpiObjectOf(seen[0]), &reg_word);
  EXPECT_EQ(VpiObjectOf(seen[1]), &integer_word);
  EXPECT_EQ(VpiObjectOf(seen[2]), &time_word);
}

TEST_F(VpiCompatibility, ARegIterationOnAScopeIsUnaffected) {
  VpiObject reg;
  reg.type = vpiReg;
  VpiObject int_var;
  int_var.type = vpiIntegerVar;

  VpiObject scope;
  scope.type = vpiModule;
  scope.children = {&reg, &int_var};

  std::vector<vpiHandle> seen =
      ScanAll(vpi_iterate(vpiReg, VpiHandleOf(&scope)));
  ASSERT_EQ(seen.size(), 1u);
  EXPECT_EQ(VpiObjectOf(seen[0]), &reg);
}

TEST_F(VpiCompatibility, AVariablesIterationIncludesRegsAndRegArrays) {
  VpiObject reg;
  reg.type = vpiReg;
  VpiObject array;
  array.type = vpiRegArray;

  VpiObject scope;
  scope.type = vpiModule;
  scope.children = {&reg, &array};

  std::vector<vpiHandle> seen =
      ScanAll(vpi_iterate(vpiVariables, VpiHandleOf(&scope)));
  ASSERT_EQ(seen.size(), 2u);
  EXPECT_EQ(VpiObjectOf(seen[0]), &reg);
  EXPECT_EQ(VpiObjectOf(seen[1]), &array);
}

TEST_F(VpiCompatibility, ARegArrayIterationIncludesArraysOfEveryVariable) {
  VpiObject int_word;
  int_word.type = vpiIntegerVar;
  VpiObject int_array;
  int_array.type = vpiRegArray;
  int_array.children = {&int_word};

  VpiObject real_word;
  real_word.type = vpiRealVar;
  VpiObject real_array;
  real_array.type = vpiRegArray;
  real_array.children = {&real_word};

  VpiObject scope;
  scope.type = vpiModule;
  scope.children = {&int_array, &real_array};

  std::vector<vpiHandle> seen =
      ScanAll(vpi_iterate(vpiRegArray, VpiHandleOf(&scope)));
  ASSERT_EQ(seen.size(), 2u);
  EXPECT_EQ(VpiObjectOf(seen[0]), &int_array);
  EXPECT_EQ(VpiObjectOf(seen[1]), &real_array);
}

TEST_F(VpiCompatibility, MemoryAndMemoryWordAreRelationsRatherThanObjects) {
  VpiObject word;
  word.type = vpiReg;
  VpiObject memory;
  memory.type = vpiRegArray;
  memory.children = {&word};

  VpiObject scope;
  scope.type = vpiModule;
  scope.children = {&memory};

  std::vector<vpiHandle> memories =
      ScanAll(vpi_iterate(vpiMemory, VpiHandleOf(&scope)));
  ASSERT_EQ(memories.size(), 1u);
  EXPECT_EQ(VpiObjectOf(memories[0]), &memory);
  EXPECT_EQ(vpi_get(vpiType, memories[0]), vpiRegArray);

  std::vector<vpiHandle> words =
      ScanAll(vpi_iterate(vpiMemoryWord, VpiHandleOf(&memory)));
  ASSERT_EQ(words.size(), 1u);
  EXPECT_EQ(VpiObjectOf(words[0]), &word);
  EXPECT_EQ(vpi_get(vpiType, words[0]), vpiReg);
}

int g_array_kind = 0;
int g_integer_kind = 0;
int g_real_kind = 0;
int g_reg_kind = 0;
int g_arrays_seen = 0;

PLI_INT32 InspectKindsCalltf(PLI_BYTE8*) {
  vpiHandle mod = vpi_handle_by_name(VpiText("m1"), nullptr);
  if (mod == nullptr) return 0;

  vpiHandle mem = vpi_handle_by_name(VpiText("m1.mem"), nullptr);
  if (mem != nullptr) g_array_kind = vpi_get(vpiType, mem);
  vpiHandle i = vpi_handle_by_name(VpiText("m1.i"), nullptr);
  if (i != nullptr) g_integer_kind = vpi_get(vpiType, i);
  vpiHandle r = vpi_handle_by_name(VpiText("m1.r"), nullptr);
  if (r != nullptr) g_real_kind = vpi_get(vpiType, r);
  vpiHandle b = vpi_handle_by_name(VpiText("m1.b"), nullptr);
  if (b != nullptr) g_reg_kind = vpi_get(vpiType, b);

  vpiHandle it = vpi_iterate(vpiRegArray, mod);
  if (it == nullptr) return 0;
  while (vpi_scan(it) != nullptr) ++g_arrays_seen;
  return 0;
}

void RegisterKindProbe() {
  g_array_kind = 0;
  g_integer_kind = 0;
  g_real_kind = 0;
  g_reg_kind = 0;
  g_arrays_seen = 0;

  s_vpi_systf_data data = {};
  data.type = vpiSysTask;
  data.tfname = VpiText("$probe");
  data.calltf = &InspectKindsCalltf;
  ASSERT_NE(vpi_register_systf(&data), nullptr);
}

TEST_F(VpiCompatibility, ADesignsVariablesCarryTheKindsTheTableRequires) {
  RegisterKindProbe();

  SimFixture f;
  auto* design = ElaborateSrc(
      "module m;\n"
      "  reg [7:0] mem [0:3];\n"
      "  integer i;\n"
      "  real r;\n"
      "  reg b;\n"
      "endmodule\n"
      "module t;\n"
      "  m m1();\n"
      "  initial $probe;\n"
      "endmodule\n",
      f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);

  EXPECT_EQ(g_array_kind, vpiRegArray);
  EXPECT_EQ(g_integer_kind, vpiIntegerVar);
  EXPECT_EQ(g_real_kind, vpiRealVar);
  EXPECT_EQ(g_reg_kind, vpiReg);
  EXPECT_EQ(g_arrays_seen, 1);
}

using VpiIterateRoutine = vpiHandle (*)(PLI_INT32, vpiHandle);

constexpr std::array<VpiIterateRoutine, 2> kThe1364WithoutRegsIterates = {
    vpi_iterate_1364v1995, vpi_iterate_1364v2005};
constexpr std::array<VpiIterateRoutine, 3> kThe1800Iterates = {
    vpi_iterate_1800v2005, vpi_iterate_1800v2009, vpi_iterate_1800v2012};
constexpr std::array<int, 2> kThe1364WithoutRegsModes = {vpiMode1364v1995,
                                                         vpiMode1364v2005};

class VpiTableRowsPerMode : public ::testing::Test {
 protected:
  void SetUp() override {
    Fill(memory_, vpiRegArray, word_, vpiReg);
    Fill(integer_array_, vpiRegArray, integer_word_, vpiIntegerVar);
    Fill(time_array_, vpiRegArray, time_word_, vpiTimeVar);
    Fill(real_array_, vpiRegArray, real_word_, vpiRealVar);
    mixed_.type = vpiRegArray;
    mixed_reg_.type = vpiReg;
    mixed_integer_.type = vpiIntegerVar;
    mixed_reg_.parent = &mixed_;
    mixed_integer_.parent = &mixed_;
    mixed_.children = {&mixed_reg_, &mixed_integer_};
    reg_.type = vpiReg;
    int_var_.type = vpiIntVar;
    scope_.type = vpiModule;
    scope_.children = {&reg_,        &memory_,     &integer_array_,
                       &time_array_, &real_array_, &int_var_};
    for (VpiObject* child : scope_.children) child->parent = &scope_;
  }

  static void Fill(VpiObject& array, int array_type, VpiObject& word,
                   int word_type) {
    array.type = array_type;
    word.type = word_type;
    word.parent = &array;
    array.children = {&word};
  }

  static std::vector<VpiObject*> Reached(vpiHandle it) {
    std::vector<VpiObject*> seen;
    if (it == nullptr) return seen;
    while (vpiHandle h = vpi_scan(it)) seen.push_back(VpiObjectOf(h));
    return seen;
  }

  std::vector<VpiObject*> AllVariables() {
    return {&reg_,        &memory_,     &integer_array_,
            &time_array_, &real_array_, &int_var_};
  }
  std::vector<VpiObject*> AllArrays() {
    return {&memory_, &integer_array_, &time_array_, &real_array_};
  }

  VpiContext ctx_;
  VpiContextInstallation installed_{ctx_};
  VpiObject scope_;
  VpiObject reg_;
  VpiObject memory_;
  VpiObject word_;
  VpiObject integer_array_;
  VpiObject integer_word_;
  VpiObject time_array_;
  VpiObject time_word_;
  VpiObject real_array_;
  VpiObject real_word_;
  VpiObject int_var_;
  VpiObject mixed_;
  VpiObject mixed_reg_;
  VpiObject mixed_integer_;
};

TEST_F(VpiTableRowsPerMode, AVariablesIterationExcludesRegsUnder1995And2005) {
  const std::vector<VpiObject*> kNoRegs = {&int_var_};
  for (VpiIterateRoutine iterate : kThe1364WithoutRegsIterates) {
    EXPECT_EQ(Reached(iterate(vpiVariables, VpiHandleOf(&scope_))), kNoRegs);
  }
  for (int mode : kThe1364WithoutRegsModes) {
    VpiContext ctx;
    const VpiContextInstallation kInstalled(ctx);
    ASSERT_TRUE(ctx.SetDefaultCompatibilityMode(mode));
    EXPECT_EQ(Reached(vpi_iterate(vpiVariables, VpiHandleOf(&scope_))),
              kNoRegs);
  }
}

TEST_F(VpiTableRowsPerMode, AVariablesIterationIncludesRegsUnderThe1800Modes) {
  for (VpiIterateRoutine iterate : kThe1800Iterates) {
    EXPECT_EQ(Reached(iterate(vpiVariables, VpiHandleOf(&scope_))),
              AllVariables());
  }
  ASSERT_TRUE(ctx_.SetDefaultCompatibilityMode(vpiMode1800v2005));
  EXPECT_EQ(Reached(vpi_iterate(vpiVariables, VpiHandleOf(&scope_))),
            AllVariables());
}

TEST_F(VpiTableRowsPerMode, ARegIterationOnAnArrayKeepsOnlyRegsUnder1364) {
  const std::vector<VpiObject*> kOnlyRegs = {&mixed_reg_};
  for (VpiIterateRoutine iterate : kThe1364WithoutRegsIterates) {
    EXPECT_EQ(Reached(iterate(vpiReg, VpiHandleOf(&mixed_))), kOnlyRegs);
  }
  for (int mode : kThe1364WithoutRegsModes) {
    VpiContext ctx;
    const VpiContextInstallation kInstalled(ctx);
    ASSERT_TRUE(ctx.SetDefaultCompatibilityMode(mode));
    EXPECT_EQ(Reached(vpi_iterate(vpiReg, VpiHandleOf(&mixed_))), kOnlyRegs);
  }
}

TEST_F(VpiTableRowsPerMode, ARegIterationOnAnArrayKeepsEveryKindUnder1800) {
  const std::vector<VpiObject*> kEveryKind = {&mixed_reg_, &mixed_integer_};
  for (VpiIterateRoutine iterate : kThe1800Iterates) {
    EXPECT_EQ(Reached(iterate(vpiReg, VpiHandleOf(&mixed_))), kEveryKind);
  }
  ASSERT_TRUE(ctx_.SetDefaultCompatibilityMode(vpiMode1800v2005));
  EXPECT_EQ(Reached(vpi_iterate(vpiReg, VpiHandleOf(&mixed_))), kEveryKind);
}

TEST_F(VpiTableRowsPerMode, ARegArrayIterationReachesATimeArrayNatively) {
  EXPECT_EQ(Reached(vpi_iterate(vpiRegArray, VpiHandleOf(&scope_))),
            AllArrays());
}

TEST_F(VpiTableRowsPerMode, ARegArrayIterationKeepsOnlyMemoriesUnder1364) {
  const std::vector<VpiObject*> kOnlyMemories = {&memory_};
  for (VpiIterateRoutine iterate : kThe1364WithoutRegsIterates) {
    EXPECT_EQ(Reached(iterate(vpiRegArray, VpiHandleOf(&scope_))),
              kOnlyMemories);
  }
  for (int mode : kThe1364WithoutRegsModes) {
    VpiContext ctx;
    const VpiContextInstallation kInstalled(ctx);
    ASSERT_TRUE(ctx.SetDefaultCompatibilityMode(mode));
    EXPECT_EQ(Reached(vpi_iterate(vpiRegArray, VpiHandleOf(&scope_))),
              kOnlyMemories);
  }
}

TEST_F(VpiTableRowsPerMode, ARegArrayIterationKeepsEveryArrayUnder1800) {
  for (VpiIterateRoutine iterate : kThe1800Iterates) {
    EXPECT_EQ(Reached(iterate(vpiRegArray, VpiHandleOf(&scope_))), AllArrays());
  }
  ASSERT_TRUE(ctx_.SetDefaultCompatibilityMode(vpiMode1800v2005));
  EXPECT_EQ(Reached(vpi_iterate(vpiRegArray, VpiHandleOf(&scope_))),
            AllArrays());
}

TEST_F(VpiTableRowsPerMode, EachApplicationKeepsItsOwnModeBesideTheDefault) {
  const std::vector<VpiObject*> kNoRegs = {&int_var_};
  ASSERT_TRUE(ctx_.SetDefaultCompatibilityMode(vpiMode1800v2009));
  EXPECT_EQ(Reached(vpi_iterate_1364v2001(vpiVariables, VpiHandleOf(&scope_))),
            kNoRegs);
  EXPECT_EQ(Reached(vpi_iterate(vpiVariables, VpiHandleOf(&scope_))),
            AllVariables());
  VpiContext ctx;
  const VpiContextInstallation kInstalled(ctx);
  ASSERT_TRUE(ctx.SetDefaultCompatibilityMode(vpiMode1364v2001));
  EXPECT_EQ(Reached(vpi_iterate_1800v2009(vpiVariables, VpiHandleOf(&scope_))),
            AllVariables());
  EXPECT_EQ(Reached(vpi_iterate(vpiVariables, VpiHandleOf(&scope_))), kNoRegs);
}

class VpiInterfaceDeclPerMode : public ::testing::Test {
 protected:
  void SetUp() override {
    class_vif_.type = vpiVirtualInterfaceVar;
    class_defn_.type = vpiClassDefn;
    class_defn_.children = {&class_vif_};
    class_vif_.parent = &class_defn_;
    typespec_vif_.type = vpiVirtualInterfaceVar;
    typespec_.type = vpiClassTypespec;
    typespec_.children = {&typespec_vif_};
    typespec_vif_.parent = &typespec_;
    module_vif_.type = vpiVirtualInterfaceVar;
    module_.type = vpiModule;
    module_.children = {&module_vif_};
    module_vif_.parent = &module_;
  }

  static std::vector<int> TypesReached(vpiHandle it) {
    std::vector<int> types;
    if (it == nullptr) return types;
    while (vpiHandle h = vpi_scan(it)) types.push_back(vpi_get(vpiType, h));
    return types;
  }

  VpiContext ctx_;
  VpiContextInstallation installed_{ctx_};
  VpiObject class_defn_;
  VpiObject class_vif_;
  VpiObject typespec_;
  VpiObject typespec_vif_;
  VpiObject module_;
  VpiObject module_vif_;
};

constexpr std::array<VpiIterateRoutine, 2> kThe2005And2009Iterates = {
    vpi_iterate_1800v2005, vpi_iterate_1800v2009};
constexpr std::array<int, 2> kThe2005And2009Modes = {vpiMode1800v2005,
                                                     vpiMode1800v2009};

TEST_F(VpiInterfaceDeclPerMode, AClassTypespecReachesItsVirtualInterfaces) {
  vpiHandle it = vpi_iterate(vpiInterfaceDecl, VpiHandleOf(&typespec_));
  ASSERT_NE(it, nullptr);
  vpiHandle first = vpi_scan(it);
  EXPECT_EQ(VpiObjectOf(first), &typespec_vif_);
  EXPECT_EQ(vpi_scan(it), nullptr);
}

TEST_F(VpiInterfaceDeclPerMode,
       DISABLED_AClassDefnIterationIsAllowedUnder2005And2009) {
  for (VpiIterateRoutine iterate : kThe2005And2009Iterates) {
    EXPECT_NE(iterate(vpiInterfaceDecl, VpiHandleOf(&class_defn_)), nullptr);
  }
  for (int mode : kThe2005And2009Modes) {
    VpiContext ctx;
    const VpiContextInstallation kInstalled(ctx);
    ASSERT_TRUE(ctx.SetDefaultCompatibilityMode(mode));
    EXPECT_NE(vpi_iterate(vpiInterfaceDecl, VpiHandleOf(&class_defn_)),
              nullptr);
  }
}

TEST_F(VpiInterfaceDeclPerMode, AClassDefnIterationIsRefusedFrom2012On) {
  EXPECT_EQ(vpi_iterate_1800v2012(vpiInterfaceDecl, VpiHandleOf(&class_defn_)),
            nullptr);
}

TEST_F(VpiInterfaceDeclPerMode,
       DISABLED_TheIterationGivesRefObjsUnder2005And2009) {
  const std::vector<int> kRefObj = {vpiRefObj};
  for (VpiIterateRoutine iterate : kThe2005And2009Iterates) {
    EXPECT_EQ(TypesReached(iterate(vpiInterfaceDecl, VpiHandleOf(&module_))),
              kRefObj);
  }
  for (int mode : kThe2005And2009Modes) {
    VpiContext ctx;
    const VpiContextInstallation kInstalled(ctx);
    ASSERT_TRUE(ctx.SetDefaultCompatibilityMode(mode));
    EXPECT_EQ(
        TypesReached(vpi_iterate(vpiInterfaceDecl, VpiHandleOf(&module_))),
        kRefObj);
  }
}

TEST_F(VpiInterfaceDeclPerMode, TheIterationGivesVirtualInterfacesFrom2012On) {
  const std::vector<int> kVirtualInterface = {vpiVirtualInterfaceVar};
  EXPECT_EQ(TypesReached(
                vpi_iterate_1800v2012(vpiInterfaceDecl, VpiHandleOf(&module_))),
            kVirtualInterface);
}

struct EditionRoutines {
  const char* edition;
  PLI_INT32 (*compare_objects)(vpiHandle, vpiHandle);
  PLI_INT32 (*control)(PLI_INT32, ...);
  PLI_BYTE8* (*get_str)(PLI_INT32, vpiHandle);
  void (*get_value)(vpiHandle, s_vpi_value*);
  vpiHandle (*handle)(PLI_INT32, vpiHandle);
  vpiHandle (*handle_by_index)(vpiHandle, PLI_INT32);
  vpiHandle (*handle_by_multi_index)(vpiHandle, PLI_INT32, PLI_INT32*);
  vpiHandle (*handle_by_name)(PLI_BYTE8*, vpiHandle);
  vpiHandle (*handle_multi)(PLI_INT32, vpiHandle, vpiHandle);
  vpiHandle (*put_value)(vpiHandle, s_vpi_value*, s_vpi_time*, PLI_INT32);
  vpiHandle (*register_cb)(s_cb_data*);
  vpiHandle (*scan)(vpiHandle);
};

constexpr std::array<EditionRoutines, 6> kEditions = {{
    {.edition = "1364v1995",
     .compare_objects = vpi_compare_objects_1364v1995,
     .control = vpi_control_1364v1995,
     .get_str = vpi_get_str_1364v1995,
     .get_value = vpi_get_value_1364v1995,
     .handle = vpi_handle_1364v1995,
     .handle_by_index = vpi_handle_by_index_1364v1995,
     .handle_by_multi_index = vpi_handle_by_multi_index_1364v1995,
     .handle_by_name = vpi_handle_by_name_1364v1995,
     .handle_multi = vpi_handle_multi_1364v1995,
     .put_value = vpi_put_value_1364v1995,
     .register_cb = vpi_register_cb_1364v1995,
     .scan = vpi_scan_1364v1995},
    {.edition = "1364v2001",
     .compare_objects = vpi_compare_objects_1364v2001,
     .control = vpi_control_1364v2001,
     .get_str = vpi_get_str_1364v2001,
     .get_value = vpi_get_value_1364v2001,
     .handle = vpi_handle_1364v2001,
     .handle_by_index = vpi_handle_by_index_1364v2001,
     .handle_by_multi_index = vpi_handle_by_multi_index_1364v2001,
     .handle_by_name = vpi_handle_by_name_1364v2001,
     .handle_multi = vpi_handle_multi_1364v2001,
     .put_value = vpi_put_value_1364v2001,
     .register_cb = vpi_register_cb_1364v2001,
     .scan = vpi_scan_1364v2001},
    {.edition = "1364v2005",
     .compare_objects = vpi_compare_objects_1364v2005,
     .control = vpi_control_1364v2005,
     .get_str = vpi_get_str_1364v2005,
     .get_value = vpi_get_value_1364v2005,
     .handle = vpi_handle_1364v2005,
     .handle_by_index = vpi_handle_by_index_1364v2005,
     .handle_by_multi_index = vpi_handle_by_multi_index_1364v2005,
     .handle_by_name = vpi_handle_by_name_1364v2005,
     .handle_multi = vpi_handle_multi_1364v2005,
     .put_value = vpi_put_value_1364v2005,
     .register_cb = vpi_register_cb_1364v2005,
     .scan = vpi_scan_1364v2005},
    {.edition = "1800v2005",
     .compare_objects = vpi_compare_objects_1800v2005,
     .control = vpi_control_1800v2005,
     .get_str = vpi_get_str_1800v2005,
     .get_value = vpi_get_value_1800v2005,
     .handle = vpi_handle_1800v2005,
     .handle_by_index = vpi_handle_by_index_1800v2005,
     .handle_by_multi_index = vpi_handle_by_multi_index_1800v2005,
     .handle_by_name = vpi_handle_by_name_1800v2005,
     .handle_multi = vpi_handle_multi_1800v2005,
     .put_value = vpi_put_value_1800v2005,
     .register_cb = vpi_register_cb_1800v2005,
     .scan = vpi_scan_1800v2005},
    {.edition = "1800v2009",
     .compare_objects = vpi_compare_objects_1800v2009,
     .control = vpi_control_1800v2009,
     .get_str = vpi_get_str_1800v2009,
     .get_value = vpi_get_value_1800v2009,
     .handle = vpi_handle_1800v2009,
     .handle_by_index = vpi_handle_by_index_1800v2009,
     .handle_by_multi_index = vpi_handle_by_multi_index_1800v2009,
     .handle_by_name = vpi_handle_by_name_1800v2009,
     .handle_multi = vpi_handle_multi_1800v2009,
     .put_value = vpi_put_value_1800v2009,
     .register_cb = vpi_register_cb_1800v2009,
     .scan = vpi_scan_1800v2009},
    {.edition = "1800v2012",
     .compare_objects = vpi_compare_objects_1800v2012,
     .control = vpi_control_1800v2012,
     .get_str = vpi_get_str_1800v2012,
     .get_value = vpi_get_value_1800v2012,
     .handle = vpi_handle_1800v2012,
     .handle_by_index = vpi_handle_by_index_1800v2012,
     .handle_by_multi_index = vpi_handle_by_multi_index_1800v2012,
     .handle_by_name = vpi_handle_by_name_1800v2012,
     .handle_multi = vpi_handle_multi_1800v2012,
     .put_value = vpi_put_value_1800v2012,
     .register_cb = vpi_register_cb_1800v2012,
     .scan = vpi_scan_1800v2012},
}};

constexpr const char* kDesignOfEveryEdition =
    "module drv(output o); assign o = 1'b1; endmodule\n"
    "module rcv(input i, input j); endmodule\n"
    "module top;\n"
    "  wire w;\n"
    "  reg [7:0] v;\n"
    "  reg [7:0] mem [0:3];\n"
    "  drv a(.o(w));\n"
    "  rcv b(.i(w), .j(w));\n"
    "  initial begin v = 8'h5a; mem[2] = 8'h20; $noop; end\n"
    "endmodule\n";

PLI_INT32 CountTheCallback(s_cb_data* data) {
  ++*reinterpret_cast<int*>(data->user_data);
  return 0;
}

class RoutinesOfEachEdition : public VpiDesignRun {
 protected:
  static vpiHandle PortOf(const char* instance, const char* port) {
    return Named(vpiPort, By(instance), port);
  }

  static int ValueThrough(const EditionRoutines& routines, vpiHandle obj) {
    s_vpi_value value = {};
    value.format = vpiIntVal;
    value.value.integer = -1;
    routines.get_value(obj, &value);
    return value.value.integer;
  }
};

TEST_F(RoutinesOfEachEdition, ANameIsSearchedForInTheScopeGiven) {
  Run(kDesignOfEveryEdition);
  for (const EditionRoutines& routines : kEditions) {
    SCOPED_TRACE(routines.edition);
    vpiHandle v = routines.handle_by_name(VpiText("v"), By("top"));
    ASSERT_NE(v, nullptr);
    EXPECT_STREQ(routines.get_str(vpiName, v), "v");
    EXPECT_STREQ(routines.get_str(vpiFullName, v), "top.v");
    EXPECT_EQ(routines.handle_by_name(VpiText("v"), By("top.b")), nullptr);
  }
}

TEST_F(RoutinesOfEachEdition, APortReachesItsModule) {
  Run(kDesignOfEveryEdition);
  vpiHandle port = PortOf("top.b", "i");
  ASSERT_NE(port, nullptr);
  for (const EditionRoutines& routines : kEditions) {
    SCOPED_TRACE(routines.edition);
    vpiHandle module = routines.handle(vpiModule, port);
    EXPECT_EQ(routines.compare_objects(module, By("top.b")), 1);
    EXPECT_EQ(routines.compare_objects(module, By("top.a")), 0);
  }
}

TEST_F(RoutinesOfEachEdition, IndicesReachAWordAndABitOfAMemory) {
  Run(kDesignOfEveryEdition);
  vpiHandle mem = By("top.mem");
  for (const EditionRoutines& routines : kEditions) {
    SCOPED_TRACE(routines.edition);
    std::array<PLI_INT32, 2> word_then_bit = {2, 5};
    std::array<PLI_INT32, 2> bit_then_word = {5, 2};
    vpiHandle word = routines.handle_by_index(mem, 2);
    vpiHandle bit =
        routines.handle_by_multi_index(mem, 2, word_then_bit.data());
    ASSERT_NE(word, nullptr);
    ASSERT_NE(bit, nullptr);
    EXPECT_EQ(ValueThrough(routines, word), 0x20);
    EXPECT_EQ(ValueThrough(routines, bit), 1);
    EXPECT_EQ(routines.handle_by_index(mem, 4), nullptr);
    EXPECT_EQ(routines.handle_by_multi_index(mem, 2, bit_then_word.data()),
              nullptr);
  }
}

TEST_F(RoutinesOfEachEdition, AValuePutWithoutDelayIsTheObjectsValue) {
  Run(kDesignOfEveryEdition);
  vpiHandle v = By("top.v");
  int written = 0x10;
  for (const EditionRoutines& routines : kEditions) {
    SCOPED_TRACE(routines.edition);
    s_vpi_value value = {};
    value.format = vpiIntVal;
    value.value.integer = ++written;
    EXPECT_EQ(routines.put_value(v, &value, nullptr, vpiNoDelay), nullptr);
    EXPECT_EQ(ValueThrough(routines, v), written);
  }
}

TEST_F(RoutinesOfEachEdition, ControlMovesTheInteractiveScopeToAScopeAlone) {
  Run(kDesignOfEveryEdition);
  for (const EditionRoutines& routines : kEditions) {
    SCOPED_TRACE(routines.edition);
    EXPECT_EQ(routines.control(vpiSetInteractiveScope, By("top.a")), 1);
    EXPECT_EQ(f_.ctx.InteractiveScope(), "top.a");
    EXPECT_EQ(routines.control(vpiSetInteractiveScope, By("top.v")), 0);
    EXPECT_EQ(f_.ctx.InteractiveScope(), "top.a");
    EXPECT_EQ(routines.control(vpiSetInteractiveScope, By("top.b")), 1);
    EXPECT_EQ(f_.ctx.InteractiveScope(), "top.b");
  }
}

TEST_F(RoutinesOfEachEdition, ARegisteredCallbackIsCalledOnceAtItsReason) {
  std::array<int, kEditions.size()> calls = {};
  for (std::size_t i = 0; i < kEditions.size(); ++i) {
    s_cb_data data = {};
    data.reason = cbEndOfSimulation;
    data.cb_rtn = &CountTheCallback;
    data.user_data = reinterpret_cast<PLI_BYTE8*>(&calls[i]);
    EXPECT_NE(kEditions[i].register_cb(&data), nullptr) << kEditions[i].edition;
  }
  Run(kDesignOfEveryEdition);
  f_.scheduler.EndSimulation();
  for (std::size_t i = 0; i < kEditions.size(); ++i) {
    EXPECT_EQ(calls[i], 1) << kEditions[i].edition;
  }
}

TEST_F(RoutinesOfEachEdition, AScanReturnsEachObjectAndThenNull) {
  Run(kDesignOfEveryEdition);
  for (const EditionRoutines& routines : kEditions) {
    SCOPED_TRACE(routines.edition);
    vpiHandle it = vpi_iterate(vpiPort, By("top.b"));
    ASSERT_NE(it, nullptr);
    std::vector<std::string> names;
    while (vpiHandle port = routines.scan(it)) {
      names.emplace_back(vpi_get_str(vpiName, port));
    }
    std::ranges::sort(names);
    EXPECT_EQ(names, (std::vector<std::string>{"i", "j"}));
  }
}

TEST_F(RoutinesOfEachEdition, AnOutputAndAnInputReachTheirIntermodulePath) {
  Run(kDesignOfEveryEdition);
  vpiHandle out = PortOf("top.a", "o");
  vpiHandle in_i = PortOf("top.b", "i");
  vpiHandle in_j = PortOf("top.b", "j");
  for (const EditionRoutines& routines : kEditions) {
    SCOPED_TRACE(routines.edition);
    vpiHandle to_i = routines.handle_multi(vpiInterModPath, out, in_i);
    vpiHandle to_j = routines.handle_multi(vpiInterModPath, out, in_j);
    ASSERT_NE(to_i, nullptr);
    ASSERT_NE(to_j, nullptr);
    EXPECT_EQ(vpi_get(vpiType, to_i), vpiInterModPath);
    EXPECT_EQ(routines.compare_objects(to_i, to_j), 0);
    EXPECT_EQ(routines.handle_multi(vpiInterModPath, in_i, in_j), nullptr);
  }
}

}  // namespace
}  // namespace delta
