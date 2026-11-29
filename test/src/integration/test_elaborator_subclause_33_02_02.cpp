#include <gtest/gtest.h>

#include <string>
#include <string_view>

#include "elaborator/elaborator.h"
#include "elaborator/rtlir.h"
#include "fixture_config_unit.h"
#include "fixture_library_design.h"
#include "fixture_scratch_dir.h"
#include "parser/ast_specify.h"

using namespace delta;

namespace {

RtlirModule* BoundChild(RtlirDesign* design, std::string_view inst_name) {
  auto* top = SoleTopModule(design);
  if (top == nullptr) return nullptr;
  for (const auto& inst : top->children) {
    if (inst.inst_name == inst_name) return inst.resolved;
  }
  return nullptr;
}

constexpr const char* kDefaultOnlyConfig =
    "config cfg;\n"
    "  design topLib.top;\n"
    "  default liblist rtlLib;\n"
    "endconfig\n";

constexpr const char* kInstanceNamesA2Config =
    "config cfg;\n"
    "  design topLib.top;\n"
    "  default liblist rtlLib;\n"
    "  instance top.a2 liblist gateLib;\n"
    "endconfig\n";

RtlirDesign* ElaborateSoleConfig(LibraryDesign& s) {
  Elaborator elab(s.arena, s.diag, s.unit);
  return elab.Elaborate(s.unit->configs[0]);
}

constexpr const char* kAdderFile = "module adder; endmodule\n";
constexpr const char* kTopFile =
    "module top; adder a1(); adder a2(); endmodule\n";

bool BuildMappedAdderDesign(ScratchDir& tmp, LibraryDesign& s,
                            const std::string& config_body) {
  auto map_file = tmp.Write("lib.map",
                            "library topLib *.sv;\n"
                            "library rtlLib *.v;\n"
                            "library gateLib *.vg;\n");
  if (!s.map.LoadMapFile(map_file)) return false;
  auto gate = tmp.Write("adder.vg", kAdderFile);
  auto rtl = tmp.Write("adder.v", kAdderFile);
  auto top = tmp.Write("top.sv", kTopFile);
  auto cfg = tmp.Write("cfg.sv", config_body);
  return s.AddFile(gate, kAdderFile) && s.AddFile(rtl, kAdderFile) &&
         s.AddFile(top, kTopFile) && s.AddFile(cfg, config_body);
}

TEST(ConfigBasicElements, DesignStatementTakesTopFromMappedLibrary) {
  ScratchDir tmp;
  LibraryDesign s;
  auto map_file = tmp.Write("lib.map",
                            "library rtlLib *.v;\n"
                            "library gateLib *.vg;\n"
                            "library cfgLib *.sv;\n");
  ASSERT_TRUE(s.map.LoadMapFile(map_file));
  const std::string kTopCell = "module top; endmodule\n";
  const std::string kCfgCell =
      "config cfg;\n"
      "  design rtlLib.top;\n"
      "endconfig\n";
  ASSERT_TRUE(s.AddFile(tmp.Write("top.vg", kTopCell), kTopCell));
  ASSERT_TRUE(s.AddFile(tmp.Write("top.v", kTopCell), kTopCell));
  ASSERT_TRUE(s.AddFile(tmp.Write("cfg.sv", kCfgCell), kCfgCell));
  auto* top = SoleTopModule(ElaborateSoleConfig(s));
  ASSERT_NE(top, nullptr);
  EXPECT_EQ(top->library, "rtlLib");
}

TEST(ConfigBasicElements, DefaultClauseBindsSubinstanceFromMappedLibrary) {
  ScratchDir tmp;
  LibraryDesign s;
  ASSERT_TRUE(BuildMappedAdderDesign(tmp, s, kDefaultOnlyConfig));
  auto* a1 = BoundChild(ElaborateSoleConfig(s), "a1");
  ASSERT_NE(a1, nullptr);
  EXPECT_EQ(a1->library, "rtlLib");
}

TEST(ConfigBasicElements, InstanceClauseBindsItsInstanceFromMappedLibrary) {
  ScratchDir tmp;
  LibraryDesign s;
  ASSERT_TRUE(BuildMappedAdderDesign(tmp, s, kInstanceNamesA2Config));
  auto* design = ElaborateSoleConfig(s);
  auto* a1 = BoundChild(design, "a1");
  auto* a2 = BoundChild(design, "a2");
  ASSERT_NE(a1, nullptr);
  ASSERT_NE(a2, nullptr);
  EXPECT_EQ(a1->library, "rtlLib");
  EXPECT_EQ(a2->library, "gateLib");
}

}  // namespace
