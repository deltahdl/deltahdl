#include <gtest/gtest.h>

#include <filesystem>
#include <fstream>
#include <iterator>
#include <string>

#include "fixture_config_run.h"
#include "fixture_scratch_dir.h"
#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr const char* kMapText =
    "library rtlLib top.v;\n"
    "library aLib adder.*;\n"
    "library gateLib\n"
    "    adder.vg;\n";

constexpr const char* kTopSource =
    "module top;\n"
    "  adder a1();\n"
    "  adder a2();\n"
    "  initial $display(\"[t %m %l]\");\n"
    "endmodule\n";

constexpr const char* kAdderSource =
    "module adder;\n"
    "  m f1();\n"
    "  initial begin\n"
    "    $display(\"[l %m %l]\");\n"
    "    $display(\"[L %m %L]\");\n"
    "  end\n"
    "endmodule\n"
    "module m;\n"
    "  initial $display(\"[m %m %l]\");\n"
    "endmodule\n";

constexpr const char* kSelectingConfig =
    "config cfg1;\n"
    "  design rtlLib.top;\n"
    "  default liblist aLib rtlLib;\n"
    "  instance top.a2 liblist gateLib;\n"
    "endconfig\n";

constexpr const char* kPlainConfig =
    "config cfg2;\n"
    "  design rtlLib.top;\n"
    "  default liblist aLib rtlLib;\n"
    "endconfig\n";

bool BuildExampleDesign(ScratchDir& tmp, BoundDesign& design) {
  auto map_path = tmp.Write("lib.map", kMapText);
  if (!design.map.LoadMapFile(map_path)) return false;
  if (!design.Add(tmp, "adder.v", kAdderSource)) return false;
  if (!design.Add(tmp, "adder.vg", kAdderSource)) return false;
  return design.Add(tmp, "top.v", kTopSource);
}

std::string FileContents(const std::filesystem::path& path) {
  std::ifstream ifs(path);
  return std::string((std::istreambuf_iterator<char>(ifs)),
                     std::istreambuf_iterator<char>());
}

TEST(LibraryBindingDisplay, TopInstanceReportsItsDesignStatementBinding) {
  ScratchDir tmp;
  BoundDesign design;
  ASSERT_TRUE(BuildExampleDesign(tmp, design));

  auto out = RunConfiguredDesign(tmp, design, kSelectingConfig, "cfg1");
  ASSERT_FALSE(design.diag.HasErrors());
  EXPECT_TRUE(ReportsLine(out, "[t top rtlLib.top]"));
}

TEST(LibraryBindingDisplay, ChildBoundByTheDefaultClauseReportsThatLibrary) {
  ScratchDir tmp;
  BoundDesign design;
  ASSERT_TRUE(BuildExampleDesign(tmp, design));

  auto out = RunConfiguredDesign(tmp, design, kSelectingConfig, "cfg1");
  ASSERT_FALSE(design.diag.HasErrors());
  EXPECT_TRUE(ReportsLine(out, "[l top.a1 aLib.adder]"));
}

TEST(LibraryBindingDisplay, ChildBoundByAnInstanceClauseReportsThatLibrary) {
  ScratchDir tmp;
  BoundDesign design;
  ASSERT_TRUE(BuildExampleDesign(tmp, design));

  auto out = RunConfiguredDesign(tmp, design, kSelectingConfig, "cfg1");
  ASSERT_FALSE(design.diag.HasErrors());
  EXPECT_TRUE(ReportsLine(out, "[l top.a2 gateLib.adder]"));
}

TEST(LibraryBindingDisplay, WithoutTheClauseThatChildReportsTheDefault) {
  ScratchDir tmp;
  BoundDesign design;
  ASSERT_TRUE(BuildExampleDesign(tmp, design));

  auto out = RunConfiguredDesign(tmp, design, kPlainConfig, "cfg2");
  ASSERT_FALSE(design.diag.HasErrors());
  EXPECT_TRUE(ReportsLine(out, "[l top.a2 aLib.adder]"));
  EXPECT_FALSE(ReportsLine(out, "gateLib"));
}

TEST(LibraryBindingDisplay, UppercaseSpecifierReportsTheSameBinding) {
  ScratchDir tmp;
  BoundDesign design;
  ASSERT_TRUE(BuildExampleDesign(tmp, design));

  auto out = RunConfiguredDesign(tmp, design, kSelectingConfig, "cfg1");
  ASSERT_FALSE(design.diag.HasErrors());
  EXPECT_TRUE(ReportsLine(out, "[L top.a2 gateLib.adder]"));
  EXPECT_TRUE(ReportsLine(out, "[L top.a1 aLib.adder]"));
}

TEST(LibraryBindingDisplay, DescendantsReportTheirOwnBinding) {
  ScratchDir tmp;
  BoundDesign design;
  ASSERT_TRUE(BuildExampleDesign(tmp, design));

  auto out = RunConfiguredDesign(tmp, design, kSelectingConfig, "cfg1");
  ASSERT_FALSE(design.diag.HasErrors());
  EXPECT_TRUE(ReportsLine(out, "[m top.a1.f1 aLib.m]"));
  EXPECT_TRUE(ReportsLine(out, "[m top.a2.f1 gateLib.m]"));
}

TEST(LibraryBindingDisplay, FileOutputTaskExpandsTheSpecifier) {
  ScratchDir tmp;
  auto path = tmp.dir / "binding.log";
  std::string src =
      "module t;\n"
      "  integer fd;\n"
      "  initial begin\n"
      "    fd = $fopen(\"" +
      path.string() +
      "\", \"w\");\n"
      "    $fdisplay(fd, \"[%l]\");\n"
      "    $fclose(fd);\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  auto out = RunCapture(src, f);
  EXPECT_EQ(FileContents(path), "[work.t]\n");
  EXPECT_TRUE(out.empty());
}

TEST(LibraryBindingDisplay, UseClauseBindingReportsTheCellItNames) {
  ScratchDir tmp;
  BoundDesign design;
  ASSERT_TRUE(BuildExampleDesign(tmp, design));
  ASSERT_TRUE(design.Add(tmp, "fast.v",
                         "module fast;\n"
                         "  initial $display(\"[f %m %l]\");\n"
                         "endmodule\n"));

  auto out = RunConfiguredDesign(tmp, design,
                                 "config cfg3;\n"
                                 "  design rtlLib.top;\n"
                                 "  default liblist aLib rtlLib;\n"
                                 "  instance top.a2 use work.fast;\n"
                                 "endconfig\n",
                                 "cfg3");
  ASSERT_FALSE(design.diag.HasErrors());
  EXPECT_TRUE(ReportsLine(out, "[f top.a2 work.fast]"));
  EXPECT_TRUE(ReportsLine(out, "[l top.a1 aLib.adder]"));
  EXPECT_FALSE(ReportsLine(out, "[l top.a2"));
}

TEST(LibraryBindingDisplay, DelegatedInstanceReportsTheNestedConfigsBinding) {
  ScratchDir tmp;
  BoundDesign design;
  ASSERT_TRUE(BuildExampleDesign(tmp, design));

  auto out = RunConfiguredDesign(tmp, design,
                                 "config cfg6;\n"
                                 "  design rtlLib.top;\n"
                                 "  default liblist gateLib rtlLib;\n"
                                 "  instance top.a2 use work.cfg5:config;\n"
                                 "endconfig\n"
                                 "config cfg5;\n"
                                 "  design aLib.adder;\n"
                                 "  default liblist aLib;\n"
                                 "endconfig\n",
                                 "cfg6");
  ASSERT_FALSE(design.diag.HasErrors());
  EXPECT_TRUE(ReportsLine(out, "[l top.a2 aLib.adder]"));
  EXPECT_TRUE(ReportsLine(out, "[m top.a2.f1 aLib.m]"));
  EXPECT_TRUE(ReportsLine(out, "[l top.a1 gateLib.adder]"));
  EXPECT_TRUE(ReportsLine(out, "[m top.a1.f1 gateLib.m]"));
}

std::string LogWrittenBy(const std::string& leaf_body,
                         const std::string& top_body) {
  ScratchDir tmp;
  auto path = tmp.dir / "binding.log";
  std::string open = "    fd = $fopen(\"" + path.string() + "\", \"w\");\n";
  std::string src =
      "module leaf;\n"
      "  integer fd;\n"
      "  function string who(); return $sformatf(\"%l\"); endfunction\n"
      "  initial begin\n" +
      (leaf_body.empty() ? std::string() : open + leaf_body) +
      "    #1 if (fd != 0) $fclose(fd);\n"
      "  end\n"
      "endmodule\n"
      "module t;\n"
      "  integer fd;\n"
      "  leaf u();\n"
      "  initial begin\n" +
      (top_body.empty() ? std::string() : open + top_body) +
      "    #1 if (fd != 0) $fclose(fd);\n"
      "  end\n"
      "endmodule\n";
  SimFixture f;
  RunCapture(src, f);
  return FileContents(path);
}

TEST(LibraryBindingDisplay, FileStrobeInAChildNamesTheChild) {
  EXPECT_EQ(LogWrittenBy("    $fstrobe(fd, \"[%l]\");\n", ""), "[work.leaf]\n");
}

TEST(LibraryBindingDisplay, FileMonitorInAChildNamesTheChild) {
  EXPECT_EQ(LogWrittenBy("    $fmonitor(fd, \"[%l]\");\n", ""),
            "[work.leaf]\n");
}

TEST(LibraryBindingDisplay, FileWriteInAChildNamesTheChild) {
  EXPECT_EQ(LogWrittenBy("    $fwrite(fd, \"[%l]\\n\");\n", ""),
            "[work.leaf]\n");
}

TEST(LibraryBindingDisplay, FunctionCalledFromAFileStrobeArgumentNamesItsOwn) {
  EXPECT_EQ(LogWrittenBy("", "    $fstrobe(fd, \"[%s]\", u.who());\n"),
            "[work.leaf]\n");
}

TEST(LibraryBindingDisplay, FunctionCalledFromAFileMonitorArgumentNamesItsOwn) {
  EXPECT_EQ(LogWrittenBy("", "    $fmonitor(fd, \"[%s]\", u.who());\n"),
            "[work.leaf]\n");
}

}  // namespace
