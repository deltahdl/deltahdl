#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_sdf_design.h"
#include "fixture_sdf_files.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"
#include "helpers_sdf_one_cell_design.h"
#include "simulator/specify.h"
#include "simulator/specify_path_delay.h"

using namespace delta;

namespace {

std::string Cell(const std::string& instance, const std::string& delay) {
  return " (CELL (CELLTYPE \"timed_cell\") (INSTANCE " + instance +
         ") (DELAY (ABSOLUTE (IOPATH A Z (" + delay + ")))))";
}

struct RegionRun {
  SdfFilesInMemory files;
  SdfDesign d;

  explicit RegionRun(const std::string& cells) {
    files.texts["t.sdf"] = "(DELAYFILE" + cells + ")";
    files.ServeTo(d.f.ctx);
  }

  uint64_t Delay(std::string_view prefix) { return DelayIn(d, prefix); }
};

std::string TopWith(const std::string& modules, const std::string& items) {
  return CellDecl("timed_cell") + modules +
         "module top;\n"
         "  wire src;\n"
         "  wire [3:0] out;\n" +
         items + "endmodule\n";
}

std::string GenerateDesign(const std::string& operands) {
  return TopWith("",
                 "  if (1) begin : gb\n"
                 "    timed_cell u(src, out[0]);\n"
                 "  end\n"
                 "  timed_cell v(src, out[1]);\n"
                 "  initial $sdf_annotate(\"t.sdf\"" +
                     operands + ");\n");
}

TEST(SdfAnnotateRegion, ModuleInstanceThroughAGenerateBlockNamesItsInstance) {
  RegionRun run(Cell("top/gb/u", "19") + Cell("top/v", "20"));
  ASSERT_TRUE(BuildAndRun(run.d, GenerateDesign(", top.gb.u")));
  EXPECT_EQ(run.Delay("gb_u."), 19u);
  EXPECT_EQ(run.Delay("v."), kDeclaredDelay);
}

TEST(SdfAnnotateRegion, TheLogNamesACellAsTheFileDoes) {
  RegionRun run(Cell("top/gb/u", "19"));
  ASSERT_TRUE(BuildAndRun(run.d, GenerateDesign(", , , \"run.log\"")));
  EXPECT_EQ(run.Delay("gb_u."), 19u);
  EXPECT_TRUE(run.files.logs["run.log"].str().starts_with(
      "timed_cell/top/gb/u: IOPATH A -> Z rise=19"));
}

TEST(SdfAnnotateRegion, ModuleInstanceMaySelectABlockOfALoopGenerate) {
  RegionRun run(Cell("", "21"));
  ASSERT_TRUE(BuildAndRun(
      run.d, TopWith("",
                     "  for (genvar i = 0; i < 2; i = i + 1) begin : gb\n"
                     "    timed_cell u(src, out[i]);\n"
                     "  end\n"
                     "  initial $sdf_annotate(\"t.sdf\", top.gb[1].u);\n")));
  EXPECT_EQ(run.Delay("gb_1_u."), 21u);
  EXPECT_EQ(run.Delay("gb_0_u."), kDeclaredDelay);
}

TEST(SdfAnnotateRegion, ACallInAGenerateBlockNamesAnInstanceOfTheBlock) {
  RegionRun run(Cell("", "22"));
  ASSERT_TRUE(
      BuildAndRun(run.d, TopWith("",
                                 "  timed_cell v(src, out[1]);\n"
                                 "  if (1) begin : gb\n"
                                 "    timed_cell u(src, out[0]);\n"
                                 "    initial $sdf_annotate(\"t.sdf\", u);\n"
                                 "  end\n")));
  EXPECT_EQ(run.Delay("gb_u."), 22u);
  EXPECT_EQ(run.Delay("v."), kDeclaredDelay);
}

std::string MidModule(const std::string& operands) {
  return "module mid(input A, output Z);\n"
         "  timed_cell inner(A, Z);\n"
         "  initial $sdf_annotate(\"t.sdf\"" +
         operands +
         ");\n"
         "endmodule\n";
}

TEST(SdfAnnotateRegion, ACallerInAGenerateBlockIsTheRegionByDefault) {
  RegionRun run(Cell("top/gb/m/inner", "23") + Cell("top/v", "20"));
  ASSERT_TRUE(BuildAndRun(run.d, TopWith(MidModule(""),
                                         "  if (1) begin : gb\n"
                                         "    mid m(src, out[0]);\n"
                                         "  end\n"
                                         "  timed_cell v(src, out[1]);\n")));
  EXPECT_EQ(run.Delay("gb_m.inner."), 23u);
  EXPECT_EQ(run.Delay("v."), kDeclaredDelay);
}

TEST(SdfAnnotateRegion, AnInstanceAboveTheCallerIsFoundByItsBareName) {
  RegionRun run(Cell("", "24"));
  ASSERT_TRUE(BuildAndRun(run.d, TopWith(MidModule(", v"),
                                         "  mid m(src, out[0]);\n"
                                         "  timed_cell v(src, out[1]);\n")));
  EXPECT_EQ(run.Delay("v."), 24u);
  EXPECT_EQ(run.Delay("m.inner."), kDeclaredDelay);
}

TEST(SdfAnnotateRegion, AnArrayElementAboveTheCallerIsFoundByItsBareName) {
  RegionRun run(Cell("", "25"));
  ASSERT_TRUE(
      BuildAndRun(run.d, TopWith(MidModule(", bank[1]"),
                                 "  wire [1:0] ins;\n"
                                 "  mid m(src, out[0]);\n"
                                 "  timed_cell bank[1:0](ins, out[2:1]);\n")));
  EXPECT_EQ(run.Delay("bank[1]."), 25u);
  EXPECT_EQ(run.Delay("bank[0]."), kDeclaredDelay);
}

TEST(SdfAnnotateRegion, AModuleNameNamesTheEnclosingInstanceOfThatModule) {
  RegionRun own(Cell("inner", "26"));
  const std::string kTwoMids =
      "  mid m1(src, out[0]);\n"
      "  mid m2(src, out[1]);\n"
      "  timed_cell v(src, out[2]);\n";
  ASSERT_TRUE(BuildAndRun(own.d, TopWith(MidModule(", mid"), kTwoMids)));
  EXPECT_EQ(own.Delay("m1.inner."), 26u);
  EXPECT_EQ(own.Delay("m2.inner."), 26u);
  EXPECT_EQ(own.Delay("v."), kDeclaredDelay);

  RegionRun above(Cell("v", "27"));
  ASSERT_TRUE(BuildAndRun(above.d, TopWith(MidModule(", top"), kTwoMids)));
  EXPECT_EQ(above.Delay("v."), 27u);
  EXPECT_EQ(above.Delay("m1.inner."), kDeclaredDelay);
}

TEST(SdfAnnotateRegion, ACallInANamedBlockSearchesTheScopesAboveIt) {
  RegionRun run(Cell("", "28"));
  ASSERT_TRUE(BuildAndRun(run.d, TopWith("",
                                         "  timed_cell v(src, out[0]);\n"
                                         "  initial begin : load\n"
                                         "    begin : deeper\n"
                                         "      $sdf_annotate(\"t.sdf\", v);\n"
                                         "    end\n"
                                         "  end\n")));
  EXPECT_EQ(run.Delay("v."), 28u);
}

TEST(SdfAnnotateRegion, ModuleInstanceMayStartAtTheRoot) {
  RegionRun run(Cell("", "29"));
  ASSERT_TRUE(BuildAndRun(run.d, GenerateDesign(", $root.top.v")));
  EXPECT_EQ(run.Delay("v."), 29u);
  EXPECT_EQ(run.Delay("gb_u."), kDeclaredDelay);
}

TEST(SdfAnnotateRegion, AnArrayIndexMayBeNegative) {
  RegionRun run(Cell("", "30"));
  ASSERT_TRUE(BuildAndRun(
      run.d, TopWith("",
                     "  wire [1:0] ins;\n"
                     "  timed_cell bank[0:-1](ins, out[1:0]);\n"
                     "  initial $sdf_annotate(\"t.sdf\", top.bank[-1]);\n")));
  EXPECT_EQ(run.Delay("bank[-1]."), 30u);
  EXPECT_EQ(run.Delay("bank[0]."), kDeclaredDelay);
}

TEST(SdfAnnotateRegion, ACellThatNamesNoInstanceIsReported) {
  RegionRun run(Cell("top/nowhere", "31") + Cell("top/gb_u", "32"));
  const std::string kSrc = GenerateDesign("");
  ASSERT_TRUE(BuildAndRun(run.d, kSrc));
  EXPECT_EQ(run.Delay("gb_u."), kDeclaredDelay);
  EXPECT_EQ(run.Delay("v."), kDeclaredDelay);
  EXPECT_TRUE(ReportedWarning(run.d.f.diag.Diagnostics(),
                              "unable to annotate IOPATH delay from A to Z",
                              LineHolding(kSrc, "$sdf_annotate"), "32.9"));
}

void ExpectNamesNoInstance(const std::string& src) {
  RegionRun run(Cell("", "33") + Cell("top/v", "33"));
  ASSERT_TRUE(BuildAndRun(run.d, src));
  EXPECT_TRUE(ReportedError(
      run.d.f.diag.Diagnostics(),
      "module_instance operand of $sdf_annotate names no instance",
      LineHolding(src, "$sdf_annotate"), "32.9"))
      << src;
  EXPECT_EQ(run.Delay("v."), kDeclaredDelay) << src;
}

TEST(SdfAnnotateRegion, AnOperandThatNamesNoInstanceIsReported) {
  for (const char* operand :
       {"r", "\"top.v\"", "nowhere", "top.nowhere", "gb_u", "top.bank",
        "top.bank[1:0]", "$root.v", "$unit::shared"}) {
    ExpectNamesNoInstance(
        "int shared;\n" +
        TopWith("", std::string("  reg r;\n"
                                "  wire [1:0] ins;\n"
                                "  timed_cell v(src, out[0]);\n"
                                "  timed_cell bank[1:0](ins, out[2:1]);\n"
                                "  if (1) begin : gb\n"
                                "    timed_cell u(src, out[3]);\n"
                                "  end\n"
                                "  initial $sdf_annotate(\"t.sdf\", ") +
                        operand + ");\n"));
  }
}

TEST(SdfAnnotateRegion, AnOperandFoundAtNoLevelAboveTheCallerIsReported) {
  ExpectNamesNoInstance(TopWith(MidModule(", nowhere"),
                                "  mid m(src, out[0]);\n"
                                "  timed_cell v(src, out[1]);\n"));
}

TEST(SdfAnnotateRegion, AVariableOfTheCallerHidesAnInstanceAboveIt) {
  ExpectNamesNoInstance(
      TopWith("module mid(input A, output Z);\n"
              "  reg v;\n"
              "  assign Z = A;\n"
              "  initial $sdf_annotate(\"t.sdf\", v);\n"
              "endmodule\n",
              "  mid m(src, out[0]);\n"
              "  timed_cell v(src, out[1]);\n"));
}

TEST(SdfAnnotateRegion, ANameFoundInTheCallersModuleIsNotSoughtAbove) {
  const std::string kModules =
      "module low(input A, output Z);\n"
      "  timed_cell deep(A, Z);\n"
      "endmodule\n"
      "module whole(input A, output Z);\n"
      "  low b(A, Z);\n"
      "endmodule\n"
      "module bare(input A, output Z);\n"
      "  assign Z = A;\n"
      "endmodule\n"
      "module partial(input A, output Z);\n"
      "  bare b(A, Z);\n"
      "endmodule\n"
      "module mid(input A, output Z);\n"
      "  partial a(A, Z);\n"
      "  initial $sdf_annotate(\"t.sdf\", a.b.deep);\n"
      "endmodule\n";
  const std::string kSrc = TopWith(kModules,
                                   "  whole a(src, out[0]);\n"
                                   "  mid m(src, out[1]);\n");
  RegionRun run(Cell("", "34"));
  ASSERT_TRUE(BuildAndRun(run.d, kSrc));
  EXPECT_TRUE(ReportedError(
      run.d.f.diag.Diagnostics(),
      "module_instance operand of $sdf_annotate names no instance",
      LineHolding(kSrc, "$sdf_annotate"), "32.9"));
  EXPECT_EQ(run.Delay("a.b.deep."), kDeclaredDelay);
}

uint64_t DelayOfInstanceEnding(SimFixture& f, std::string_view ending) {
  for (const auto& pd : f.ctx.AcquireSpecifyManager().GetPathDelays()) {
    if (pd.inst_prefix.ends_with(ending)) return pd.delays[0];
  }
  return kNoPath;
}

std::string TwoTops(const std::string& in_top, const std::string& in_other) {
  return CellDecl("timed_cell") +
         "module top;\n"
         "  wire src, out;\n"
         "  timed_cell mine(src, out);\n" +
         in_top +
         "endmodule\n"
         "module other;\n"
         "  wire src, out;\n"
         "  timed_cell theirs(src, out);\n" +
         in_other + "endmodule\n";
}

void RunBothTops(SdfFilesInMemory& files, const std::string& cells,
                 const std::string& src, SimFixture& f) {
  files.texts["t.sdf"] = "(DELAYFILE" + cells + ")";
  files.ServeTo(f.ctx);
  auto* design = ElaborateSrcAllTops(src, f);
  ASSERT_NE(design, nullptr);
  LowerAndRun(design, f);
}

TEST(SdfAnnotateRegion, ModuleInstanceMayStandUnderAnotherTop) {
  SdfFilesInMemory files;
  SimFixture f;
  RunBothTops(
      files, Cell("", "35"),
      TwoTops("  initial $sdf_annotate(\"t.sdf\", other.theirs);\n", ""), f);
  EXPECT_EQ(DelayOfInstanceEnding(f, "theirs."), 35u);
  EXPECT_EQ(DelayOfInstanceEnding(f, "mine."), kDeclaredDelay);
}

TEST(SdfAnnotateRegion, ACellPathMayStartAtAnotherTop) {
  SdfFilesInMemory files;
  SimFixture f;
  RunBothTops(files, Cell("other/theirs", "36") + Cell("top/mine", "37"),
              TwoTops("", "  initial $sdf_annotate(\"t.sdf\");\n"), f);
  EXPECT_EQ(DelayOfInstanceEnding(f, "theirs."), 36u);
  EXPECT_EQ(DelayOfInstanceEnding(f, "mine."), kDeclaredDelay);
}

}  // namespace
